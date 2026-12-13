/-
  Aperanton.LadderWeightIsCovariantUnderTheAxisPermutations4D
  Part (d2) of the rung tool, the number it is a statement about, at every rung: one ladder
  step is covariant under the axis permutations, so the ladder's weight after `r + 1` rungs
  of a permuted torus is the weight of the torus at the permuted field; on a cubic torus the
  weight is unchanged by the permutations and the Hessian form of the next rung has one
  transverse stiffness, with no hypothesis.
-/
import Aperanton.StiffnessTensorOnACubicTorusIsOneTransverseNumber4D

set_option linter.style.header false

/-!
# The ladder's weight is covariant under the axis permutations

Root 1072 has one transverse stiffness on a cubic torus FROM a weight of the fine field that
is unchanged by the axis permutations. The ladder's weight is such a weight: one ladder step
is an integral of the stapled kernel against the weight of the finer torus, the permutation
preserves the Haar measure and carries the kernel (root 1070), and the first step, of
Wilson's weight, is carried by the axis permutations of Wilson's expectation.

* `LWP0` (`measurePreserving_permLinkConfig`, `stepStapledWeight_permLinkConfig`,
  `stepStapledWeight_wilsonBoltzmann4D_permLinkConfig`). ONE LADDER STEP IS COVARIANT, for a
  weight read through the permutation, and for Wilson's weight.
* `LWP1` (`scaleBox4D_comp`, `permCast`, `stepStapledWeight_permCast`,
  `stepStapledWeight_wilsonBoltzmann4D_permCast`). The tori of the ladder of a permuted torus
  are the permuted tori of the ladder, and the two step statements with the permuted tori
  given by equations.
* `LWP2` (`iterStapledWeight_permCast`, `iterStapledBoltzmann4D_succ_permLinkConfig`). THE
  LADDER'S WEIGHT IS COVARIANT UNDER THE AXIS PERMUTATIONS, by induction on the rungs.
* `LWP3` (`iterStapledBoltzmann4D_succ_cube_permLinkConfig`,
  `stiffTensor_transverse_cube_eq_ladder`). AT EVERY RUNG OF THE LADDER ON A CUBIC TORUS
  THERE IS ONE TRANSVERSE STIFFNESS, with no hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.LadderWeightIsCovariantUnderTheAxisPermutations4D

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
open Aperanton.StiffnessTensorOnACubicTorusIsOneTransverseNumber4D

noncomputable section

/-! ## Section 0 (`LWP0`). One ladder step under an axis permutation -/

/-- **`LWP0` (`measurePreserving_permLinkConfig`).** The axis permutation of the link fields
    carries the Haar measure of the permuted torus to the Haar measure of the torus. -/
theorem measurePreserving_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero ((N ∘ σ) μ)] :
    MeasurePreserving (permLinkConfig G (N := N) σ) (linkHaar4D G (N ∘ σ))
      (linkHaar4D G N) := by
  unfold linkHaar4D permLinkConfig
  exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
    ((permSitePull (N := N) σ).symm.prodCongr σ)

/-- **`LWP0` (`stepStapledWeight_permLinkConfig`).** ONE LADDER STEP IS COVARIANT: the step of
    the permuted tori of a weight read through the permutation is the step of the tori at the
    permuted coarse field. -/
theorem stepStapledWeight_permLinkConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero ((Nf ∘ σ) μ)] [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero ((Nc ∘ σ) μ)] (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ)
    (V : Link4D (Nc ∘ σ) → G) :
    stepStapledWeight G (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) s a
        (fun U ↦ W (permLinkConfig G σ U)) V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W (permLinkConfig G σ V) := by
  unfold stepStapledWeight
  have hmp := measurePreserving_permLinkConfig G (N := Nf) σ
  have h := hmp.integral_comp' (fun U : Link4D Nf → G ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (permLinkConfig G σ V) * W U)
  rw [← h]
  simp only [stapledBlockKer_permLinkConfig]

/-- **`LWP0` (`stepStapledWeight_wilsonBoltzmann4D_permLinkConfig`).** The first ladder step,
    of Wilson's weight: its value at the permuted coarse field is the step of the permuted
    tori, for a continuous plaquette function with `s u⁻¹ = s u`. -/
theorem stepStapledWeight_wilsonBoltzmann4D_permLinkConfig (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero ((Nf ∘ σ) μ)]
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)] {s : G → ℝ} (hs : Continuous s)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (V : Link4D (Nc ∘ σ) → G) :
    stepStapledWeight G (Nf := Nf ∘ σ) (Nc := Nc ∘ σ) s a (wilsonBoltzmann4D s β) V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
        (permLinkConfig G σ V) := by
  have key : ∀ (N₁ N₂ : Fin 4 → ℕ) [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
      (V₂ : Link4D N₂ → G),
      stepStapledWeight G (Nf := N₁) (Nc := N₂) s a (wilsonBoltzmann4D s β) V₂ =
        wilsonPartition4D G s β N₁ * ymExpect4D G s β N₁
          (fun U ↦ stapledBlockKer G (Nf := N₁) (Nc := N₂) s a U V₂) := by
    intro N₁ N₂ _ _ V₂
    have hpos := wilsonPartition4D_pos G hs β N₁
    unfold stepStapledWeight ymExpect4D
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_comm _ _)
  have hZ : wilsonPartition4D G s β (Nf ∘ σ) = wilsonPartition4D G s β Nf :=
    wilsonPartition4D_perm_axes G hs_inv β Nf σ
  rw [key (Nf ∘ σ) (Nc ∘ σ) V, key Nf Nc (permLinkConfig G σ V),
    ymExpect4D_stapledBlockKer_permLinkConfig G σ hs_inv a β V, hZ]

/-! ## Section 1 (`LWP1`). The tori of the ladder and the transport along their equation -/

/-- **`LWP1` (`scaleBox4D_comp`).** The tori of the ladder of a permuted torus are the
    permuted tori of the ladder. -/
theorem scaleBox4D_comp (σ : Equiv.Perm (Fin 4)) :
    ∀ (r : ℕ) (N : Fin 4 → ℕ), scaleBox4D r (N ∘ σ) = scaleBox4D r N ∘ σ
  | 0, _ => rfl
  | r + 1, N => by
    funext μ
    change 2 * scaleBox4D r (N ∘ σ) μ = 2 * scaleBox4D r N (σ μ)
    simp only [scaleBox4D_comp σ r N, Function.comp_apply]

/-- **`LWP1` (`permCast`).** The axis permutation of a link field of a torus `N'` that is the
    permuted torus `N ∘ σ` by an equation. -/
def permCast (G : Type*) [MeasurableSpace G] (σ : Equiv.Perm (Fin 4)) {N N' : Fin 4 → ℕ}
    (h : N' = N ∘ σ) (U : Link4D N' → G) : Link4D N → G :=
  permLinkConfig G (N := N) σ (h ▸ U)

/-- **`LWP1` (`stepStapledWeight_permCast`).** One ladder step is covariant, with the
    permuted tori given by equations. -/
theorem stepStapledWeight_permCast (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc Nf' Nc' : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf' μ)] [∀ μ, NeZero (Nc' μ)]
    (hf : Nf' = Nf ∘ σ) (hc : Nc' = Nc ∘ σ) (s : G → ℝ) (a : ℝ)
    (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc' → G) :
    stepStapledWeight G (Nf := Nf') (Nc := Nc') s a (fun U ↦ W (permCast G σ hf U)) V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W (permCast G σ hc V) := by
  subst hf
  subst hc
  exact stepStapledWeight_permLinkConfig G σ s a W V

/-- **`LWP1` (`stepStapledWeight_wilsonBoltzmann4D_permCast`).** The first ladder step, of
    Wilson's weight, with the permuted tori given by equations. -/
theorem stepStapledWeight_wilsonBoltzmann4D_permCast (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc Nf' Nc' : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf' μ)] [∀ μ, NeZero (Nc' μ)]
    (hf : Nf' = Nf ∘ σ) (hc : Nc' = Nc ∘ σ) {s : G → ℝ} (hs : Continuous s)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (V : Link4D Nc' → G) :
    stepStapledWeight G (Nf := Nf') (Nc := Nc') s a (wilsonBoltzmann4D s β) V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (wilsonBoltzmann4D s β)
        (permCast G σ hc V) := by
  subst hf
  subst hc
  exact stepStapledWeight_wilsonBoltzmann4D_permLinkConfig G σ hs hs_inv a β V

/-! ## Section 2 (`LWP2`). The induction on the rungs -/

/-- **`LWP2` (`iterStapledWeight_permCast`).** THE ITERATED LADDER STEP IS COVARIANT: FROM two
    weights of the finest tori that agree through the permutation, the iterated weights
    agree through the permutation of the coarsest torus. -/
theorem iterStapledWeight_permCast (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (σ : Equiv.Perm (Fin 4)) (s : G → ℝ) (aSeq : ℕ → ℝ)
    (r : ℕ) :
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero ((N ∘ σ) μ)]
      (W : (Link4D (scaleBox4D r N) → G) → ℝ)
      (W' : (Link4D (scaleBox4D r (N ∘ σ)) → G) → ℝ),
      (∀ U, W' U = W (permCast G σ (scaleBox4D_comp σ r N) U)) →
      ∀ V : Link4D (N ∘ σ) → G,
        iterStapledWeight G s aSeq (N ∘ σ) r W' V =
          iterStapledWeight G s aSeq N r W (permLinkConfig G σ V) := by
  induction r with
  | zero =>
    intro N _ _ W W' hW V
    exact hW V
  | succ r ih =>
    intro N _ _ W W' hW V
    have hW' : W' = fun U ↦ W (permCast G σ (scaleBox4D_comp σ (r + 1) N) U) := funext hW
    subst hW'
    have hstep : ∀ U₁ : Link4D (scaleBox4D r (N ∘ σ)) → G,
        stepStapledWeight G (Nf := scaleBox4D (r + 1) (N ∘ σ)) (Nc := scaleBox4D r (N ∘ σ))
            s (aSeq r) (fun U ↦ W (permCast G σ (scaleBox4D_comp σ (r + 1) N) U)) U₁ =
          stepStapledWeight G (Nf := scaleBox4D (r + 1) N) (Nc := scaleBox4D r N) s (aSeq r)
            W (permCast G σ (scaleBox4D_comp σ r N) U₁) := fun U₁ ↦
      stepStapledWeight_permCast G σ (scaleBox4D_comp σ (r + 1) N) (scaleBox4D_comp σ r N) s
        (aSeq r) W U₁
    exact ih N
      (stepStapledWeight G (Nf := scaleBox4D (r + 1) N) (Nc := scaleBox4D r N) s (aSeq r) W)
      (stepStapledWeight G (Nf := scaleBox4D (r + 1) (N ∘ σ)) (Nc := scaleBox4D r (N ∘ σ))
        s (aSeq r) (fun U ↦ W (permCast G σ (scaleBox4D_comp σ (r + 1) N) U)))
      hstep V

/-- **`LWP2` (`iterStapledBoltzmann4D_succ_permLinkConfig`).** THE LADDER'S WEIGHT IS
    COVARIANT UNDER THE AXIS PERMUTATIONS: after `r + 1` rungs the weight of the permuted
    torus is the weight of the torus at the permuted field. -/
theorem iterStapledBoltzmann4D_succ_permLinkConfig (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (σ : Equiv.Perm (Fin 4))
    {s : G → ℝ} (hs : Continuous s) (hs_inv : ∀ u : G, s u⁻¹ = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero ((N ∘ σ) μ)] (r : ℕ)
    (V : Link4D (N ∘ σ) → G) :
    iterStapledBoltzmann4D G s aSeq β₀ (N ∘ σ) (r + 1) V =
      iterStapledBoltzmann4D G s aSeq β₀ N (r + 1) (permLinkConfig G σ V) := by
  have hstep : ∀ U₁ : Link4D (scaleBox4D r (N ∘ σ)) → G,
      stepStapledWeight G (Nf := scaleBox4D (r + 1) (N ∘ σ)) (Nc := scaleBox4D r (N ∘ σ))
          s (aSeq r) (wilsonBoltzmann4D s β₀) U₁ =
        stepStapledWeight G (Nf := scaleBox4D (r + 1) N) (Nc := scaleBox4D r N) s (aSeq r)
          (wilsonBoltzmann4D s β₀) (permCast G σ (scaleBox4D_comp σ r N) U₁) := fun U₁ ↦
    stepStapledWeight_wilsonBoltzmann4D_permCast G σ (scaleBox4D_comp σ (r + 1) N)
      (scaleBox4D_comp σ r N) hs hs_inv (aSeq r) β₀ U₁
  exact iterStapledWeight_permCast G σ s aSeq r N
    (stepStapledWeight G (Nf := scaleBox4D (r + 1) N) (Nc := scaleBox4D r N) s (aSeq r)
      (wilsonBoltzmann4D s β₀))
    (stepStapledWeight G (Nf := scaleBox4D (r + 1) (N ∘ σ)) (Nc := scaleBox4D r (N ∘ σ))
      s (aSeq r) (wilsonBoltzmann4D s β₀))
    hstep V

/-! ## Section 3 (`LWP3`). One transverse stiffness at every rung of the ladder -/

/-- **`LWP3` (`iterStapledBoltzmann4D_succ_cube_permLinkConfig`).** On a cubic torus the
    ladder's weight after `r + 1` rungs is unchanged by the axis permutations. -/
theorem iterStapledBoltzmann4D_succ_cube_permLinkConfig (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (hs_inv : ∀ u : G, s u⁻¹ = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M' : ℕ}
    [NeZero M'] (r : ℕ) (σ : Equiv.Perm (Fin 4)) (U : Link4D (cube4 M') → G) :
    iterStapledBoltzmann4D G s aSeq β₀ (cube4 M') (r + 1)
        (permLinkConfig G (N := cube4 M') σ U) =
      iterStapledBoltzmann4D G s aSeq β₀ (cube4 M') (r + 1) U := by
  have hI : ∀ μ, NeZero ((cube4 M' ∘ σ) μ) := fun μ ↦
    inferInstanceAs (NeZero (cube4 M' (σ μ)))
  exact (iterStapledBoltzmann4D_succ_permLinkConfig G σ hs hs_inv aSeq β₀ (cube4 M') r
    U).symm

/-- **`LWP3` (`stiffTensor_transverse_cube_eq_ladder`).** AT EVERY RUNG OF THE LADDER ON A
    CUBIC TORUS THERE IS ONE TRANSVERSE STIFFNESS: with the ladder's weight after `r + 1`
    rungs, the tensor of the direction `μ'` at the transverse axis `ν'` is the tensor of the
    direction `μ` at the transverse axis `ν`, for all `μ ≠ ν` and `μ' ≠ ν'`. -/
theorem stiffTensor_transverse_cube_eq_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M] [NeZero M'] {s : G → ℝ}
    (hs : Continuous s) (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) {μ ν μ' ν' : Fin 4} (h : μ ≠ ν) (h' : μ' ≠ ν') :
    stiffTensor (N := cube4 M)
        (crossKernel (hessKernelW G a β (cube4 M')
          (iterStapledBoltzmann4D G s aSeq β₀ (cube4 M') (r + 1)) R) μ' μ') ν' ν' =
      stiffTensor (N := cube4 M)
        (crossKernel (hessKernelW G a β (cube4 M')
          (iterStapledBoltzmann4D G s aSeq β₀ (cube4 M') (r + 1)) R) μ μ) ν ν :=
  stiffTensor_transverse_cube_eq G hs_inv a β
    (iterStapledBoltzmann4D G s aSeq β₀ (cube4 M') (r + 1))
    (fun σ U ↦ iterStapledBoltzmann4D_succ_cube_permLinkConfig G hs hs_inv aSeq β₀ r σ U) R
    h h'

end

end Aperanton.LadderWeightIsCovariantUnderTheAxisPermutations4D
