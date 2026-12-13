/-
  Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D
  On a cubic torus the entries of the stiffness tensor that involve a third coordinate are
  one number up to the layers at half the side: the gauge-null relations of three coordinates
  read with the axis permutations, at every rung of the ladder, and with the remainder in
  closed form at the first rung.
-/
import Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D
import Aperanton.PlaneMaxwellRelationOfTheIntegratedSliceInClosedForm4D
import Aperanton.LadderWeightIsCovariantUnderTheAxisPermutations4D

set_option linter.style.header false

/-!
# The stiffness entries with a third coordinate are one number on a cubic torus

## What it binds
The stiffness tensors `stiffTensor (crossKernel q μ' ν) ρ σ` of a kernel on the links of a
cubic torus `cube4 M`, written `T(μ'ν; ρ, σ)` below; the gauge-null relations of three
coordinates; the covariance of the Hessian kernel `hessKernelW` under the axis permutations
on a cubic torus; the ladder's weight `iterStapledBoltzmann4D`; the far absolute sums
`farAbs` and the bound of the Hessian kernel at every distance beyond one ball.

## What it proves
* `STO0` (`exists_perm_map_triple`, `stiffTensor_comm`, `farAbs_nonneg`, `farTotal`,
  `farAbs_le_farTotal`). Three pairwise different axes are carried onto three pairwise
  different axes by an axis permutation; the tensor is symmetric in its two coordinates; the
  sum `farTotal` of the far absolute sums over the sixteen cross kernels and the four
  coordinates bounds each of them.
* `STO1` (`firstMoment_crossKernel_hessKernelW_permLinkConfig`,
  `firstMoment_crossKernel_hessKernelW_cube_perm`). The first moments of the cross kernels of
  the Hessian kernel are covariant under the axis permutations, and unchanged on a cubic
  torus with a weight that is unchanged by the permutation.
* `STO2` (`CubicGaugeNullKernel` and the five statements). FOR A KERNEL ON A CUBIC TORUS OF
  SIDE `M ≥ 2` that is gauge-null, symmetric, invariant under the translations, and whose
  tensors and first moments are unchanged by the axis permutations, with pairwise different
  `α`, `γ`, `ρ` and a fourth axis `δ`:
  `T(μ'ν; ν, ρ)` is ONE number `r` for all pairwise different `μ'`, `ν`, `ρ`
  (`thirdEntry_eq_of_triples`); `|T(μν; ρ, σ) − T(νμ; ρ, σ)| ≤ ½ M² farTotal`
  (`abs_transpose_entry_le`), so `T(αγ; α, ρ)` is `r` up to that; `T(αα; γ, ρ) +
  2 T(αγ; α, ρ)` (`abs_ownRow_add_two_third_le`), `T(ργ; α, α) + 2 T(ρα; α, γ)`
  (`abs_thirdRow_two_mixed_add_square_le`) and `T(δα; γ, ρ)` (`abs_fourDistinct_entry_le`)
  are each at most a polynomial in `M` times `farTotal`.
* `STO3` (`cubicGaugeNullKernel_hessKernelW`, `cubicGaugeNullKernel_hessKernelW_ladder`,
  `hessKernelW_one`, `cubicGaugeNullKernel_hessKernel`). The Hessian kernel of the integrated
  slice on a cubic doubled torus is such a kernel: with any weight that is continuous,
  positive and unchanged by the gauge transformations, the doubled shifts and the axis
  permutations; AT EVERY RUNG OF THE LADDER AFTER THE FIRST with no hypothesis; and at the
  first rung with no hypothesis.
* `STO4` (`farTotal_hessKernel_le_closedForm`,
  `hessKernel_thirdCoordinate_entries_closedForm`). AT THE FIRST RUNG IN CLOSED FORM: on a
  doubled torus whose sides are at least `2 (ρ + D_sh + 3)`, `farTotal` is at most 64 times
  the number of sites times `(a_ker β)² E (F + E) C_sh θ_sh^ρ`; so on a cubic torus the four
  statements of `STO2` hold with that exponentially small number in the place of
  `farTotal`.

## How it meets the other roots
The Maxwell form `κ (p² δ_μν − p_μ p_ν)` asks zero for every entry with a third coordinate.
The axis permutations alone admit a second invariant form of the curvature. Here the
entries with a third coordinate are computed from the gauge-null law and the axis
permutations: up to the far layers they are `r`, `r`, `−2r`, `−2r` and `0` for the five
patterns of indices, with ONE number `r`. With the transverse stiffness, the stiffness
symbol of the integrated slice at the second order is therefore two numbers on a cubic
torus, at every rung.

## Its strength
No named hypothesis. The far sums are bounded at the first rung only (the decay of the
kernel is on file there). The value of `r`, its law along the rungs and the value of the
transverse stiffness are not treated. The count read from the finish line of the named
statements stays seven.

## The domain of the theorems
`STO2`: every kernel on a cubic torus of side at least 2 with the five properties. `STO3`:
every compact second-countable Hausdorff group with a regular one-parameter subgroup and a
continuous class function, unchanged by the inversion, as plaquette function. `STO4`: every
compact connected simple Lie group.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D
open Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.StapledKernelIsCovariantUnderTheAxisPermutations4D
open Aperanton.HessianFormIsCovariantUnderTheAxisPermutations4D
open Aperanton.StiffnessTensorOnACubicTorusIsOneTransverseNumber4D
open Aperanton.LadderWeightIsCovariantUnderTheAxisPermutations4D
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
open Aperanton.PlaneMaxwellRelationOfTheIntegratedSliceInClosedForm4D
open Aperanton.PlaneMaxwellRelationAtEveryRungOfTheLadder4D
open Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D

noncomputable section

/-! ## Section 0 (`STO0`). Triples of axes, the symmetry of the tensor, the total far sum -/

/-- **`STO0` (`exists_perm_map_triple`).** For two triples of pairwise different axes there is
    an axis permutation that carries the first triple onto the second. -/
theorem exists_perm_map_triple {α γ ρ α' γ' ρ' : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ)
    (hγρ : γ ≠ ρ) (hαγ' : α' ≠ γ') (hαρ' : α' ≠ ρ') (hγρ' : γ' ≠ ρ') :
    ∃ σ : Equiv.Perm (Fin 4), σ α = α' ∧ σ γ = γ' ∧ σ ρ = ρ' := by
  obtain ⟨τ, hτα, hτγ⟩ := exists_perm_map_pair hαγ hαγ'
  have h1 : τ ρ ≠ α' := fun hc ↦ hαρ (τ.injective (hτα.trans hc.symm))
  have h2 : τ ρ ≠ γ' := fun hc ↦ hγρ (τ.injective (hτγ.trans hc.symm))
  refine ⟨Equiv.swap (τ ρ) ρ' * τ, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hτα]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) hαρ'
  · rw [Equiv.Perm.mul_apply, hτγ]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) hγρ'
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _

/-- **`STO0` (`stiffTensor_comm`).** The stiffness tensor is symmetric in its two
    coordinates. -/
theorem stiffTensor_comm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (ν ρ : Fin 4) : stiffTensor k ν ρ = stiffTensor k ρ ν := by
  unfold stiffTensor
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- **`STO0` (`farAbs_nonneg`).** A far absolute sum is not negative. -/
theorem farAbs_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ) (α : Fin 4) :
    0 ≤ farAbs k α := by
  unfold farAbs
  refine Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_refl _

/-- **`STO0` (`farTotal`).** The sum of the far absolute sums of the sixteen cross kernels
    over the four coordinates. -/
def farTotal {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (q : Link4D N → Link4D N → ℝ) : ℝ :=
  ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, farAbs (crossKernel q μ' ν) δ

/-- **`STO0` (`farAbs_le_farTotal`).** Every far absolute sum of a cross kernel is at most the
    total. -/
theorem farAbs_le_farTotal {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (μ' ν δ : Fin 4) :
    farAbs (crossKernel q μ' ν) δ ≤ farTotal q := by
  unfold farTotal
  have h1 : farAbs (crossKernel q μ' ν) δ ≤ ∑ δ' : Fin 4, farAbs (crossKernel q μ' ν) δ' :=
    Finset.single_le_sum (f := fun δ' ↦ farAbs (crossKernel q μ' ν) δ')
      (fun δ' _ ↦ farAbs_nonneg _ δ') (Finset.mem_univ δ)
  have h2 : ∑ δ' : Fin 4, farAbs (crossKernel q μ' ν) δ' ≤
      ∑ ν' : Fin 4, ∑ δ' : Fin 4, farAbs (crossKernel q μ' ν') δ' :=
    Finset.single_le_sum (f := fun ν' ↦ ∑ δ' : Fin 4, farAbs (crossKernel q μ' ν') δ')
      (fun ν' _ ↦ Finset.sum_nonneg fun δ' _ ↦ farAbs_nonneg _ δ') (Finset.mem_univ ν)
  have h3 : ∑ ν' : Fin 4, ∑ δ' : Fin 4, farAbs (crossKernel q μ' ν') δ' ≤
      ∑ μ'' : Fin 4, ∑ ν' : Fin 4, ∑ δ' : Fin 4, farAbs (crossKernel q μ'' ν') δ' :=
    Finset.single_le_sum
      (f := fun μ'' ↦ ∑ ν' : Fin 4, ∑ δ' : Fin 4, farAbs (crossKernel q μ'' ν') δ')
      (fun μ'' _ ↦ Finset.sum_nonneg fun ν' _ ↦ Finset.sum_nonneg fun δ' _ ↦
        farAbs_nonneg _ δ') (Finset.mem_univ μ')
  exact h1.trans (h2.trans h3)

/-! ## Section 1 (`STO1`). The first moments under the axis permutations -/

/-- **`STO1` (`firstMoment_crossKernel_hessKernelW_permLinkConfig`).** THE FIRST MOMENTS ARE
    COVARIANT: the first moment along `σ α` of the cross kernel of the row `σ μ'` and the
    direction `σ ν` is the first moment of the permuted tori at `μ'`, `ν`, `α`. -/
theorem firstMoment_crossKernel_hessKernelW_permLinkConfig (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero ((Nc ∘ σ) μ)]
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero ((Nf ∘ σ) μ)] {s : G → ℝ}
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (R : OneParamRegular G s) (μ' ν α : Fin 4) :
    ∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) (σ μ') (σ ν) z *
        centredCoord (z (σ α)) =
      ∑ w : Site4D (Nc ∘ σ),
        crossKernel (hessKernelW G a β (Nf ∘ σ) (fun U ↦ ω (permLinkConfig G σ U)) R) μ' ν
          w * centredCoord (w α) := by
  have h := Equiv.sum_comp (permSitePull (N := Nc) σ)
    (fun w : Site4D (Nc ∘ σ) ↦
      crossKernel (hessKernelW G a β (Nf ∘ σ) (fun U ↦ ω (permLinkConfig G σ U)) R) μ' ν
        w * centredCoord (w α))
  rw [← h]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [crossKernel_hessKernelW_permLinkConfig G σ hs_inv a β ω R μ' ν z]
  simp only [permSitePull_apply]

/-- **`STO1` (`firstMoment_crossKernel_hessKernelW_cube_perm`).** ON A CUBIC TORUS THE FIRST
    MOMENTS ARE UNCHANGED BY AN AXIS PERMUTATION OF ALL THREE INDICES: FROM a weight of the
    fine field that is unchanged by the permutation `σ`. -/
theorem firstMoment_crossKernel_hessKernelW_cube_perm (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M]
    [NeZero M'] (σ : Equiv.Perm (Fin 4)) {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (a β : ℝ) (ω : (Link4D (cube4 M') → G) → ℝ)
    (hω : ∀ U : Link4D (cube4 M') → G, ω (permLinkConfig G (N := cube4 M') σ U) = ω U)
    (R : OneParamRegular G s) (μ' ν α : Fin 4) :
    ∑ z : Site4D (cube4 M),
        crossKernel (hessKernelW G a β (cube4 M') ω R) (σ μ') (σ ν) z *
          centredCoord (z (σ α)) =
      ∑ z : Site4D (cube4 M),
        crossKernel (hessKernelW G a β (cube4 M') ω R) μ' ν z * centredCoord (z α) := by
  have hcI : ∀ μ, NeZero ((cube4 M ∘ σ) μ) := fun μ ↦
    inferInstanceAs (NeZero (cube4 M (σ μ)))
  have hfI : ∀ μ, NeZero ((cube4 M' ∘ σ) μ) := fun μ ↦
    inferInstanceAs (NeZero (cube4 M' (σ μ)))
  have h := firstMoment_crossKernel_hessKernelW_permLinkConfig (Nc := cube4 M)
    (Nf := cube4 M') G σ hs_inv a β ω R μ' ν α
  have hω' : (fun U : Link4D (cube4 M' ∘ σ) → G ↦ ω (permLinkConfig G σ U)) = ω :=
    funext hω
  rw [hω'] at h
  exact h

/-! ## Section 2 (`STO2`). A gauge-null kernel on a cubic torus under the axis permutations -/

/-- **`STO2` (`CubicGaugeNullKernel`).** A kernel on the links of a cubic torus that is
    gauge-null, symmetric and invariant under the translations, and whose stiffness tensors
    and first moments are unchanged by the axis permutations. -/
structure CubicGaugeNullKernel {M : ℕ} [NeZero M]
    (q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ) : Prop where
  /-- The gauge-null law. -/
  gaugeNull : ∀ (φ : Site4D (cube4 M) → ℝ) (e' : Link4D (cube4 M)),
    ∑ e : Link4D (cube4 M), q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0
  /-- The kernel is symmetric. -/
  symm : ∀ e e' : Link4D (cube4 M), q e e' = q e' e
  /-- The kernel is invariant under the translations. -/
  translation : ∀ (z x y : Site4D (cube4 M)) (μ ν : Fin 4),
    q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν)
  /-- The stiffness tensors are unchanged by an axis permutation of all four indices. -/
  perm2 : ∀ (τ : Equiv.Perm (Fin 4)) (μ' ν α γ : Fin 4),
    stiffTensor (crossKernel q (τ μ') (τ ν)) (τ α) (τ γ) =
      stiffTensor (crossKernel q μ' ν) α γ
  /-- The first moments are unchanged by an axis permutation of all three indices. -/
  perm1 : ∀ (τ : Equiv.Perm (Fin 4)) (μ' ν α : Fin 4),
    ∑ z : Site4D (cube4 M), crossKernel q (τ μ') (τ ν) z * centredCoord (z (τ α)) =
      ∑ z : Site4D (cube4 M), crossKernel q μ' ν z * centredCoord (z α)

/-- **`STO2` (`thirdEntry_eq_of_triples`).** ONE NUMBER: the entry of the tensor of the cross
    kernel of the row `μ'` and the direction `ν` at the coordinates `ν` and a third `ρ` is
    the same for all triples of pairwise different axes. -/
theorem thirdEntry_eq_of_triples {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    {μ' ν ρ μ'' ν' ρ' : Fin 4} (h1 : μ' ≠ ν) (h2 : μ' ≠ ρ) (h3 : ν ≠ ρ) (h1' : μ'' ≠ ν')
    (h2' : μ'' ≠ ρ') (h3' : ν' ≠ ρ') :
    stiffTensor (crossKernel q μ'' ν') ν' ρ' = stiffTensor (crossKernel q μ' ν) ν ρ := by
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_perm_map_triple h1 h2 h3 h1' h2' h3'
  have h := hq.perm2 τ μ' ν ν ρ
  rw [hτ1, hτ2, hτ3] at h
  exact h

/-- **`STO2` (`abs_transpose_entry_le`).** THE TRANSPOSITION ON A CUBIC TORUS: the tensors of
    the cross kernel of the row `μ` and the direction `ν` and of the cross kernel of the row
    `ν` and the direction `μ` differ by at most `½ M²` times the total far sum. -/
theorem abs_transpose_entry_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (μ ν ρ σ : Fin 4) :
    |stiffTensor (crossKernel q μ ν) ρ σ - stiffTensor (crossKernel q ν μ) ρ σ| ≤
      1 / 2 * (M : ℝ) ^ 2 * farTotal q := by
  have h : |stiffTensor (crossKernel q μ ν) ρ σ - stiffTensor (crossKernel q ν μ) ρ σ| ≤
      1 / 2 * ((M : ℝ) * ((M : ℝ) / 2) * farAbs (crossKernel q ν μ) ρ +
        (M : ℝ) / 2 * (M : ℝ) * farAbs (crossKernel q ν μ) σ) :=
    abs_stiffTensor_transpose_sub_le q hq.symm hq.translation μ ν ρ σ
  have c : (0 : ℝ) ≤ (M : ℝ) * ((M : ℝ) / 2) := by positivity
  have b1 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q ν μ ρ) c
  have b2 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q ν μ σ) c
  linarith

/-- **`STO2` (`abs_ownRow_add_two_third_le`).** THE CYCLIC RELATION IN THE ROW OF THE FIRST
    COORDINATE: for pairwise different `α`, `γ`, `ρ`, the entry `(γ, ρ)` of the tensor of the
    kernel of the direction `α` plus twice the entry `(α, ρ)` of the cross kernel of the row
    `α` and the direction `γ` is at most `(3/2)(M + 1)(M/2)²` times the total far sum. -/
theorem abs_ownRow_add_two_third_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {α γ ρ : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ) (hγρ : γ ≠ ρ) :
    |stiffTensor (crossKernel q α α) γ ρ + 2 * stiffTensor (crossKernel q α γ) α ρ| ≤
      3 / 2 * (((M : ℝ) + 1) * ((M : ℝ) / 2) ^ 2) * farTotal q := by
  have hc : |stiffTensor (crossKernel q α α) γ ρ + stiffTensor (crossKernel q α γ) α ρ +
        stiffTensor (crossKernel q α ρ) α γ| ≤
      1 / 2 * (((M : ℝ) + 1) * ((M : ℝ) / 2) * ((M : ℝ) / 2) *
          farAbs (crossKernel q α α) α +
        (M : ℝ) / 2 * ((M : ℝ) + 1) * ((M : ℝ) / 2) * farAbs (crossKernel q α γ) γ +
        (M : ℝ) / 2 * ((M : ℝ) / 2) * ((M : ℝ) + 1) * farAbs (crossKernel q α ρ) ρ) :=
    abs_cyclic_three_coord_le q hq.gaugeNull α hαγ hαρ hγρ hM hM hM
  have e := hq.perm2 (Equiv.swap γ ρ) α γ α ρ
  rw [Equiv.swap_apply_of_ne_of_ne hαγ hαρ, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at e
  have hsum : stiffTensor (crossKernel q α α) γ ρ + stiffTensor (crossKernel q α γ) α ρ +
      stiffTensor (crossKernel q α ρ) α γ =
      stiffTensor (crossKernel q α α) γ ρ + 2 * stiffTensor (crossKernel q α γ) α ρ := by
    rw [e]
    ring
  rw [hsum] at hc
  have hc0 : (0 : ℝ) ≤ ((M : ℝ) + 1) * ((M : ℝ) / 2) * ((M : ℝ) / 2) := by positivity
  have b1 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q α α α) hc0
  have b2 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q α γ γ) hc0
  have b3 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q α ρ ρ) hc0
  linarith

/-- **`STO2` (`abs_fourDistinct_entry_le`).** FOUR DIFFERENT AXES: the entry `(γ, ρ)` of the
    tensor of the cross kernel of the row `δ` and the direction `α`, with `δ`, `α`, `γ`, `ρ`
    pairwise different, is at most `½ (M + 1)(M/2)²` times the total far sum. -/
theorem abs_fourDistinct_entry_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {δ α γ ρ : Fin 4} (hδα : δ ≠ α) (hδγ : δ ≠ γ) (hδρ : δ ≠ ρ) (hαγ : α ≠ γ)
    (hαρ : α ≠ ρ) (hγρ : γ ≠ ρ) :
    |stiffTensor (crossKernel q δ α) γ ρ| ≤
      1 / 2 * (((M : ℝ) + 1) * ((M : ℝ) / 2) ^ 2) * farTotal q := by
  have hc : |stiffTensor (crossKernel q δ α) γ ρ + stiffTensor (crossKernel q δ γ) α ρ +
        stiffTensor (crossKernel q δ ρ) α γ| ≤
      1 / 2 * (((M : ℝ) + 1) * ((M : ℝ) / 2) * ((M : ℝ) / 2) *
          farAbs (crossKernel q δ α) α +
        (M : ℝ) / 2 * ((M : ℝ) + 1) * ((M : ℝ) / 2) * farAbs (crossKernel q δ γ) γ +
        (M : ℝ) / 2 * ((M : ℝ) / 2) * ((M : ℝ) + 1) * farAbs (crossKernel q δ ρ) ρ) :=
    abs_cyclic_three_coord_le q hq.gaugeNull δ hαγ hαρ hγρ hM hM hM
  have e2 := hq.perm2 (Equiv.swap α γ) δ α γ ρ
  rw [Equiv.swap_apply_of_ne_of_ne hδα hδγ, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hαρ.symm hγρ.symm] at e2
  have e3 := hq.perm2 (Equiv.swap α ρ) δ α γ ρ
  rw [Equiv.swap_apply_of_ne_of_ne hδα hδρ, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hαγ.symm hγρ, Equiv.swap_apply_right,
    stiffTensor_comm (crossKernel q δ ρ) γ α] at e3
  have hsum : stiffTensor (crossKernel q δ α) γ ρ + stiffTensor (crossKernel q δ γ) α ρ +
      stiffTensor (crossKernel q δ ρ) α γ = 3 * stiffTensor (crossKernel q δ α) γ ρ := by
    rw [e2, e3]
    ring
  rw [hsum, abs_mul] at hc
  have h3 : |(3 : ℝ)| = 3 := by norm_num
  rw [h3] at hc
  have hc0 : (0 : ℝ) ≤ ((M : ℝ) + 1) * ((M : ℝ) / 2) * ((M : ℝ) / 2) := by positivity
  have b1 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q δ α α) hc0
  have b2 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q δ γ γ) hc0
  have b3 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q δ ρ ρ) hc0
  linarith

/-- **`STO2` (`abs_thirdRow_two_mixed_add_square_le`).** THE RELATION OF TWO COORDINATES IN THE
    ROW OF THE THIRD: for pairwise different `α`, `γ`, `ρ`, twice the entry `(α, γ)` of the
    cross kernel of the row `ρ` and the direction `α` plus the entry `(α, α)` of the cross
    kernel of the row `ρ` and the direction `γ` is at most a polynomial in `M` times the
    total far sum: the first moment along the third coordinate is killed by the axis
    permutation that exchanges the row and the direction, against the transposition. -/
theorem abs_thirdRow_two_mixed_add_square_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {α γ ρ : Fin 4} (hαγ : α ≠ γ) (hαρ : α ≠ ρ) :
    |2 * stiffTensor (crossKernel q ρ α) α γ + stiffTensor (crossKernel q ρ γ) α α| ≤
      1 / 2 * ((((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) +
        ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) + (M : ℝ) / 2) * farTotal q := by
  have h : |2 * stiffTensor (crossKernel q ρ α) α γ + stiffTensor (crossKernel q ρ γ) α α +
        1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q ρ γ z * centredCoord (z α)| ≤
      1 / 2 * ((((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) *
          farAbs (crossKernel q ρ γ) γ +
        ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) *
          farAbs (crossKernel q ρ α) α) :=
    abs_two_mixed_add_square_row_le q hq.gaugeNull ρ hαγ hM hM
  have t := firstMoment_transpose_eq q hq.symm hq.translation ρ γ α
  have p := hq.perm1 (Equiv.swap ρ γ) ρ γ α
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hαρ hαγ] at p
  have ha : |∑ z : Site4D (cube4 M), crossKernel q γ ρ z * antiDef (z α)| ≤
      (M : ℝ) * farAbs (crossKernel q γ ρ) α :=
    abs_sum_mul_farWeight_le (crossKernel q γ ρ) α (fun z ↦ antiDef (z α))
      (fun z ↦ abs_antiDef_le (z α)) (fun z hz ↦ antiDef_eq_zero_of_not_far (z α) hz)
  have e : ∑ z : Site4D (cube4 M), crossKernel q ρ γ z * centredCoord (z α) =
      1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q γ ρ z * antiDef (z α) := by
    linarith
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hF : |1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q ρ γ z * centredCoord (z α)| ≤
      1 / 4 * ((M : ℝ) * farAbs (crossKernel q γ ρ) α) := by
    rw [e, abs_mul, abs_mul, h12]
    linarith
  have hsub := abs_sub
    (2 * stiffTensor (crossKernel q ρ α) α γ + stiffTensor (crossKernel q ρ γ) α α +
      1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q ρ γ z * centredCoord (z α))
    (1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q ρ γ z * centredCoord (z α))
  have e2 : 2 * stiffTensor (crossKernel q ρ α) α γ + stiffTensor (crossKernel q ρ γ) α α =
      2 * stiffTensor (crossKernel q ρ α) α γ + stiffTensor (crossKernel q ρ γ) α α +
        1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q ρ γ z * centredCoord (z α) -
      1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q ρ γ z * centredCoord (z α) := by
    ring
  rw [e2]
  have c1 : (0 : ℝ) ≤ (((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) := by positivity
  have c2 : (0 : ℝ) ≤ ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) := by positivity
  have c3 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q ρ γ γ) c1
  have b2 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q ρ α α) c2
  have b3 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q γ ρ α) c3
  linarith

/-! ## Section 3 (`STO3`). The Hessian kernel of the integrated slice on a cubic torus -/

/-- **`STO3` (`cubicGaugeNullKernel_hessKernelW`).** WITH ANY WEIGHT that is continuous,
    positive and unchanged by the gauge transformations, by the doubled shifts and by the
    axis permutations, the Hessian kernel of the integrated slice on a cubic doubled torus is
    gauge-null, symmetric, invariant under the translations, with tensors and first moments
    unchanged by the axis permutations. -/
theorem cubicGaugeNullKernel_hessKernelW (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M] [NeZero M'] (hM' : M' = 2 * M)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) {ω : (Link4D (cube4 M') → G) → ℝ}
    (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D (cube4 M') → G) (U : Link4D (cube4 M') → G),
      ω (gaugeTransform4D g U) = ω U)
    (hω_shift : ∀ (v : Site4D (cube4 M)) (U : Link4D (cube4 M') → G),
      ω (shiftConfig (dblSite4D (Nf := cube4 M') v) U) = ω U)
    (hω_perm : ∀ (σ : Equiv.Perm (Fin 4)) (U : Link4D (cube4 M') → G),
      ω (permLinkConfig G (N := cube4 M') σ U) = ω U)
    (R : OneParamRegular G s) :
    CubicGaugeNullKernel (M := M) (hessKernelW G a β (cube4 M') ω R) where
  gaugeNull := fun φ e' ↦
    hessKernelW_gaugeNull G (fun _ ↦ hM') hs hs_conj a β hω hωpos hω_inv R φ e'
  symm := fun e e' ↦ hessKernelW_symm G a β ω R e e'
  translation := fun z x y μ ν ↦
    hessKernelW_translation G (fun _ ↦ hM') a β hω_shift R z x y μ ν
  perm2 := fun τ μ' ν α γ ↦
    stiffTensor_crossKernel_hessKernelW_cube_perm (M := M) G τ hs_inv a β ω (hω_perm τ) R
      μ' ν α γ
  perm1 := fun τ μ' ν α ↦
    firstMoment_crossKernel_hessKernelW_cube_perm (M := M) G τ hs_inv a β ω (hω_perm τ) R
      μ' ν α

/-- **`STO3` (`cubicGaugeNullKernel_hessKernelW_ladder`).** AT EVERY RUNG OF THE LADDER AFTER
    THE FIRST, ON A CUBIC TORUS, with no hypothesis: the Hessian kernel of the integrated
    slice with the ladder's weight after `r + 1` rungs has the five properties. -/
theorem cubicGaugeNullKernel_hessKernelW_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M] [NeZero M'] (hM' : M' = 2 * M)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) :
    CubicGaugeNullKernel (M := M) (hessKernelW G a β (cube4 M')
      (iterStapledBoltzmann4D G s aSeq β₀ (cube4 M') (r + 1)) R) := by
  obtain ⟨hc, hpos, hinv⟩ :=
    iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ (cube4 M') (r + 1)
  exact cubicGaugeNullKernel_hessKernelW G hM' hs hs_conj hs_inv a β hc hpos hinv
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ (cube4 M') (r + 1)
      (dblSite4D v) U)
    (fun σ U ↦ iterStapledBoltzmann4D_succ_cube_permLinkConfig G hs hs_inv aSeq β₀ r σ U) R

/-- **`STO3` (`hessKernelW_one`).** With the weight `1` the kernel is the Hessian kernel of
    the first rung. -/
theorem hessKernelW_one (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (a β : ℝ) (R : OneParamRegular G s) :
    (hessKernelW G a β Nf (fun _ ↦ 1) R : Link4D Nc → Link4D Nc → ℝ) =
      hessKernel G a β Nf R := by
  funext e e'
  unfold hessKernelW hessKernel
  exact hessFormW_one G a β R _ _

/-- **`STO3` (`cubicGaugeNullKernel_hessKernel`).** AT THE FIRST RUNG ON A CUBIC TORUS, with no
    hypothesis: the Hessian kernel of the integrated slice at the unit coarse field has the
    five properties. -/
theorem cubicGaugeNullKernel_hessKernel (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M M' : ℕ} [NeZero M] [NeZero M'] (hM' : M' = 2 * M)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a β : ℝ) (R : OneParamRegular G s) :
    CubicGaugeNullKernel (M := M) (hessKernel G a β (cube4 M') R) := by
  rw [← hessKernelW_one G a β R]
  exact cubicGaugeNullKernel_hessKernelW G hM' hs hs_conj hs_inv a β continuous_const
    (fun _ ↦ zero_lt_one) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) R

/-! ## Section 4 (`STO4`). The first rung in closed form -/

/-- **`STO4` (`farTotal_hessKernel_le_closedForm`).** THE TOTAL FAR SUM OF THE HESSIAN KERNEL
    AT THE FIRST RUNG, IN CLOSED FORM: on every doubled torus whose sides are at least
    `2 (ρ + D_sh + 3)` it is at most 64 times the number of sites times
    `(a_ker β)² E (F + E) C_sh θ_sh^ρ`, for every radius `1 ≤ ρ ≤ c_sw β`. -/
theorem farTotal_hessKernel_le_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ρ : ℕ} (_hρ : 1 ≤ ρ) {β : ℝ}
        (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β) (X : rangeTangent L)
        (_hside : ∀ μ : Fin 4, 2 * (ρ + D_sh + 3) ≤ Nc μ),
        farTotal (N := Nc) (hessKernel (carrierRange L) (a_ker * β) β Nf
            (simpleGroupOneParamRegular L X)) ≤
          64 * ((Fintype.card (Site4D Nc) : ℝ) *
            ((a_ker * β) ^ 2 *
              (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
              (C_sh * θ_sh ^ ρ))) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hball⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf ρ hρ β hβ hρ_sw X hside
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hb0 : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
      (C_sh * θ_sh ^ ρ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn)))
      (mul_nonneg hC.le (pow_nonneg hθ0.le ρ))
  have hterm : ∀ μ' ν δ : Fin 4,
      farAbs (N := Nc) (crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
        (simpleGroupOneParamRegular L X)) μ' ν) δ ≤
      (Fintype.card (Site4D Nc) : ℝ) *
        ((a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
          (C_sh * θ_sh ^ ρ)) := by
    intro μ' ν δ
    refine farAbs_le_of_bound _ δ hb0 fun z hz ↦ ?_
    have h1 : ρ + D_sh < siteInfDist (0 : Site4D Nc) z :=
      lt_trans (Nat.lt_succ_self _) (far_layer_dist δ (hside δ) z hz)
    have h2 : ρ + D_sh < siteInfDist (0 : Site4D Nc) (shiftSite4D z ν) :=
      far_layer_shift_dist δ (hside δ) z hz ν
    exact hball hNf (0 : Site4D Nc) μ' hρ hβ hρ_sw X ((z, ν) : Link4D Nc) h1 h2
  unfold farTotal
  calc ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4,
        farAbs (N := Nc) (crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ' ν) δ
      ≤ ∑ _μ' : Fin 4, ∑ _ν : Fin 4, ∑ _δ : Fin 4,
          (Fintype.card (Site4D Nc) : ℝ) *
            ((a_ker * β) ^ 2 *
              (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
              (C_sh * θ_sh ^ ρ)) :=
        Finset.sum_le_sum fun μ' _ ↦ Finset.sum_le_sum fun ν _ ↦
          Finset.sum_le_sum fun δ _ ↦ hterm μ' ν δ
    _ = 64 * ((Fintype.card (Site4D Nc) : ℝ) *
          ((a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
            (C_sh * θ_sh ^ ρ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring

/-- **`STO4` (`hessKernel_thirdCoordinate_entries_closedForm`).** THE ENTRIES WITH A THIRD
    COORDINATE AT THE FIRST RUNG ON A CUBIC TORUS, IN CLOSED FORM: on the cubic doubled torus
    of side `M ≥ 2 (ρ + D_sh + 3)`, for pairwise different axes `α`, `γ`, `η` and a fourth
    `δ`, with `B = 64 V (a_ker β)² E (F + E) C_sh θ_sh^ρ`: the entries `(α, η)` of the cross
    kernels of `(α, γ)` and of `(γ, α)` differ by at most `½ M² B`; `T(αα; γ, η) +
    2 T(αγ; α, η)`, `2 T(ηα; α, γ) + T(ηγ; α, α)` and `T(δα; γ, η)` are each at most a
    polynomial in `M` times `B`. -/
theorem hessKernel_thirdCoordinate_entries_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {M M' : ℕ} [NeZero M] [NeZero M'] (_hM' : M' = 2 * M) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β) (X : rangeTangent L)
        (_hM : 2 * (ρ + D_sh + 3) ≤ M) {δ α γ η : Fin 4} (_hδα : δ ≠ α) (_hδγ : δ ≠ γ)
        (_hδη : δ ≠ η) (_hαγ : α ≠ γ) (_hαη : α ≠ η) (_hγη : γ ≠ η),
        |stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L) (a_ker * β) β
                (cube4 M') (simpleGroupOneParamRegular L X)) α γ) α η -
            stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L)
                (a_ker * β) β (cube4 M') (simpleGroupOneParamRegular L X)) γ α) α η| ≤
          1 / 2 * (M : ℝ) ^ 2 *
            (64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
              ((a_ker * β) ^ 2 *
                (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                (C_sh * θ_sh ^ ρ)))) ∧
        |stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L) (a_ker * β) β
                (cube4 M') (simpleGroupOneParamRegular L X)) α α) γ η +
            2 * stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L)
                (a_ker * β) β (cube4 M') (simpleGroupOneParamRegular L X)) α γ) α η| ≤
          3 / 2 * (((M : ℝ) + 1) * ((M : ℝ) / 2) ^ 2) *
            (64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
              ((a_ker * β) ^ 2 *
                (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                (C_sh * θ_sh ^ ρ)))) ∧
        |2 * stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L)
                (a_ker * β) β (cube4 M') (simpleGroupOneParamRegular L X)) η α) α γ +
            stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L) (a_ker * β) β
                (cube4 M') (simpleGroupOneParamRegular L X)) η γ) α α| ≤
          1 / 2 * ((((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) +
              ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) + (M : ℝ) / 2) *
            (64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
              ((a_ker * β) ^ 2 *
                (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                (C_sh * θ_sh ^ ρ)))) ∧
        |stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L) (a_ker * β) β
              (cube4 M') (simpleGroupOneParamRegular L X)) δ α) γ η| ≤
          1 / 2 * (((M : ℝ) + 1) * ((M : ℝ) / 2) ^ 2) *
            (64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
              ((a_ker * β) ^ 2 *
                (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                (C_sh * θ_sh ^ ρ)))) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hfar⟩ :=
    farTotal_hessKernel_le_closedForm L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro M M' _ _ hM' ρ hρ β hβ hρ_sw X hM δ α γ η hδα hδγ hδη hαγ hαη hγη
  have hq := cubicGaugeNullKernel_hessKernel (M := M) (carrierRange L) hM'
    (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u)
    (fun u ↦ charPlaq_inv (carrierRange L) (carrierRangeRep L) u) (a_ker * β) β
    (simpleGroupOneParamRegular L X)
  have hF := hfar (Nc := cube4 M) (Nf := cube4 M') (fun _ ↦ hM') hρ hβ hρ_sw X
    (fun _ ↦ hM)
  have hM2 : 2 ≤ M := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (abs_transpose_entry_le hq α γ α η).trans
      (mul_le_mul_of_nonneg_left hF (by positivity))
  · exact (abs_ownRow_add_two_third_le hq hM2 hαγ hαη hγη).trans
      (mul_le_mul_of_nonneg_left hF (by positivity))
  · exact (abs_thirdRow_two_mixed_add_square_le hq hM2 hαγ hαη).trans
      (mul_le_mul_of_nonneg_left hF (by positivity))
  · exact (abs_fourDistinct_entry_le hq hM2 hδα hδγ hδη hαγ hαη hγη).trans
      (mul_le_mul_of_nonneg_left hF (by positivity))

end

end Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D
