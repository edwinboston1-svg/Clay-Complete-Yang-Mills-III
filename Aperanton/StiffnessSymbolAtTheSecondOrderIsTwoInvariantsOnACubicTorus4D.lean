/-
  Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D
  On a cubic torus the stiffness symbol of a gauge-null kernel at the second order is a
  combination of the Maxwell form and of the second invariant of the curvature under the axis
  permutations, with two numbers: every entry of the sixteen stiffness tensors is the entry
  of one model tensor up to the layers at half the side, and the model tensor contracts to
  the two invariant forms.
-/
import Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D
import Aperanton.CurvatureFormIsOneNumberUnderTheSignedAxisPermutations4D
import Aperanton.SixteenMassesOfTheHessianFormAreAtMostTheirFarLayerSums4D

set_option linter.style.header false

/-!
# The stiffness symbol at the second order is two invariants on a cubic torus

## What it binds
The sixteen stiffness tensors `T(μ'μ; ρ, σ) = stiffTensor (crossKernel q μ' μ) ρ σ` of a
kernel on the links of a cubic torus with the five properties `CubicGaugeNullKernel`, the
total far sum `farTotal`, the Maxwell form `maxwellForm F = Σ_{μ,ν} F_μν²` and the second
invariant `anisoForm F = Σ_μ (Σ_ν F_μν)²` of the curvature forms, and the Hessian kernel of
the integrated slice at the first rung.

## What it proves
* `SSY0` (`exists_far_point`, `abs_mass_le_side_mul_farAbs`, `abs_sum_centredCoord_le`,
  `abs_ownFirstMoment_le`). THE TOTAL OF A CROSS KERNEL OF A GAUGE-NULL KERNEL IS AT MOST THE
  SIDE TIMES ITS FAR ABSOLUTE SUM along its direction (its layer sums are equal and one layer
  lies at half the side); the first moment along its direction is at most half the side
  times the absolute total.
* `SSY1` (`kd`, `maxwellTensor`, `anisoTensor`, `modelTensor`, `sum_modelTensor_eq`). THE
  MODEL TENSOR OF TWO NUMBERS `κ`, `r`, `(κ + 4r)` times the tensor of the Maxwell form minus
  `2r` times the tensor of the second invariant, and ITS CONTRACTION: on amplitudes `a` and
  a momentum `k`, with `F_μν = k_μ a_ν − k_ν a_μ`,
  `Σ modelTensor · a a k k = (κ/2 + 2r) maxwellForm F − 2r anisoForm F`.
* `SSY2` (the values of the model tensor on the eleven patterns of indices; `refKappa`,
  `refThird`, `transverse_eq_ref`, `third_eq_ref` and the seven bounds of the entries). On a
  cubic torus of side `M ≥ 2`, with `κ = T(00; 1, 1)` and `r = T(01; 1, 2)`: each entry is
  the value of its pattern up to a polynomial in `M` times `farTotal`.
* `SSY3` (`abs_entry_sub_modelTensor_le`). EVERY ENTRY: for all four indices,
  `|T(μ'μ; ρ, σ) − modelTensor κ r μ' μ ρ σ| ≤ M (M + 1)² farTotal`.
* `SSY4` (`abs_secondOrderSymbol_sub_twoInvariants_le`,
  `hessKernel_secondOrderSymbol_twoInvariants_closedForm`). THE SYMBOL AT THE SECOND ORDER IS
  TWO INVARIANTS: `Σ T(μ'μ; ρ, σ) a_μ' a_μ k_ρ k_σ` is `(κ/2 + 2r) maxwellForm F −
  2r anisoForm F` up to `M (M + 1)² farTotal (Σ|a|)² (Σ|k|)²`; at the first rung, for every
  compact connected simple Lie group, with `64 V (a_ker β)² E (F + E) C_sh θ_sh^ρ` in the
  place of `farTotal`.

## How it meets the other roots
A bilinear form on the curvature forms that is invariant under the signed axis permutations
is one number times the Maxwell form, and under the axis permutations alone there is a
second invariant. The stapled kernel is covariant under the axis permutations and not under
a reflection of an axis. Here the second-order symbol of the Hessian form of the integrated
slice is computed in those two invariants: the coefficient of the second invariant is `−2r`,
with `r` the entry `T(01; 1, 2)`, and the coefficient of the Maxwell form is `κ/2 + 2r`.

## Its strength
No named hypothesis. The far sums are bounded at the first rung only. The values of `κ` and
of `r` and their laws along the rungs are not treated. The count read from the finish line
of the named statements stays seven.

## The domain of the theorems
`SSY0`: every torus. `SSY1`: the four axes. `SSY2` to `SSY4`: every kernel on a cubic torus
of side at least 2 with the five properties; the closed form: every compact connected simple
Lie group, every cubic doubled torus of side at least `2 (ρ + D_sh + 3)`.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D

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
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.SixteenMassesOfTheHessianFormAreAtMostTheirFarLayerSums4D
open Aperanton.StapledKernelIsCovariantUnderTheAxisPermutations4D
open Aperanton.HessianFormIsCovariantUnderTheAxisPermutations4D
open Aperanton.StiffnessTensorOnACubicTorusIsOneTransverseNumber4D
open Aperanton.CurvatureFormIsOneNumberUnderTheSignedAxisPermutations4D
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
open Aperanton.PlaneMaxwellRelationOfTheIntegratedSliceInClosedForm4D
open Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D
open Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D

noncomputable section

/-! ## Section 0 (`SSY0`). The total and the first moment of a cross kernel -/

/-- **`SSY0` (`exists_far_point`).** On every circle there is a point whose centred coordinate
    is at least `n / 2 − 1` in absolute value. -/
theorem exists_far_point (n : ℕ) [NeZero n] :
    ∃ t : ZMod n, (n : ℝ) / 2 - 1 ≤ |centredCoord t| := by
  refine ⟨((n / 2 : ℕ) : ZMod n), ?_⟩
  have hv : (((n / 2 : ℕ) : ZMod n)).valMinAbs = ((n / 2 : ℕ) : ℤ) :=
    ZMod.valMinAbs_natCast_of_le_half (le_refl _)
  have hc : centredCoord ((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ℝ) := by
    unfold centredCoord
    rw [hv, Int.cast_natCast]
  rw [hc, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : n ≤ 2 * (n / 2) + 1 := by omega
  have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  linarith

/-- **`SSY0` (`abs_mass_le_side_mul_farAbs`).** THE TOTAL OF A CROSS KERNEL OF A GAUGE-NULL
    KERNEL IS AT MOST THE SIDE TIMES ITS FAR ABSOLUTE SUM along its direction. -/
theorem abs_mass_le_side_mul_farAbs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' ν : Fin 4) :
    |∑ z : Site4D N, crossKernel q μ' ν z| ≤ (N ν : ℝ) * farAbs (crossKernel q μ' ν) ν := by
  obtain ⟨t, ht⟩ := exists_far_point (N ν)
  have h := abs_sum_crossKernel_le_side_mul_layer_abs q hG μ' ν t
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  unfold farAbs
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : z ν = t
  · have hfar : (N ν : ℝ) / 2 - 1 ≤ |centredCoord (z ν)| := by
      rw [hz]
      exact ht
    rw [ite_eq_left hz, ite_eq_left hfar]
  · rw [ite_eq_right hz]
    split_ifs
    · exact abs_nonneg _
    · exact le_refl _

/-- **`SSY0` (`abs_sum_centredCoord_le`).** The sum of the centred coordinate over a circle of
    `n` points is at most `n (n / 2)` in absolute value. -/
theorem abs_sum_centredCoord_le (n : ℕ) [NeZero n] :
    |∑ t : ZMod n, centredCoord t| ≤ (n : ℝ) * ((n : ℝ) / 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ t ∈ (Finset.univ : Finset (ZMod n)), |centredCoord t| ≤ (n : ℝ) / 2 :=
    fun t _ ↦ abs_centredCoord_le_half t
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
  exact hs

/-- **`SSY0` (`abs_ownFirstMoment_le`).** In every row the first moment of the cross kernel of
    the direction `ν` along `ν` is at most half the side times its absolute total. -/
theorem abs_ownFirstMoment_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' ν : Fin 4) :
    |∑ z : Site4D N, crossKernel q μ' ν z * centredCoord (z ν)| ≤
      |∑ z : Site4D N, crossKernel q μ' ν z| * ((N ν : ℝ) / 2) := by
  have h := side_mul_crossFirstMoment_own_eq q hG μ' ν
  have hn : (0 : ℝ) < (N ν : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hS := abs_sum_centredCoord_le (N ν)
  have h2 : (N ν : ℝ) * |∑ z : Site4D N, crossKernel q μ' ν z * centredCoord (z ν)| ≤
      (N ν : ℝ) * (|∑ z : Site4D N, crossKernel q μ' ν z| * ((N ν : ℝ) / 2)) := by
    have e : (N ν : ℝ) * |∑ z : Site4D N, crossKernel q μ' ν z * centredCoord (z ν)| =
        |(N ν : ℝ) * ∑ z : Site4D N, crossKernel q μ' ν z * centredCoord (z ν)| := by
      rw [abs_mul, abs_of_pos hn]
    rw [e, h, abs_mul]
    have b := mul_le_mul_of_nonneg_left hS
      (abs_nonneg (∑ z : Site4D N, crossKernel q μ' ν z))
    linarith
  exact le_of_mul_le_mul_left h2 hn

/-! ## Section 1 (`SSY1`). The model tensor of two numbers and its contraction -/

/-- **`SSY1` (`kd`).** Kronecker's delta on the four axes, as a real number. -/
def kd (i j : Fin 4) : ℝ := if i = j then 1 else 0

/-- **`SSY1` (`kd_self`).** The delta of an axis with itself is one. -/
theorem kd_self (i : Fin 4) : kd i i = 1 := by
  unfold kd
  rw [ite_eq_left rfl]

/-- **`SSY1` (`kd_ne`).** The delta of two different axes is zero. -/
theorem kd_ne {i j : Fin 4} (h : i ≠ j) : kd i j = 0 := by
  unfold kd
  rw [ite_eq_right h]

/-- **`SSY1` (`maxwellTensor`).** The tensor of the Maxwell form `a² k² − (a · k)²` on
    `a_μ' a_μ k_ρ k_σ`, symmetric in `(ρ, σ)`. -/
def maxwellTensor (μ' μ ρ σ : Fin 4) : ℝ :=
  kd μ' μ * kd ρ σ - 1 / 2 * (kd μ' ρ * kd μ σ + kd μ' σ * kd μ ρ)

/-- **`SSY1` (`anisoTensor`).** The tensor of the second invariant
    `k² (Σa)² − 2 (Σk)(Σa)(a · k) + (Σk)² a²` on `a_μ' a_μ k_ρ k_σ`. -/
def anisoTensor (μ' μ ρ σ : Fin 4) : ℝ :=
  kd ρ σ - 1 / 2 * (kd μ σ + kd μ ρ + kd μ' σ + kd μ' ρ) + kd μ' μ

/-- **`SSY1` (`modelTensor`).** THE MODEL TENSOR OF THE TWO NUMBERS `κ` AND `r`. -/
def modelTensor (κ r : ℝ) (μ' μ ρ σ : Fin 4) : ℝ :=
  (κ + 4 * r) * maxwellTensor μ' μ ρ σ - 2 * r * anisoTensor μ' μ ρ σ

/-- **`SSY1` (`sum_modelTensor_eq`).** THE CONTRACTION OF THE MODEL TENSOR IS THE TWO
    INVARIANTS: on amplitudes `a` and a momentum `k`, with the curvature form
    `F_μν = k_μ a_ν − k_ν a_μ`, it is `(κ/2 + 2r)` times the Maxwell form minus `2r` times the
    second invariant. -/
theorem sum_modelTensor_eq (κ r : ℝ) (a k : Fin 4 → ℝ) :
    ∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        modelTensor κ r μ' μ ρ σ * (a μ' * a μ * (k ρ * k σ)) =
      (κ / 2 + 2 * r) * maxwellForm (fun μ ν ↦ k μ * a ν - k ν * a μ) -
        2 * r * anisoForm (fun μ ν ↦ k μ * a ν - k ν * a μ) := by
  have h01 : kd 0 1 = 0 := kd_ne (by decide)
  have h02 : kd 0 2 = 0 := kd_ne (by decide)
  have h03 : kd 0 3 = 0 := kd_ne (by decide)
  have h10 : kd 1 0 = 0 := kd_ne (by decide)
  have h12 : kd 1 2 = 0 := kd_ne (by decide)
  have h13 : kd 1 3 = 0 := kd_ne (by decide)
  have h20 : kd 2 0 = 0 := kd_ne (by decide)
  have h21 : kd 2 1 = 0 := kd_ne (by decide)
  have h23 : kd 2 3 = 0 := kd_ne (by decide)
  have h30 : kd 3 0 = 0 := kd_ne (by decide)
  have h31 : kd 3 1 = 0 := kd_ne (by decide)
  have h32 : kd 3 2 = 0 := kd_ne (by decide)
  simp only [Fin.sum_univ_four, modelTensor, maxwellTensor, anisoTensor, maxwellForm,
    anisoForm, kd_self, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]
  ring

/-- **`SSY1` (`abs_sum4_le`).** A fourfold sum over the axes whose terms are at most `E` times
    a weight is at most `E` times the sum of the weights. -/
theorem abs_sum4_le {f w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {E : ℝ}
    (h : ∀ i j m n, |f i j m n| ≤ E * w i j m n) :
    |∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, f i j m n| ≤
      E * ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, w i j m n := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ h i j m n)

/-- **`SSY1` (`sum4_abs_weights`).** The fourfold sum of the absolute amplitudes and momenta
    is the product of the squared sums. -/
theorem sum4_abs_weights (a k : Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        |a i| * |a j| * (|k m| * |k n|) =
      (∑ i : Fin 4, |a i|) ^ 2 * (∑ m : Fin 4, |k m|) ^ 2 := by
  simp only [Fin.sum_univ_four]
  ring

/-! ## Section 2 (`SSY2`). The values of the model tensor and the bounds of the entries -/

/-- **`SSY2` (`modelTensor_diag_own`).** Row equal to the direction, both coordinates equal to
    it: zero. -/
theorem modelTensor_diag_own (κ r : ℝ) (μ : Fin 4) : modelTensor κ r μ μ μ μ = 0 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self]
  ring

/-- **`SSY2` (`modelTensor_diag_transverse`).** Row equal to the direction, a transverse
    coordinate twice: `κ`. -/
theorem modelTensor_diag_transverse (κ r : ℝ) {μ ρ : Fin 4} (h : μ ≠ ρ) :
    modelTensor κ r μ μ ρ ρ = κ := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h]
  ring

/-- **`SSY2` (`modelTensor_diag_mixed`).** Row equal to the direction, its coordinate and a
    transverse one: zero. -/
theorem modelTensor_diag_mixed (κ r : ℝ) {μ σ : Fin 4} (h : μ ≠ σ) :
    modelTensor κ r μ μ μ σ = 0 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h]
  ring

/-- **`SSY2` (`modelTensor_diag_mixed'`).** The same with the two coordinates exchanged. -/
theorem modelTensor_diag_mixed' (κ r : ℝ) {μ ρ : Fin 4} (h : μ ≠ ρ) :
    modelTensor κ r μ μ ρ μ = 0 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h.symm]
  ring

/-- **`SSY2` (`modelTensor_diag_third`).** Row equal to the direction, two different
    transverse coordinates: `−2r`. -/
theorem modelTensor_diag_third (κ r : ℝ) {μ ρ σ : Fin 4} (h1 : μ ≠ ρ) (h2 : μ ≠ σ)
    (h3 : ρ ≠ σ) : modelTensor κ r μ μ ρ σ = -2 * r := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h1, kd_ne h2, kd_ne h3]
  ring

/-- **`SSY2` (`modelTensor_off_dirSquare`).** Row different from the direction, the
    direction's coordinate twice: zero. -/
theorem modelTensor_off_dirSquare (κ r : ℝ) {μ' μ : Fin 4} (h : μ' ≠ μ) :
    modelTensor κ r μ' μ μ μ = 0 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h]
  ring

/-- **`SSY2` (`modelTensor_off_rowSquare`).** Row different from the direction, the row's
    coordinate twice: zero. -/
theorem modelTensor_off_rowSquare (κ r : ℝ) {μ' μ : Fin 4} (h : μ' ≠ μ) :
    modelTensor κ r μ' μ μ' μ' = 0 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h.symm]
  ring

/-- **`SSY2` (`modelTensor_off_thirdSquare`).** Row different from the direction, a third
    coordinate twice: `−2r`. -/
theorem modelTensor_off_thirdSquare (κ r : ℝ) {μ' μ τ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ τ)
    (h2 : μ ≠ τ) : modelTensor κ r μ' μ τ τ = -2 * r := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h1, kd_ne h2]
  ring

/-- **`SSY2` (`modelTensor_off_plane`).** Row different from the direction, the coordinates of
    the direction and of the row: `−κ/2`. -/
theorem modelTensor_off_plane (κ r : ℝ) {μ' μ : Fin 4} (h : μ' ≠ μ) :
    modelTensor κ r μ' μ μ μ' = -κ / 2 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h.symm]
  ring

/-- **`SSY2` (`modelTensor_off_plane'`).** The same with the two coordinates exchanged. -/
theorem modelTensor_off_plane' (κ r : ℝ) {μ' μ : Fin 4} (h : μ' ≠ μ) :
    modelTensor κ r μ' μ μ' μ = -κ / 2 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h.symm]
  ring

/-- **`SSY2` (`modelTensor_off_dirThird`).** Row different from the direction, the direction's
    coordinate and a third: `r`. -/
theorem modelTensor_off_dirThird (κ r : ℝ) {μ' μ τ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ τ)
    (h2 : μ ≠ τ) : modelTensor κ r μ' μ μ τ = r := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h1, kd_ne h2]
  ring

/-- **`SSY2` (`modelTensor_off_thirdDir`).** The same with the two coordinates exchanged. -/
theorem modelTensor_off_thirdDir (κ r : ℝ) {μ' μ τ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ τ)
    (h2 : μ ≠ τ) : modelTensor κ r μ' μ τ μ = r := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h1, kd_ne h2,
    kd_ne h2.symm]
  ring

/-- **`SSY2` (`modelTensor_off_rowThird`).** Row different from the direction, the row's
    coordinate and a third: `r`. -/
theorem modelTensor_off_rowThird (κ r : ℝ) {μ' μ τ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ τ)
    (h2 : μ ≠ τ) : modelTensor κ r μ' μ μ' τ = r := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h.symm,
    kd_ne h1, kd_ne h2]
  ring

/-- **`SSY2` (`modelTensor_off_thirdRow`).** The same with the two coordinates exchanged. -/
theorem modelTensor_off_thirdRow (κ r : ℝ) {μ' μ τ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ τ)
    (h2 : μ ≠ τ) : modelTensor κ r μ' μ τ μ' = r := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_self, kd_ne h, kd_ne h.symm,
    kd_ne h1, kd_ne h1.symm, kd_ne h2]
  ring

/-- **`SSY2` (`modelTensor_off_four`).** Four different axes: zero. -/
theorem modelTensor_off_four (κ r : ℝ) {μ' μ ρ σ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ ρ)
    (h2 : μ' ≠ σ) (h3 : μ ≠ ρ) (h4 : μ ≠ σ) (h5 : ρ ≠ σ) : modelTensor κ r μ' μ ρ σ = 0 := by
  simp only [modelTensor, maxwellTensor, anisoTensor, kd_ne h, kd_ne h1, kd_ne h2, kd_ne h3,
    kd_ne h4, kd_ne h5]
  ring

/-- **`SSY2` (`refKappa`).** The transverse stiffness, read at the direction `0` and the
    coordinate `1`. -/
def refKappa {M : ℕ} [NeZero M] (q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ) : ℝ :=
  stiffTensor (crossKernel q 0 0) 1 1

/-- **`SSY2` (`refThird`).** The entry with a third coordinate, read at the row `0`, the
    direction `1` and the coordinates `1`, `2`. -/
def refThird {M : ℕ} [NeZero M] (q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ) : ℝ :=
  stiffTensor (crossKernel q 0 1) 1 2

/-- **`SSY2` (`farTotal_nonneg`).** The total far sum is not negative. -/
theorem farTotal_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (q : Link4D N → Link4D N → ℝ) :
    0 ≤ farTotal q := by
  unfold farTotal
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ farAbs_nonneg _ _

/-- **`SSY2` (`transverse_eq_ref`).** Every transverse stiffness is the reference one. -/
theorem transverse_eq_ref {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    {μ ρ : Fin 4} (h : μ ≠ ρ) : stiffTensor (crossKernel q μ μ) ρ ρ = refKappa q := by
  obtain ⟨τ, h1, h2⟩ := exists_perm_map_pair (show (0 : Fin 4) ≠ 1 by decide) h
  have e := hq.perm2 τ 0 0 1 1
  rw [h1, h2] at e
  exact e

/-- **`SSY2` (`third_eq_ref`).** Every entry at the direction's coordinate and a third is the
    reference one. -/
theorem third_eq_ref {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    {μ' ν ρ : Fin 4} (h1 : μ' ≠ ν) (h2 : μ' ≠ ρ) (h3 : ν ≠ ρ) :
    stiffTensor (crossKernel q μ' ν) ν ρ = refThird q :=
  thirdEntry_eq_of_triples hq (show (0 : Fin 4) ≠ 1 by decide)
    (show (0 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 2 by decide) h1 h2 h3

/-- **`SSY2` (`abs_mass_le_far`).** On a cubic torus every total of a cross kernel is at most
    the side times the total far sum. -/
theorem abs_mass_le_far {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (μ' ν : Fin 4) :
    |∑ z : Site4D (cube4 M), crossKernel q μ' ν z| ≤ (M : ℝ) * farTotal q := by
  have h : |∑ z : Site4D (cube4 M), crossKernel q μ' ν z| ≤
      (M : ℝ) * farAbs (crossKernel q μ' ν) ν :=
    abs_mass_le_side_mul_farAbs q hq.gaugeNull μ' ν
  exact h.trans (mul_le_mul_of_nonneg_left (farAbs_le_farTotal q μ' ν ν) (Nat.cast_nonneg _))

/-- **`SSY2` (`abs_own_entry_le_far`).** The entry at the direction's own coordinate twice is
    at most `M³ / 8` times the total far sum, in every row. -/
theorem abs_own_entry_le_far {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (μ' ν : Fin 4) :
    |stiffTensor (crossKernel q μ' ν) ν ν| ≤ (M : ℝ) ^ 3 / 8 * farTotal q := by
  have h : |stiffTensor (crossKernel q μ' ν) ν ν| ≤
      |∑ z : Site4D (cube4 M), crossKernel q μ' ν z| * (M : ℝ) ^ 2 / 8 :=
    abs_crossTensor_own_le_total q hq.gaugeNull μ' ν
  have hm := abs_mass_le_far hq μ' ν
  have b := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 / 8)
  linarith

/-- **`SSY2` (`abs_ownFirstMoment_le_far`).** The first moment along the direction's own
    coordinate is at most `M² / 2` times the total far sum, in every row. -/
theorem abs_ownFirstMoment_le_far {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (μ' ν : Fin 4) :
    |∑ z : Site4D (cube4 M), crossKernel q μ' ν z * centredCoord (z ν)| ≤
      (M : ℝ) ^ 2 / 2 * farTotal q := by
  have h : |∑ z : Site4D (cube4 M), crossKernel q μ' ν z * centredCoord (z ν)| ≤
      |∑ z : Site4D (cube4 M), crossKernel q μ' ν z| * ((M : ℝ) / 2) :=
    abs_ownFirstMoment_le q hq.gaugeNull μ' ν
  have hm := abs_mass_le_far hq μ' ν
  have b := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ (M : ℝ) / 2)
  linarith

/-- **`SSY2` (`abs_rowCoordSquare_le`).** The entry at the row's coordinate twice is at most
    `(M²/2 + M³/8)` times the total far sum. -/
theorem abs_rowCoordSquare_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (μ' μ : Fin 4) :
    |stiffTensor (crossKernel q μ' μ) μ' μ'| ≤
      (1 / 2 * (M : ℝ) ^ 2 + (M : ℝ) ^ 3 / 8) * farTotal q := by
  have h1 := abs_transpose_entry_le hq μ' μ μ' μ'
  have h2 := abs_own_entry_le_far hq μ μ'
  have h3 := abs_sub_abs_le_abs_sub (stiffTensor (crossKernel q μ' μ) μ' μ')
    (stiffTensor (crossKernel q μ μ') μ' μ')
  linarith

/-- **`SSY2` (`abs_rowCoordThird_sub_le`).** The entry at the row's coordinate and a third is
    `r` up to `½ M²` times the total far sum. -/
theorem abs_rowCoordThird_sub_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    {μ' μ τ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ τ) (h2 : μ ≠ τ) :
    |stiffTensor (crossKernel q μ' μ) μ' τ - refThird q| ≤
      1 / 2 * (M : ℝ) ^ 2 * farTotal q := by
  have h3 := abs_transpose_entry_le hq μ' μ μ' τ
  rw [third_eq_ref hq h.symm h2 h1] at h3
  exact h3

/-- **`SSY2` (`abs_ownRow_third_add_le`).** Row equal to the direction, two different
    transverse coordinates: the entry is `−2r` up to a polynomial in `M` times the total far
    sum. -/
theorem abs_ownRow_third_add_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {μ ρ σ : Fin 4} (h1 : μ ≠ ρ) (h2 : μ ≠ σ) (h3 : ρ ≠ σ) :
    |stiffTensor (crossKernel q μ μ) ρ σ + 2 * refThird q| ≤
      (3 / 2 * (((M : ℝ) + 1) * ((M : ℝ) / 2) ^ 2) + (M : ℝ) ^ 2) * farTotal q := by
  have a := abs_ownRow_add_two_third_le hq hM h1 h2 h3
  have b := abs_rowCoordThird_sub_le hq h1 h2 h3
  have e : stiffTensor (crossKernel q μ μ) ρ σ + 2 * refThird q =
      (stiffTensor (crossKernel q μ μ) ρ σ + 2 * stiffTensor (crossKernel q μ ρ) μ σ) -
        2 * (stiffTensor (crossKernel q μ ρ) μ σ - refThird q) := by
    ring
  rw [e]
  have c := abs_sub
    (stiffTensor (crossKernel q μ μ) ρ σ + 2 * stiffTensor (crossKernel q μ ρ) μ σ)
    (2 * (stiffTensor (crossKernel q μ ρ) μ σ - refThird q))
  have d : |2 * (stiffTensor (crossKernel q μ ρ) μ σ - refThird q)| =
      2 * |stiffTensor (crossKernel q μ ρ) μ σ - refThird q| := by
    rw [abs_mul, abs_two]
  linarith

/-- **`SSY2` (`abs_thirdSquare_add_le`).** Row different from the direction, a third
    coordinate twice: the entry is `−2r` up to a polynomial in `M` times the total far
    sum. -/
theorem abs_thirdSquare_add_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {μ' μ τ : Fin 4} (h : μ' ≠ μ) (h1 : μ' ≠ τ) (h2 : μ ≠ τ) :
    |stiffTensor (crossKernel q μ' μ) τ τ + 2 * refThird q| ≤
      1 / 2 * ((((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) +
        ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) + (M : ℝ) / 2) * farTotal q := by
  have a := abs_thirdRow_two_mixed_add_square_le hq hM (α := τ) (γ := μ) (ρ := μ') h2.symm
    h1.symm
  rw [third_eq_ref hq h1 h h2.symm] at a
  have e : stiffTensor (crossKernel q μ' μ) τ τ + 2 * refThird q =
      2 * refThird q + stiffTensor (crossKernel q μ' μ) τ τ := by
    ring
  rw [e]
  exact a

/-- **`SSY2` (`abs_planeMixed_add_le`).** Row different from the direction, the coordinates of
    the direction and of the row: the entry is `−κ/2` up to a polynomial in `M` times the
    total far sum (the relation in a coordinate plane). -/
theorem abs_planeMixed_add_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {μ' μ : Fin 4} (h : μ' ≠ μ) :
    |stiffTensor (crossKernel q μ' μ) μ μ' + refKappa q / 2| ≤
      1 / 4 * ((M : ℝ) / 2 + (((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) +
        ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2)) * farTotal q := by
  have h1 : |stiffnessCoeff q μ' μ + 2 * stiffTensor (crossKernel q μ' μ) μ μ'| ≤
      1 / 2 * ((M : ℝ) / 2 * farAbs (dirKernel q μ') μ +
        (((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) * farAbs (dirKernel q μ') μ' +
        ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) *
          farAbs (crossKernel q μ' μ) μ) :=
    abs_transverse_add_two_mixed_le q hq.gaugeNull h.symm
      (fun z ↦ dirKernel_neg_of_symm_translation q hq.symm hq.translation μ' z) hM hM
  have hκ : stiffnessCoeff q μ' μ = refKappa q := by
    rw [stiffnessCoeff_eq_stiffTensor]
    exact transverse_eq_ref hq h
  rw [hκ] at h1
  have f1 : farAbs (dirKernel q μ') μ ≤ farTotal q := farAbs_le_farTotal q μ' μ' μ
  have f2 : farAbs (dirKernel q μ') μ' ≤ farTotal q := farAbs_le_farTotal q μ' μ' μ'
  have f3 := farAbs_le_farTotal q μ' μ μ
  have c0 : (0 : ℝ) ≤ (M : ℝ) / 2 := by positivity
  have c1 : (0 : ℝ) ≤ (((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) := by positivity
  have c2 : (0 : ℝ) ≤ ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) := by positivity
  have b1 := mul_le_mul_of_nonneg_left f1 c0
  have b2 := mul_le_mul_of_nonneg_left f2 c1
  have b3 := mul_le_mul_of_nonneg_left f3 c2
  have e : stiffTensor (crossKernel q μ' μ) μ μ' + refKappa q / 2 =
      1 / 2 * (refKappa q + 2 * stiffTensor (crossKernel q μ' μ) μ μ') := by
    ring
  rw [e, abs_mul]
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h12]
  linarith

/-- **`SSY2` (`abs_ownRow_mixed_le`).** Row equal to the direction, its coordinate and a
    transverse one: the entry is at most a polynomial in `M` times the total far sum. -/
theorem abs_ownRow_mixed_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {μ σ : Fin 4} (h : μ ≠ σ) :
    |stiffTensor (crossKernel q μ μ) μ σ| ≤
      (1 / 4 * ((((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) +
          ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2)) +
        1 / 4 * (M : ℝ) ^ 2 + (M : ℝ) ^ 3 / 16 + 1 / 4 * (M : ℝ) + (M : ℝ) ^ 2 / 8) *
        farTotal q := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hX : |2 * stiffTensor (crossKernel q μ μ) μ σ + stiffTensor (crossKernel q μ σ) μ μ +
        1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ)| ≤
      1 / 2 * ((((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) *
          farAbs (crossKernel q μ σ) σ +
        ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) *
          farAbs (crossKernel q μ μ) μ) :=
    abs_two_mixed_add_square_row_le q hq.gaugeNull μ h hM hM
  have hT' := abs_rowCoordSquare_le hq μ σ
  have t := firstMoment_transpose_eq q hq.symm hq.translation μ σ μ
  have hA : |∑ z : Site4D (cube4 M), crossKernel q σ μ z * antiDef (z μ)| ≤
      (M : ℝ) * farAbs (crossKernel q σ μ) μ :=
    abs_sum_mul_farWeight_le (crossKernel q σ μ) μ (fun z ↦ antiDef (z μ))
      (fun z ↦ abs_antiDef_le (z μ)) (fun z hz ↦ antiDef_eq_zero_of_not_far (z μ) hz)
  have hFm' := abs_ownFirstMoment_le_far hq σ μ
  have hFm : |∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ)| ≤
      ((M : ℝ) + (M : ℝ) ^ 2 / 2) * farTotal q := by
    rw [t]
    have s := abs_sub (∑ z : Site4D (cube4 M), crossKernel q σ μ z * antiDef (z μ))
      (∑ z : Site4D (cube4 M), crossKernel q σ μ z * centredCoord (z μ))
    have b := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q σ μ μ) hM0
    linarith
  have c1 : (0 : ℝ) ≤ (((M : ℝ) / 2) ^ 2 + (M : ℝ) / 2) * ((M : ℝ) + 1) := by positivity
  have c2 : (0 : ℝ) ≤ ((M : ℝ) + 1) * (2 * (M : ℝ) + 2) * ((M : ℝ) / 2) := by positivity
  have b1 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q μ σ σ) c1
  have b2 := mul_le_mul_of_nonneg_left (farAbs_le_farTotal q μ μ μ) c2
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have e : stiffTensor (crossKernel q μ μ) μ σ =
      1 / 2 * ((2 * stiffTensor (crossKernel q μ μ) μ σ +
            stiffTensor (crossKernel q μ σ) μ μ +
            1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ) -
          stiffTensor (crossKernel q μ σ) μ μ) -
        1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ)) := by
    ring
  have a1 := abs_sub
    (2 * stiffTensor (crossKernel q μ μ) μ σ + stiffTensor (crossKernel q μ σ) μ μ +
        1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ) -
      stiffTensor (crossKernel q μ σ) μ μ)
    (1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ))
  have a2 := abs_sub
    (2 * stiffTensor (crossKernel q μ μ) μ σ + stiffTensor (crossKernel q μ σ) μ μ +
      1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ))
    (stiffTensor (crossKernel q μ σ) μ μ)
  have a3 : |1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ)| =
      1 / 2 * |∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ)| := by
    rw [abs_mul, h12]
  have hgoal : |stiffTensor (crossKernel q μ μ) μ σ| =
      1 / 2 * |(2 * stiffTensor (crossKernel q μ μ) μ σ +
            stiffTensor (crossKernel q μ σ) μ μ +
            1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ) -
          stiffTensor (crossKernel q μ σ) μ μ) -
        1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ σ z * centredCoord (z μ)| := by
    conv_lhs => rw [e]
    rw [abs_mul, h12]
  rw [hgoal]
  linarith

/-! ## Section 3 (`SSY3`). Every entry against the model tensor -/

/-- **`SSY3` (`abs_diag_entry_sub_modelTensor_le`).** The entries of the tensors of the four
    kernels of one direction against the model tensor. -/
theorem abs_diag_entry_sub_modelTensor_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) (μ ρ σ : Fin 4) :
    |stiffTensor (crossKernel q μ μ) ρ σ - modelTensor (refKappa q) (refThird q) μ μ ρ σ| ≤
      (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q := by
  have hF0 := farTotal_nonneg q
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have f1 := mul_nonneg hM0 hF0
  have f2 := mul_nonneg (pow_nonneg hM0 2) hF0
  have f3 := mul_nonneg (pow_nonneg hM0 3) hF0
  by_cases hρσ : ρ = σ
  · rw [hρσ]
    by_cases hσμ : σ = μ
    · rw [hσμ, modelTensor_diag_own, sub_zero]
      have h := abs_own_entry_le_far hq μ μ
      linarith
    · have hne : μ ≠ σ := fun hc ↦ hσμ hc.symm
      rw [modelTensor_diag_transverse _ _ hne, transverse_eq_ref hq hne, sub_self, abs_zero]
      linarith
  · by_cases hρμ : ρ = μ
    · have hne : μ ≠ σ := fun hc ↦ hρσ (hρμ.trans hc)
      rw [hρμ, modelTensor_diag_mixed _ _ hne, sub_zero]
      have h := abs_ownRow_mixed_le hq hM hne
      linarith
    · by_cases hσμ : σ = μ
      · have hne : μ ≠ ρ := fun hc ↦ hρμ hc.symm
        rw [hσμ, modelTensor_diag_mixed' _ _ hne, sub_zero,
          stiffTensor_comm (crossKernel q μ μ) ρ μ]
        have h := abs_ownRow_mixed_le hq hM hne
        linarith
      · have h1 : μ ≠ ρ := fun hc ↦ hρμ hc.symm
        have h2 : μ ≠ σ := fun hc ↦ hσμ hc.symm
        rw [modelTensor_diag_third _ _ h1 h2 hρσ]
        have h := abs_ownRow_third_add_le hq hM h1 h2 hρσ
        have e : stiffTensor (crossKernel q μ μ) ρ σ - -2 * refThird q =
            stiffTensor (crossKernel q μ μ) ρ σ + 2 * refThird q := by
          ring
        rw [e]
        linarith

/-- **`SSY3` (`abs_offDiag_entry_sub_modelTensor_le`).** The entries of the tensors of the
    twelve cross kernels of two different directions against the model tensor. -/
theorem abs_offDiag_entry_sub_modelTensor_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) {μ' μ : Fin 4} (h : μ' ≠ μ) (ρ σ : Fin 4) :
    |stiffTensor (crossKernel q μ' μ) ρ σ -
        modelTensor (refKappa q) (refThird q) μ' μ ρ σ| ≤
      (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q := by
  have hF0 := farTotal_nonneg q
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have f1 := mul_nonneg hM0 hF0
  have f2 := mul_nonneg (pow_nonneg hM0 2) hF0
  have f3 := mul_nonneg (pow_nonneg hM0 3) hF0
  by_cases hρσ : ρ = σ
  · rw [hρσ]
    by_cases hσμ : σ = μ
    · rw [hσμ, modelTensor_off_dirSquare _ _ h, sub_zero]
      have h1 := abs_own_entry_le_far hq μ' μ
      linarith
    · by_cases hσμ' : σ = μ'
      · rw [hσμ', modelTensor_off_rowSquare _ _ h, sub_zero]
        have h1 := abs_rowCoordSquare_le hq μ' μ
        linarith
      · have h1 : μ' ≠ σ := fun hc ↦ hσμ' hc.symm
        have h2 : μ ≠ σ := fun hc ↦ hσμ hc.symm
        rw [modelTensor_off_thirdSquare _ _ h h1 h2]
        have h3 := abs_thirdSquare_add_le hq hM h h1 h2
        have e : stiffTensor (crossKernel q μ' μ) σ σ - -2 * refThird q =
            stiffTensor (crossKernel q μ' μ) σ σ + 2 * refThird q := by
          ring
        rw [e]
        linarith
  · by_cases hρ1 : ρ = μ'
    · have hσ1 : μ' ≠ σ := fun hc ↦ hρσ (hρ1.trans hc)
      by_cases hσ2 : σ = μ
      · rw [hρ1, hσ2, modelTensor_off_plane' _ _ h,
          stiffTensor_comm (crossKernel q μ' μ) μ' μ]
        have h3 := abs_planeMixed_add_le hq hM h
        have e : stiffTensor (crossKernel q μ' μ) μ μ' - -refKappa q / 2 =
            stiffTensor (crossKernel q μ' μ) μ μ' + refKappa q / 2 := by
          ring
        rw [e]
        linarith
      · have h2 : μ ≠ σ := fun hc ↦ hσ2 hc.symm
        rw [hρ1, modelTensor_off_rowThird _ _ h hσ1 h2]
        have h3 := abs_rowCoordThird_sub_le hq h hσ1 h2
        linarith
    · by_cases hρ2 : ρ = μ
      · have hσ2 : μ ≠ σ := fun hc ↦ hρσ (hρ2.trans hc)
        by_cases hσ1 : σ = μ'
        · rw [hρ2, hσ1, modelTensor_off_plane _ _ h]
          have h3 := abs_planeMixed_add_le hq hM h
          have e : stiffTensor (crossKernel q μ' μ) μ μ' - -refKappa q / 2 =
              stiffTensor (crossKernel q μ' μ) μ μ' + refKappa q / 2 := by
            ring
          rw [e]
          linarith
        · have h1 : μ' ≠ σ := fun hc ↦ hσ1 hc.symm
          rw [hρ2, modelTensor_off_dirThird _ _ h h1 hσ2, third_eq_ref hq h h1 hσ2, sub_self,
            abs_zero]
          linarith
      · have hρ1' : μ' ≠ ρ := fun hc ↦ hρ1 hc.symm
        have hρ2' : μ ≠ ρ := fun hc ↦ hρ2 hc.symm
        by_cases hσ1 : σ = μ'
        · rw [hσ1, modelTensor_off_thirdRow _ _ h hρ1' hρ2',
            stiffTensor_comm (crossKernel q μ' μ) ρ μ']
          have h3 := abs_rowCoordThird_sub_le hq h hρ1' hρ2'
          linarith
        · by_cases hσ2 : σ = μ
          · rw [hσ2, modelTensor_off_thirdDir _ _ h hρ1' hρ2',
              stiffTensor_comm (crossKernel q μ' μ) ρ μ, third_eq_ref hq h hρ1' hρ2',
              sub_self, abs_zero]
            linarith
          · have h1 : μ' ≠ σ := fun hc ↦ hσ1 hc.symm
            have h2 : μ ≠ σ := fun hc ↦ hσ2 hc.symm
            rw [modelTensor_off_four _ _ h hρ1' h1 hρ2' h2 hρσ, sub_zero]
            have h3 := abs_fourDistinct_entry_le hq hM h hρ1' h1 hρ2' h2 hρσ
            linarith

/-- **`SSY3` (`abs_entry_sub_modelTensor_le`).** EVERY ENTRY OF THE SIXTEEN STIFFNESS TENSORS
    IS THE ENTRY OF THE MODEL TENSOR OF TWO NUMBERS, up to `M (M + 1)²` times the total far
    sum: on a cubic torus of side `M ≥ 2`, with `κ` the transverse stiffness and `r` the
    entry at the direction's coordinate and a third. -/
theorem abs_entry_sub_modelTensor_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) (μ' μ ρ σ : Fin 4) :
    |stiffTensor (crossKernel q μ' μ) ρ σ -
        modelTensor (refKappa q) (refThird q) μ' μ ρ σ| ≤
      (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q := by
  by_cases h : μ' = μ
  · rw [h]
    exact abs_diag_entry_sub_modelTensor_le hq hM μ ρ σ
  · exact abs_offDiag_entry_sub_modelTensor_le hq hM h ρ σ

/-! ## Section 4 (`SSY4`). The symbol at the second order in the two invariants -/

/-- **`SSY4` (`abs_secondOrderSymbol_sub_twoInvariants_le`).** THE STIFFNESS SYMBOL AT THE
    SECOND ORDER IS TWO INVARIANTS: on a cubic torus of side `M ≥ 2`, for amplitudes `a` and
    a momentum `k` with the curvature form `F_μν = k_μ a_ν − k_ν a_μ`, the sixteen stiffness
    tensors on `a a k k` are `(κ/2 + 2r)` times the Maxwell form minus `2r` times the second
    invariant, up to `M (M + 1)²` times the total far sum times `(Σ|a|)² (Σ|k|)²`. -/
theorem abs_secondOrderSymbol_sub_twoInvariants_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) (a k : Fin 4 → ℝ) :
    |∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          stiffTensor (crossKernel q μ' μ) ρ σ * (a μ' * a μ * (k ρ * k σ)) -
        ((refKappa q / 2 + 2 * refThird q) *
            maxwellForm (fun μ ν ↦ k μ * a ν - k ν * a μ) -
          2 * refThird q * anisoForm (fun μ ν ↦ k μ * a ν - k ν * a μ))| ≤
      (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q *
        ((∑ μ : Fin 4, |a μ|) ^ 2 * (∑ ρ : Fin 4, |k ρ|) ^ 2) := by
  rw [← sum_modelTensor_eq (refKappa q) (refThird q) a k]
  have e : ∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          stiffTensor (crossKernel q μ' μ) ρ σ * (a μ' * a μ * (k ρ * k σ)) -
        ∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          modelTensor (refKappa q) (refThird q) μ' μ ρ σ * (a μ' * a μ * (k ρ * k σ)) =
      ∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (stiffTensor (crossKernel q μ' μ) ρ σ -
          modelTensor (refKappa q) (refThird q) μ' μ ρ σ) * (a μ' * a μ * (k ρ * k σ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [e]
  refine (abs_sum4_le
    (f := fun μ' μ ρ σ ↦ (stiffTensor (crossKernel q μ' μ) ρ σ -
      modelTensor (refKappa q) (refThird q) μ' μ ρ σ) * (a μ' * a μ * (k ρ * k σ)))
    (w := fun μ' μ ρ σ ↦ |a μ'| * |a μ| * (|k ρ| * |k σ|))
    (E := (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q) fun μ' μ ρ σ ↦ ?_).trans ?_
  · show |(stiffTensor (crossKernel q μ' μ) ρ σ -
        modelTensor (refKappa q) (refThird q) μ' μ ρ σ) * (a μ' * a μ * (k ρ * k σ))| ≤
      (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q * (|a μ'| * |a μ| * (|k ρ| * |k σ|))
    have h1 := abs_entry_sub_modelTensor_le hq hM μ' μ ρ σ
    have h2 : |a μ' * a μ * (k ρ * k σ)| = |a μ'| * |a μ| * (|k ρ| * |k σ|) := by
      rw [abs_mul, abs_mul, abs_mul]
    rw [abs_mul, h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [sum4_abs_weights]

/-- **`SSY4` (`hessKernel_secondOrderSymbol_twoInvariants_closedForm`).** AT THE FIRST RUNG, IN
    CLOSED FORM: on the cubic doubled torus of side `M ≥ 2 (ρ + D_sh + 3)`, at the unit
    coarse field, for every compact connected simple Lie group, the sixteen stiffness tensors
    of the Hessian kernel of the integrated slice on `a a k k` are `(κ/2 + 2r)` times the
    Maxwell form minus `2r` times the second invariant of the curvature form `k ∧ a`, up to
    `M (M + 1)² · 64 V (a_ker β)² E (F + E) C_sh θ_sh^ρ · (Σ|a|)² (Σ|k|)²`. -/
theorem hessKernel_secondOrderSymbol_twoInvariants_closedForm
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
        (_hM : 2 * (ρ + D_sh + 3) ≤ M) (a k : Fin 4 → ℝ),
        |∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
              stiffTensor (N := cube4 M) (crossKernel (hessKernel (carrierRange L)
                (a_ker * β) β (cube4 M') (simpleGroupOneParamRegular L X)) μ' μ) τ σ *
                (a μ' * a μ * (k τ * k σ)) -
            ((refKappa (M := M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
                    (simpleGroupOneParamRegular L X)) / 2 +
                  2 * refThird (M := M) (hessKernel (carrierRange L) (a_ker * β) β
                    (cube4 M') (simpleGroupOneParamRegular L X))) *
                maxwellForm (fun μ ν ↦ k μ * a ν - k ν * a μ) -
              2 * refThird (M := M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
                  (simpleGroupOneParamRegular L X)) *
                anisoForm (fun μ ν ↦ k μ * a ν - k ν * a μ))| ≤
          (M : ℝ) * ((M : ℝ) + 1) ^ 2 *
              (64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
                ((a_ker * β) ^ 2 *
                  (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                  (C_sh * θ_sh ^ ρ)))) *
            ((∑ μ : Fin 4, |a μ|) ^ 2 * (∑ τ : Fin 4, |k τ|) ^ 2) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hfar⟩ :=
    farTotal_hessKernel_le_closedForm L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro M M' _ _ hM' ρ hρ β hβ hρ_sw X hM a k
  have hq := cubicGaugeNullKernel_hessKernel (M := M) (carrierRange L) hM'
    (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u)
    (fun u ↦ charPlaq_inv (carrierRange L) (carrierRangeRep L) u) (a_ker * β) β
    (simpleGroupOneParamRegular L X)
  have hF := hfar (Nc := cube4 M) (Nf := cube4 M') (fun _ ↦ hM') hρ hβ hρ_sw X
    (fun _ ↦ hM)
  have hM2 : 2 ≤ M := by omega
  exact (abs_secondOrderSymbol_sub_twoInvariants_le hq hM2 a k).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by positivity))
      (by positivity))

end

end Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D
