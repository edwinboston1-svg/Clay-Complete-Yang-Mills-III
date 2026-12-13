/-
  Aperanton.HessianFormOnCosineLinkWavesIsTwoInvariantsAtTheSecondOrder4D
  The Hessian form of the integrated slice on a link field of one cosine wave with an
  amplitude for each direction: on a cubic torus it is the squared norm of the wave times the
  two invariant forms of the curvature with the two numbers of the stiffness symbol, up to
  the layers at half the side and a fourth-moment remainder; in closed form at the first
  rung.
-/
import Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D

set_option linter.style.header false

/-!
# The Hessian form on cosine link waves is two invariants at the second order

## What it binds
The form `Σ_{e'} (Σ_e q e' e X e) X e'` of a kernel on the links of a torus on a plane-wave
link field `waveLinkField`, the cosine and the stiffness expansions of the cross kernels,
the model tensor of two numbers and the two invariant forms `maxwellForm`, `anisoForm`, the
total far sum `farTotal`, the moments of the cross kernels in the centred norm, and the
Hessian form `hessForm` of the integrated slice at the unit coarse field of the first rung.

## What it proves
* `HCW0` (`abs_sum2_le`, `sum2_abs_weights`, `cosLinkWave`, `linkForm_cosLinkWave`). The
  link field `cosLinkWave n α` carries the amplitude `α μ` times the cosine wave of the
  momentum `n` on the links of the direction `μ`; a form that is invariant under the
  translations is, on it, the squared norm of the wave times the cosine transforms of the
  sixteen cross kernels on `α_μ' α_μ`.
* `HCW1` (`abs_cosSymbol_sub_le`). THE COSINE TRANSFORM OF ONE KERNEL: its total plus its
  stiffness tensor on the momentum, within `½ P⁴` times its fourth moment in the centred
  norm, `P` a bound of the components of the momentum.
* `HCW2` (`abs_linkForm_cosLinkWave_sub_twoInvariants_le`). ON A CUBIC TORUS, for a kernel
  with the five properties: the form on `cosLinkWave n α` is the squared norm of the wave
  times `(κ/2 + 2r) maxwellForm F − 2r anisoForm F`, `F = k ∧ α`, `k_ν = 2π n_ν / M`, up to
  the squared norm times `(Σ|α|)² (M farTotal + M (M + 1)² farTotal (Σ|k|)² + ½ P⁴ m₄)`,
  `m₄` a bound of the fourth moments of the sixteen cross kernels.
* `HCW3` (`farTotal_le_of_far_bound`, `hessKernel_crossMoment_le_of_ball`,
  `abs_hessForm_cosLinkWave_sub_twoInvariants_le_closedForm`). AT THE FIRST RUNG, IN CLOSED
  FORM: for every compact connected simple Lie group, at the unit coarse field, on the cubic
  doubled torus of side `M ≥ 2 (ρ + D_sh + 3)`, the Hessian form on `cosLinkWave n α` is the
  squared norm of the wave times the two invariants, with `64 V (a_ker β)² E (F + E) C_sh
  θ_sh^ρ` for `farTotal` and the bound `hessMomentBound` at `p = 4` for `m₄`.

## How it meets the other roots
The second derivative of the integrated slice on a cosine wave of ONE direction is its mass
term plus its stiffness on the momentum within a fourth-moment remainder. A link field has
four directions; with the amplitudes of all four the form reads the sixteen cross kernels,
and their second-order symbol is two invariant forms of the curvature with two numbers. This
module puts the two together: the quadratic clause of the stiffness theorem at the unit
coarse field of the first rung, on cosine link waves, with its second invariant.

## Its strength
No named hypothesis. The cosine transform is even in the momentum, so no term of odd order
enters; a link field with a sine part reads the sine transforms of the cross kernels, which
are not treated here. The far sums and the moments are bounded at the first rung only. The
values of `κ` and `r` and their laws along the rungs are not treated. The count read from
the finish line of the named statements stays seven.

## The domain of the theorems
`HCW0`, `HCW1`: every torus. `HCW2`: every kernel on a cubic torus of side at least 2 with
the five properties. `HCW3`: every compact connected simple Lie group, every cubic doubled
torus of side at least `2 (ρ + D_sh + 3)`, every radius `1 ≤ ρ ≤ c_sw β`, every `β ≥ β_sh`.
-/

set_option autoImplicit false

namespace Aperanton.HessianFormOnCosineLinkWavesIsTwoInvariantsAtTheSecondOrder4D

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
open Aperanton.CurvatureFormIsOneNumberUnderTheSignedAxisPermutations4D
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
open Aperanton.PlaneMaxwellRelationOfTheIntegratedSliceInClosedForm4D
open Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D
open Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D
open Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D

noncomputable section

/-! ## Section 0 (`HCW0`). The cosine link wave -/

/-- **`HCW0` (`abs_sum2_le`).** A double sum over the axes whose terms are at most `E` times a
    weight is at most `E` times the sum of the weights. -/
theorem abs_sum2_le {f w : Fin 4 → Fin 4 → ℝ} {E : ℝ} (h : ∀ i j, |f i j| ≤ E * w i j) :
    |∑ i : Fin 4, ∑ j : Fin 4, f i j| ≤ E * ∑ i : Fin 4, ∑ j : Fin 4, w i j := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h i j)

/-- **`HCW0` (`sum2_abs_weights`).** The double sum of the absolute amplitudes is the squared
    sum. -/
theorem sum2_abs_weights (a : Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, |a i| * |a j| = (∑ i : Fin 4, |a i|) ^ 2 := by
  simp only [Fin.sum_univ_four]
  ring

/-- **`HCW0` (`cosLinkWave`).** The link field of one cosine wave: the amplitude `α μ` times
    the cosine wave of the momentum `n` on the links of the direction `μ`. -/
def cosLinkWave {N : Fin 4 → ℕ} (n : Fin 4 → ℤ) (α : Fin 4 → ℝ) : Link4D N → ℝ :=
  waveLinkField (waveCos n) (waveSin n) α (fun _ ↦ 0)

/-- **`HCW0` (`linkForm_cosLinkWave`).** A FORM THAT IS INVARIANT UNDER THE TRANSLATIONS, ON A
    COSINE LINK WAVE: the squared norm of the wave times the cosine transforms of the sixteen
    cross kernels on the amplitudes. -/
theorem linkForm_cosLinkWave {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (n : Fin 4 → ℤ) (α : Fin 4 → ℝ) :
    ∑ e' : Link4D N, (∑ e : Link4D N, q e' e * cosLinkWave n α e) * cosLinkWave n α e' =
      (∑ x : Site4D N, waveCos n x ^ 2) *
        ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D N, crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) := by
  unfold cosLinkWave
  rw [linkForm_waveLinkField q hT (waveCos_add n) (waveSin_add n) (waveCos_neg n)
    (waveSin_neg n) α (fun _ ↦ 0)]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ' _ ↦ ?_
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [zero_mul, mul_zero, add_zero, sub_zero]
  ring

/-! ## Section 1 (`HCW1`). The cosine transform of one kernel -/

/-- **`HCW1` (`abs_cosSymbol_sub_le`).** THE COSINE TRANSFORM OF A KERNEL ON THE SITES IS ITS
    TOTAL PLUS ITS STIFFNESS TENSOR ON THE MOMENTUM, within `½ P⁴` times its fourth moment in
    the centred norm. -/
theorem abs_cosSymbol_sub_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (n : Fin 4 → ℤ) {P m4 : ℝ}
    (hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)| ≤ P)
    (hm4 : ∑ z : Site4D N, |k z| * centredNorm z ^ 4 ≤ m4) :
    |∑ z : Site4D N, k z * waveCos n z -
        (∑ z : Site4D N, k z + ∑ ν : Fin 4, ∑ ρ : Fin 4,
          (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
            stiffTensor k ν ρ)| ≤
      1 / 2 * P ^ 4 * m4 := by
  have h1 := abs_sum_mul_cos_sub_quadratic_le k (wavePhase n)
  have h2 := half_sum_mul_wavePhase_sq k n
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have hz : ∀ z ∈ (Finset.univ : Finset (Site4D N)),
      |k z| * wavePhase n z ^ 4 ≤ P ^ 4 * (|k z| * centredNorm z ^ 4) := fun z _ ↦ by
    have hw := abs_wavePhase_le n hP z
    have h4 : wavePhase n z ^ 4 = |wavePhase n z| ^ 4 := by
      rw [← abs_pow]
      exact (abs_of_nonneg (by positivity)).symm
    have h5 : |wavePhase n z| ^ 4 ≤ (P * centredNorm z) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) hw 4
    rw [h4]
    calc |k z| * |wavePhase n z| ^ 4 ≤ |k z| * (P * centredNorm z) ^ 4 :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg (k z))
      _ = P ^ 4 * (|k z| * centredNorm z ^ 4) := by ring
  have h3 : ∑ z : Site4D N, |k z| * wavePhase n z ^ 4 ≤ P ^ 4 * m4 :=
    calc ∑ z : Site4D N, |k z| * wavePhase n z ^ 4
        ≤ ∑ z : Site4D N, P ^ 4 * (|k z| * centredNorm z ^ 4) := Finset.sum_le_sum hz
      _ = P ^ 4 * ∑ z : Site4D N, |k z| * centredNorm z ^ 4 := by rw [Finset.mul_sum]
      _ ≤ P ^ 4 * m4 := mul_le_mul_of_nonneg_left hm4 (by positivity)
  have e : ∑ z : Site4D N, k z * waveCos n z -
        (∑ z : Site4D N, k z + ∑ ν : Fin 4, ∑ ρ : Fin 4,
          (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
            stiffTensor k ν ρ) =
      ∑ z : Site4D N, k z * Real.cos (wavePhase n z) -
        (∑ z : Site4D N, k z - 1 / 2 * ∑ z : Site4D N, k z * wavePhase n z ^ 2) := by
    rw [h2]
    unfold waveCos
    ring
  rw [e]
  linarith

/-! ## Section 2 (`HCW2`). The form on a cosine link wave, on a cubic torus -/

/-- **`HCW2` (`abs_linkForm_cosLinkWave_sub_twoInvariants_le`).** THE FORM OF A KERNEL WITH THE
    FIVE PROPERTIES ON A COSINE LINK WAVE IS TWO INVARIANTS AT THE SECOND ORDER: on a cubic
    torus of side `M ≥ 2`, with the momentum `k_ν = 2π n_ν / M` and the curvature form
    `F = k ∧ α`, it is the squared norm of the wave times `(κ/2 + 2r) maxwellForm F −
    2r anisoForm F`, up to the squared norm times `(Σ|α|)²` times the masses, the error of
    the symbol and the fourth moments. -/
theorem abs_linkForm_cosLinkWave_sub_twoInvariants_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) (n : Fin 4 → ℤ) (α : Fin 4 → ℝ) {P m4 : ℝ}
    (hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (M : ℝ)| ≤ P)
    (hm4 : ∀ μ' μ : Fin 4,
      ∑ z : Site4D (cube4 M), |crossKernel q μ' μ z| * centredNorm z ^ 4 ≤ m4) :
    |∑ e' : Link4D (cube4 M),
          (∑ e : Link4D (cube4 M), q e' e * cosLinkWave n α e) * cosLinkWave n α e' -
        (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
          ((refKappa q / 2 + 2 * refThird q) *
              maxwellForm (fun μ ν ↦ 2 * Real.pi * (n μ : ℝ) / (M : ℝ) * α ν -
                2 * Real.pi * (n ν : ℝ) / (M : ℝ) * α μ) -
            2 * refThird q *
              anisoForm (fun μ ν ↦ 2 * Real.pi * (n μ : ℝ) / (M : ℝ) * α ν -
                2 * Real.pi * (n ν : ℝ) / (M : ℝ) * α μ))| ≤
      (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
        ((∑ μ : Fin 4, |α μ|) ^ 2 *
          ((M : ℝ) * farTotal q +
            (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q *
              (∑ ρ : Fin 4, |2 * Real.pi * (n ρ : ℝ) / (M : ℝ)|) ^ 2 +
            1 / 2 * P ^ 4 * m4)) := by
  have hS0 : 0 ≤ ∑ x : Site4D (cube4 M), waveCos n x ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [linkForm_cosLinkWave q hq.translation n α, ← mul_sub, abs_mul, abs_of_nonneg hS0]
  refine mul_le_mul_of_nonneg_left ?_ hS0
  -- the three parts of the cosine transforms
  have hrem : ∀ μ' μ : Fin 4,
      |∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z -
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z + ∑ ν : Fin 4, ∑ ρ : Fin 4,
            2 * Real.pi * (n ν : ℝ) / (M : ℝ) * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ)) *
              stiffTensor (crossKernel q μ' μ) ν ρ)| ≤ 1 / 2 * P ^ 4 * m4 :=
    fun μ' μ ↦ abs_cosSymbol_sub_le (crossKernel q μ' μ) n hP (hm4 μ' μ)
  have hsplit : ∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) =
      ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z -
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z + ∑ ν : Fin 4, ∑ ρ : Fin 4,
              2 * Real.pi * (n ν : ℝ) / (M : ℝ) * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ)) *
                stiffTensor (crossKernel q μ' μ) ν ρ)) * (α μ' * α μ) +
        ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z) * (α μ' * α μ) +
        ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ ν : Fin 4, ∑ ρ : Fin 4,
            2 * Real.pi * (n ν : ℝ) / (M : ℝ) * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ)) *
              stiffTensor (crossKernel q μ' μ) ν ρ) * (α μ' * α μ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  have hQ : ∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ ν : Fin 4, ∑ ρ : Fin 4,
          2 * Real.pi * (n ν : ℝ) / (M : ℝ) * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ)) *
            stiffTensor (crossKernel q μ' μ) ν ρ) * (α μ' * α μ) =
      ∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        stiffTensor (crossKernel q μ' μ) ρ σ *
          (α μ' * α μ * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ) *
            (2 * Real.pi * (n σ : ℝ) / (M : ℝ)))) := by
    refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have hD1 : |∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z -
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z + ∑ ν : Fin 4, ∑ ρ : Fin 4,
            2 * Real.pi * (n ν : ℝ) / (M : ℝ) * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ)) *
              stiffTensor (crossKernel q μ' μ) ν ρ)) * (α μ' * α μ)| ≤
      1 / 2 * P ^ 4 * m4 * (∑ μ : Fin 4, |α μ|) ^ 2 := by
    rw [← sum2_abs_weights α]
    refine abs_sum2_le (w := fun μ' μ ↦ |α μ'| * |α μ|) fun μ' μ ↦ ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hrem μ' μ) (by positivity)
  have hD2 : |∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z) * (α μ' * α μ)| ≤
      (M : ℝ) * farTotal q * (∑ μ : Fin 4, |α μ|) ^ 2 := by
    rw [← sum2_abs_weights α]
    refine abs_sum2_le (w := fun μ' μ ↦ |α μ'| * |α μ|) fun μ' μ ↦ ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_mass_le_far hq μ' μ) (by positivity)
  have hD3 := abs_secondOrderSymbol_sub_twoInvariants_le hq hM α
    (fun ν ↦ 2 * Real.pi * (n ν : ℝ) / (M : ℝ))
  rw [hsplit, hQ]
  have t1 := abs_add_le
    (∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z -
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z + ∑ ν : Fin 4, ∑ ρ : Fin 4,
            2 * Real.pi * (n ν : ℝ) / (M : ℝ) * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ)) *
              stiffTensor (crossKernel q μ' μ) ν ρ)) * (α μ' * α μ) +
      ∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z) * (α μ' * α μ))
    (∑ μ' : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        stiffTensor (crossKernel q μ' μ) ρ σ *
          (α μ' * α μ * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ) *
            (2 * Real.pi * (n σ : ℝ) / (M : ℝ)))) -
      ((refKappa q / 2 + 2 * refThird q) *
          maxwellForm (fun μ ν ↦ 2 * Real.pi * (n μ : ℝ) / (M : ℝ) * α ν -
            2 * Real.pi * (n ν : ℝ) / (M : ℝ) * α μ) -
        2 * refThird q *
          anisoForm (fun μ ν ↦ 2 * Real.pi * (n μ : ℝ) / (M : ℝ) * α ν -
            2 * Real.pi * (n ν : ℝ) / (M : ℝ) * α μ)))
  have t2 := abs_add_le
    (∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z -
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z + ∑ ν : Fin 4, ∑ ρ : Fin 4,
            2 * Real.pi * (n ν : ℝ) / (M : ℝ) * (2 * Real.pi * (n ρ : ℝ) / (M : ℝ)) *
              stiffTensor (crossKernel q μ' μ) ν ρ)) * (α μ' * α μ))
    (∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z) * (α μ' * α μ))
  rw [add_sub_assoc]
  linarith

/-! ## Section 3 (`HCW3`). The first rung in closed form -/

/-- **`HCW3` (`farTotal_le_of_far_bound`).** FROM a bound `b` of the entries of the cross
    kernels at the links whose two ends lie farther than `r` from the origin, on a torus
    whose sides are at least `2 (r + 3)`: the total far sum is at most 64 times the number of
    sites times `b`. -/
theorem farTotal_le_of_far_bound {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) {r : ℕ} {b : ℝ} (hb0 : 0 ≤ b)
    (hside : ∀ μ : Fin 4, 2 * (r + 3) ≤ N μ)
    (hfar : ∀ (μ' ν : Fin 4) (z : Site4D N), r < siteInfDist (0 : Site4D N) z →
      r < siteInfDist (0 : Site4D N) (shiftSite4D z ν) → |crossKernel q μ' ν z| ≤ b) :
    farTotal q ≤ 64 * ((Fintype.card (Site4D N) : ℝ) * b) := by
  have hterm : ∀ μ' ν δ : Fin 4,
      farAbs (crossKernel q μ' ν) δ ≤ (Fintype.card (Site4D N) : ℝ) * b := by
    intro μ' ν δ
    refine farAbs_le_of_bound _ δ hb0 fun z hz ↦ ?_
    exact hfar μ' ν z (lt_trans (Nat.lt_succ_self _) (far_layer_dist δ (hside δ) z hz))
      (far_layer_shift_dist δ (hside δ) z hz ν)
  unfold farTotal
  calc ∑ μ' : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, farAbs (crossKernel q μ' ν) δ
      ≤ ∑ _μ' : Fin 4, ∑ _ν : Fin 4, ∑ _δ : Fin 4, (Fintype.card (Site4D N) : ℝ) * b :=
        Finset.sum_le_sum fun μ' _ ↦ Finset.sum_le_sum fun ν _ ↦
          Finset.sum_le_sum fun δ _ ↦ hterm μ' ν δ
    _ = 64 * ((Fintype.card (Site4D N) : ℝ) * b) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring

/-- **`HCW3` (`hessKernel_crossMoment_le_of_ball`).** THE MOMENTS OF EVERY CROSS KERNEL OF THE
    HESSIAN KERNEL AT THE FIRST RUNG, FROM the bound of the kernel at every distance beyond
    one ball with the constants `D_sh`, `c_sw`, `C_sh`, `θ_sh`: the `p`-th moment in the
    centred norm of the cross kernel of every row and every direction is at most
    `hessMomentBound`. -/
theorem hessKernel_crossMoment_le_of_ball
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {a_ker : ℝ} {D_sh : ℕ} {c_sw C_sh θ_sh : ℝ}
    (hc : 0 < c_sw) (hC : 0 < C_sh) (hθ0 : 0 < θ_sh) (hθ1 : θ_sh < 1)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {β : ℝ} (hβ0 : 0 < β)
    (hβc : 1 ≤ c_sw * β) (X : rangeTangent L)
    (hball : ∀ (μ' : Fin 4) {ρ : ℕ}, 1 ≤ ρ → (ρ : ℝ) ≤ c_sw * β → ∀ e' : Link4D Nc,
      ρ + D_sh < siteInfDist (0 : Site4D Nc) e'.1 →
      ρ + D_sh < siteInfDist (0 : Site4D Nc) (shiftSite4D e'.1 e'.2) →
      |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
          ((0 : Site4D Nc), μ') e'| ≤
        (a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
          (C_sh * θ_sh ^ ρ))
    (μ' ν : Fin 4) (p : ℕ) (hp : 1 ≤ p) :
    ∑ z : Site4D Nc, |crossKernel
        (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
        μ' ν z| * centredNorm z ^ p ≤
      hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
        (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ p
        (∑ z : Site4D Nc, centredNorm z ^ p) := by
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hE2_nn : 0 ≤ entrySum (X.1 * (X.1 * 1)) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * (X.1 * 1)) 1)
  have hA : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) * C_sh :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn))) hC.le
  have hK₀ : 0 ≤ 2 * (|a_ker * β| * entrySum (X.1 * 1)) ^ 2 +
      |a_ker * β| * entrySum (X.1 * (X.1 * 1)) :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (abs_nonneg _) hE2_nn)
  have hR : 1 ≤ ⌊c_sw * β⌋₊ := Nat.le_floor (by exact_mod_cast hβc)
  have hprior : ∀ z : Site4D Nc,
      |crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ' ν z| ≤
        2 * (|a_ker * β| * entrySum (X.1 * 1)) ^ 2 +
          |a_ker * β| * entrySum (X.1 * (X.1 * 1)) := fun z ↦
    abs_hessKernel_le (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) β
      (simpleGroupOneParamRegular L X) (fun g ↦ abs_trPair_le L (X.1 * 1) g)
      (fun g ↦ abs_trPair_le L (X.1 * (X.1 * 1)) g) _ _
  have hdecay : ∀ (z : Site4D Nc) (ρ : ℕ), 1 ≤ ρ → ρ ≤ ⌊c_sw * β⌋₊ →
      ρ + (D_sh + 1) < siteInfDist (0 : Site4D Nc) z →
      |crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ' ν z| ≤
        (a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) * C_sh *
          θ_sh ^ ρ := by
    intro z ρ hρ1 hρR hfar
    have hρ_sw : (ρ : ℝ) ≤ c_sw * β :=
      (Nat.cast_le.mpr hρR).trans (Nat.floor_le (mul_nonneg hc.le hβ0.le))
    have hfar₁ : ρ + D_sh < siteInfDist (0 : Site4D Nc) z := by omega
    have hfar₂ : ρ + D_sh < siteInfDist (0 : Site4D Nc) (shiftSite4D z ν) := by
      have h1 := siteInfDist_triangle (0 : Site4D Nc) (shiftSite4D z ν) z
      have h2 : siteInfDist (shiftSite4D z ν) z ≤ 1 := by
        rw [siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one z ν
      omega
    have h := hball μ' hρ1 hρ_sw ((z, ν) : Link4D Nc) hfar₁ hfar₂
    calc |crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
            (simpleGroupOneParamRegular L X)) μ' ν z|
        ≤ (a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
            (C_sh * θ_sh ^ ρ) := h
      _ = (a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) * C_sh *
            θ_sh ^ ρ := by ring
  exact sum_abs_mul_centredNorm_pow_le _ hK₀ hA hθ0 hθ1 (D_sh + 1) ⌊c_sw * β⌋₊ hR hprior
    hdecay p hp

/-- **`HCW3` (`abs_hessForm_cosLinkWave_sub_twoInvariants_le_closedForm`).** THE QUADRATIC
    CLAUSE AT THE UNIT COARSE FIELD OF THE FIRST RUNG, ON COSINE LINK WAVES, IN CLOSED FORM:
    for every compact connected simple Lie group, on the cubic doubled torus of side
    `M ≥ 2 (ρ + D_sh + 3)`, the Hessian form of the integrated slice on the cosine link wave
    of the momentum `n` and the amplitudes `α` is the squared norm of the wave times
    `(κ/2 + 2r) maxwellForm F − 2r anisoForm F`, `F = k ∧ α`, `k_ν = 2π n_ν / M`, up to the
    squared norm times `(Σ|α|)² (M B + M (M + 1)² B (Σ|k|)² + ½ P⁴ m₄)` with
    `B = 64 V (a_ker β)² E (F + E) C_sh θ_sh^ρ` and `m₄` the bound `hessMomentBound` of the
    fourth moments. -/
theorem abs_hessForm_cosLinkWave_sub_twoInvariants_le_closedForm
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
        (_hM : 2 * (ρ + D_sh + 3) ≤ M) (n : Fin 4 → ℤ) (α : Fin 4 → ℝ) {P : ℝ}
        (_hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (M : ℝ)| ≤ P),
        |hessForm (carrierRange L) (a_ker * β) β (cube4 M') (simpleGroupOneParamRegular L X)
              (cosLinkWave (N := cube4 M) n α) (cosLinkWave (N := cube4 M) n α) -
            (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
              ((refKappa (M := M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
                      (simpleGroupOneParamRegular L X)) / 2 +
                    2 * refThird (M := M) (hessKernel (carrierRange L) (a_ker * β) β
                      (cube4 M') (simpleGroupOneParamRegular L X))) *
                  maxwellForm (fun μ ν ↦ 2 * Real.pi * (n μ : ℝ) / (M : ℝ) * α ν -
                    2 * Real.pi * (n ν : ℝ) / (M : ℝ) * α μ) -
                2 * refThird (M := M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
                    (simpleGroupOneParamRegular L X)) *
                  anisoForm (fun μ ν ↦ 2 * Real.pi * (n μ : ℝ) / (M : ℝ) * α ν -
                    2 * Real.pi * (n ν : ℝ) / (M : ℝ) * α μ))| ≤
          (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
            ((∑ μ : Fin 4, |α μ|) ^ 2 *
              ((M : ℝ) * (64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
                  ((a_ker * β) ^ 2 *
                    (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                    (C_sh * θ_sh ^ ρ)))) +
                (M : ℝ) * ((M : ℝ) + 1) ^ 2 *
                    (64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
                      ((a_ker * β) ^ 2 *
                        (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                        (C_sh * θ_sh ^ ρ)))) *
                  (∑ τ : Fin 4, |2 * Real.pi * (n τ : ℝ) / (M : ℝ)|) ^ 2 +
                1 / 2 * P ^ 4 *
                  hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
                    (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
                    (∑ z : Site4D (cube4 M), centredNorm z ^ 4))) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hball⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro M M' _ _ hM' ρ hρ β hβ hρ_sw X hM n α P hP
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one (hβ1.trans hβ)
  have hβc : 1 ≤ c_sw * β := le_trans (by exact_mod_cast hρ) hρ_sw
  have hM2 : 2 ≤ M := by omega
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hb0 : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
      (C_sh * θ_sh ^ ρ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn)))
      (mul_nonneg hC.le (pow_nonneg hθ0.le ρ))
  have hq := cubicGaugeNullKernel_hessKernel (M := M) (carrierRange L) hM'
    (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u)
    (fun u ↦ charPlaq_inv (carrierRange L) (carrierRangeRep L) u) (a_ker * β) β
    (simpleGroupOneParamRegular L X)
  have hF : farTotal (N := cube4 M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
        (simpleGroupOneParamRegular L X)) ≤
      64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
        ((a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
          (C_sh * θ_sh ^ ρ))) :=
    farTotal_le_of_far_bound _ (r := ρ + D_sh) hb0 (fun _ ↦ hM) fun μ' ν z h1 h2 ↦
      hball (Nc := cube4 M) (Nf := cube4 M') (fun _ ↦ hM') (0 : Site4D (cube4 M)) μ' hρ hβ
        hρ_sw X ((z, ν) : Link4D (cube4 M)) h1 h2
  have hm4 : ∀ μ' μ : Fin 4,
      ∑ z : Site4D (cube4 M), |crossKernel (hessKernel (carrierRange L) (a_ker * β) β
          (cube4 M') (simpleGroupOneParamRegular L X)) μ' μ z| * centredNorm z ^ 4 ≤
        hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
          (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
          (∑ z : Site4D (cube4 M), centredNorm z ^ 4) := fun μ' μ ↦
    hessKernel_crossMoment_le_of_ball L hc hC hθ0 hθ1 hβ0 hβc X
      (fun μ'' _ hρ1 hρs e' h1 h2 ↦
        hball (Nc := cube4 M) (Nf := cube4 M') (fun _ ↦ hM') (0 : Site4D (cube4 M)) μ'' hρ1
          hβ hρs X e' h1 h2) μ' μ 4 (by norm_num)
  rw [hessForm_eq_sum_hessKernel (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) β
    (simpleGroupOneParamRegular L X)]
  refine (abs_linkForm_cosLinkWave_sub_twoInvariants_le hq hM2 n α hP hm4).trans ?_
  gcongr

end

end Aperanton.HessianFormOnCosineLinkWavesIsTwoInvariantsAtTheSecondOrder4D
