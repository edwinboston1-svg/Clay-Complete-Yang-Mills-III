/-
  Aperanton.HessianFormOnPlaneWaveLinkFieldsAndItsSineBlockOfTheThirdOrder4D
  The Hessian form of the integrated slice on a plane-wave link field with cosine and sine
  amplitudes in all four directions: on a cubic torus the two blocks of the cosine
  transforms are the two invariant forms of the curvature, and the block of the sine
  transforms is of the third order in the momentum, bounded by the first moments (the layers
  at half the side) and the third moments of the cross kernels.
-/
import Aperanton.HessianFormOnCosineLinkWavesIsTwoInvariantsAtTheSecondOrder4D

set_option linter.style.header false

/-!
# The Hessian form on plane-wave link fields, and its sine block of the third order

## What it binds
The form of a kernel on the links of a torus on the plane-wave link field `waveLinkField`
with cosine amplitudes `α` and sine amplitudes `β`, the cosine and the sine transforms of the
sixteen cross kernels, their first moments and their moments in the centred norm, the two
invariant forms with the two numbers of the stiffness symbol, and the Hessian form of the
integrated slice at the unit coarse field of the first rung.

## What it proves
* `HPW0` (`abs_sin_sub_self_le`, `sum_mul_wavePhase_eq`, `abs_sinTransform_le`). THE SINE
  TRANSFORM OF A KERNEL ON THE SITES is its first moments on the momentum up to twice `P³`
  times its third moment in the centred norm: `|sin t − t| ≤ 2 |t|³` at every real `t`.
* `HPW1` (`abs_firstMoment_le_far`). ON A CUBIC TORUS EVERY FIRST MOMENT OF EVERY CROSS
  KERNEL of a kernel with the five properties is at most `(M + M²/2)` times the total far
  sum: along the direction's own coordinate by the equal layer sums, for a kernel of one
  direction by its evenness, along the row's coordinate by the transposition, along a third
  coordinate by the transposition against the axis permutation.
* `HPW2` (`cubeMomentum`, `twoInv`, `cosErr`, `sinErr`, `sum_waveCos_sq_pos`,
  `abs_cosBlock_sub_twoInv_le`, `abs_sinBlock_le`). The cosine block on amplitudes `a` is
  `twoInv q k a = (κ/2 + 2r) maxwellForm (k ∧ a) − 2r anisoForm (k ∧ a)` within
  `(Σ|a|)² cosErr`; every sine transform is at most `sinErr = (Σ|k|)(M + M²/2) farTotal +
  2 P³ m₃`.
* `HPW3` (`abs_linkForm_waveLinkField_sub_twoInv_le`). THE FORM ON A PLANE-WAVE LINK FIELD:
  `|form − ((Σcos²) twoInv q k α + (Σsin²) twoInv q k β)| ≤ (Σcos²)(Σ|α|)² cosErr +
  (Σsin²)(Σ|β|)² cosErr + (Σcos² + Σsin²)(Σ|α|)(Σ|β|) sinErr`.
* `HPW4` (`abs_hessForm_waveLinkField_sub_twoInv_le_closedForm`). AT THE FIRST RUNG IN CLOSED
  FORM, for every compact connected simple Lie group, at the unit coarse field, on the cubic
  doubled torus of side `M ≥ 2 (ρ + D_sh + 3)`: the same for the Hessian form, with
  `64 V (a_ker β)² E (F + E) C_sh θ_sh^ρ` for `farTotal` and `hessMomentBound` at `p = 3`
  and `p = 4` for the moments.

## How it meets the other roots
On a cosine link wave the form is the two invariants within a fourth-order remainder. A
plane-wave link field with both amplitudes has a third block, on `α_μ' β_μ`, which reads the
sine transforms of the cross kernels. Their first moments vanish up to the far layers, so
the block is of the third order in the momentum, with the third moments of the kernel as its
constant. The link of the direction `μ` of the coarse field is read from fine links that lie
forward of the block corner in the transverse directions; a displacement of the links
changes the symbol at the third order, and the bound here is of that order.

## Its strength
No named hypothesis. The third-order block is bounded, not evaluated. The far sums and the
moments are bounded at the first rung only. The values of `κ` and `r` and their laws along
the rungs are not treated. The count read from the finish line of the named statements
stays seven.

## The domain of the theorems
`HPW0`: every torus. `HPW1` to `HPW3`: every kernel on a cubic torus of side at least 2 with
the five properties. `HPW4`: every compact connected simple Lie group, every cubic doubled
torus of side at least `2 (ρ + D_sh + 3)`, every radius `1 ≤ ρ ≤ c_sw β`, every `β ≥ β_sh`.
-/

set_option autoImplicit false

namespace Aperanton.HessianFormOnPlaneWaveLinkFieldsAndItsSineBlockOfTheThirdOrder4D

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
open Aperanton.HessianFormOnCosineLinkWavesIsTwoInvariantsAtTheSecondOrder4D

noncomputable section

/-! ## Section 0 (`HPW0`). The sine transform of a kernel on the sites -/

/-- **`HPW0` (`abs_sin_sub_self_le`).** At every real `t`: `|sin t − t| ≤ 2 |t|³`. -/
theorem abs_sin_sub_self_le (t : ℝ) : |Real.sin t - t| ≤ 2 * |t| ^ 3 := by
  have h0 : 0 ≤ |t| := abs_nonneg t
  by_cases ht : |t| ≤ 1
  · have h := Real.sin_bound ht
    have h3 : |t ^ 3 / 6| = |t| ^ 3 / 6 := by
      rw [abs_div, abs_pow]
      norm_num
    have e : Real.sin t - t = (Real.sin t - (t - t ^ 3 / 6)) - t ^ 3 / 6 := by ring
    have h4 := abs_sub (Real.sin t - (t - t ^ 3 / 6)) (t ^ 3 / 6)
    have h6 : 0 ≤ |t| ^ 3 := pow_nonneg h0 3
    have h5 : |t| ^ 4 ≤ |t| ^ 3 := by
      have e4 : |t| ^ 4 = |t| ^ 3 * |t| := by ring
      rw [e4]
      exact mul_le_of_le_one_right h6 ht
    have hsq : |t| ^ 2 ≤ 1 := by nlinarith
    have h7 : |t| ^ 5 ≤ |t| ^ 3 := by
      have e5 : |t| ^ 5 = |t| ^ 3 * |t| ^ 2 := by ring
      rw [e5]
      exact mul_le_of_le_one_right h6 hsq
    rw [e]
    linarith
  · have ht1 : 1 < |t| := not_le.mp ht
    have h1 := abs_sub (Real.sin t) t
    have h2 := Real.abs_sin_le_one t
    have h3 : |t| ≤ |t| ^ 3 := by
      have e3 : |t| ^ 3 = |t| * |t| ^ 2 := by ring
      rw [e3]
      exact le_mul_of_one_le_right h0 (by nlinarith)
    linarith

/-- **`HPW0` (`sum_mul_wavePhase_eq`).** A kernel against the phase of a wave is its first
    moments on the momentum. -/
theorem sum_mul_wavePhase_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (n : Fin 4 → ℤ) :
    ∑ z : Site4D N, k z * wavePhase n z =
      ∑ ν : Fin 4, (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) *
        ∑ z : Site4D N, k z * centredCoord (z ν) := by
  unfold wavePhase
  calc ∑ z : Site4D N, k z *
          ∑ ν : Fin 4, 2 * Real.pi * (n ν : ℝ) * centredCoord (z ν) / (N ν : ℝ)
      = ∑ z : Site4D N, ∑ ν : Fin 4,
          (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (k z * centredCoord (z ν)) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring
    _ = ∑ ν : Fin 4, ∑ z : Site4D N,
          (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (k z * centredCoord (z ν)) :=
        Finset.sum_comm
    _ = ∑ ν : Fin 4, (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) *
          ∑ z : Site4D N, k z * centredCoord (z ν) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.mul_sum]

/-- **`HPW0` (`abs_sinTransform_le`).** THE SINE TRANSFORM OF A KERNEL ON THE SITES is at most
    the absolute momentum times a bound of its first moments, plus twice `P³` times its third
    moment in the centred norm. -/
theorem abs_sinTransform_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (n : Fin 4 → ℤ) {P f1 m3 : ℝ}
    (hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)| ≤ P)
    (hf1 : ∀ ν : Fin 4, |∑ z : Site4D N, k z * centredCoord (z ν)| ≤ f1)
    (hm3 : ∑ z : Site4D N, |k z| * centredNorm z ^ 3 ≤ m3) :
    |∑ z : Site4D N, k z * waveSin n z| ≤
      (∑ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)|) * f1 + 2 * P ^ 3 * m3 := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have hlin : |∑ z : Site4D N, k z * wavePhase n z| ≤
      (∑ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)|) * f1 := by
    rw [sum_mul_wavePhase_eq k n, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf1 ν) (abs_nonneg _)
  have hz : ∀ z ∈ (Finset.univ : Finset (Site4D N)),
      |k z * (Real.sin (wavePhase n z) - wavePhase n z)| ≤
        2 * P ^ 3 * (|k z| * centredNorm z ^ 3) := fun z _ ↦ by
    have hw := abs_wavePhase_le n hP z
    have h5 : |wavePhase n z| ^ 3 ≤ (P * centredNorm z) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hw 3
    have h6 := abs_sin_sub_self_le (wavePhase n z)
    rw [abs_mul]
    calc |k z| * |Real.sin (wavePhase n z) - wavePhase n z|
        ≤ |k z| * (2 * (P * centredNorm z) ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg (k z))
      _ = 2 * P ^ 3 * (|k z| * centredNorm z ^ 3) := by ring
  have hrem : |∑ z : Site4D N, k z * (Real.sin (wavePhase n z) - wavePhase n z)| ≤
      2 * P ^ 3 * m3 :=
    calc |∑ z : Site4D N, k z * (Real.sin (wavePhase n z) - wavePhase n z)|
        ≤ ∑ z : Site4D N, |k z * (Real.sin (wavePhase n z) - wavePhase n z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : Site4D N, 2 * P ^ 3 * (|k z| * centredNorm z ^ 3) := Finset.sum_le_sum hz
      _ = 2 * P ^ 3 * ∑ z : Site4D N, |k z| * centredNorm z ^ 3 := by rw [Finset.mul_sum]
      _ ≤ 2 * P ^ 3 * m3 := mul_le_mul_of_nonneg_left hm3 (by positivity)
  have e : ∑ z : Site4D N, k z * waveSin n z =
      ∑ z : Site4D N, k z * (Real.sin (wavePhase n z) - wavePhase n z) +
        ∑ z : Site4D N, k z * wavePhase n z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    unfold waveSin
    ring
  rw [e]
  have t := abs_add_le
    (∑ z : Site4D N, k z * (Real.sin (wavePhase n z) - wavePhase n z))
    (∑ z : Site4D N, k z * wavePhase n z)
  linarith

/-! ## Section 1 (`HPW1`). Every first moment on a cubic torus -/

/-- **`HPW1` (`abs_firstMoment_le_far`).** ON A CUBIC TORUS EVERY FIRST MOMENT OF EVERY CROSS
    KERNEL of a kernel with the five properties is at most `(M + M²/2)` times the total far
    sum. -/
theorem abs_firstMoment_le_far {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (μ' μ σ : Fin 4) :
    |∑ z : Site4D (cube4 M), crossKernel q μ' μ z * centredCoord (z σ)| ≤
      ((M : ℝ) + (M : ℝ) ^ 2 / 2) * farTotal q := by
  have hF0 := farTotal_nonneg q
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have g1 := mul_nonneg hM0 hF0
  have g2 := mul_nonneg (pow_nonneg hM0 2) hF0
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have hanti : ∀ a b : Fin 4,
      |∑ z : Site4D (cube4 M), crossKernel q a b z * antiDef (z σ)| ≤
        (M : ℝ) * farTotal q := fun a b ↦ by
    have h : |∑ z : Site4D (cube4 M), crossKernel q a b z * antiDef (z σ)| ≤
        (M : ℝ) * farAbs (crossKernel q a b) σ :=
      abs_sum_mul_farWeight_le (crossKernel q a b) σ (fun z ↦ antiDef (z σ))
        (fun z ↦ abs_antiDef_le (z σ)) (fun z hz ↦ antiDef_eq_zero_of_not_far (z σ) hz)
    exact h.trans (mul_le_mul_of_nonneg_left (farAbs_le_farTotal q a b σ) hM0)
  have t := firstMoment_transpose_eq q hq.symm hq.translation μ' μ σ
  by_cases hσμ : σ = μ
  · rw [hσμ]
    have h := abs_ownFirstMoment_le_far hq μ' μ
    linarith
  · by_cases hσμ' : σ = μ'
    · have h2 : |∑ z : Site4D (cube4 M), crossKernel q μ μ' z * centredCoord (z σ)| ≤
          (M : ℝ) ^ 2 / 2 * farTotal q := by
        rw [hσμ']
        exact abs_ownFirstMoment_le_far hq μ μ'
      rw [t]
      have s := abs_sub (∑ z : Site4D (cube4 M), crossKernel q μ μ' z * antiDef (z σ))
        (∑ z : Site4D (cube4 M), crossKernel q μ μ' z * centredCoord (z σ))
      have ha := hanti μ μ'
      linarith
    · by_cases hμ : μ' = μ
      · rw [hμ] at t ⊢
        have ha := hanti μ μ
        have e : ∑ z : Site4D (cube4 M), crossKernel q μ μ z * centredCoord (z σ) =
            1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ μ z * antiDef (z σ) := by
          linarith
        rw [e, abs_mul, h12]
        linarith
      · have p := hq.perm1 (Equiv.swap μ' μ) μ' μ σ
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hσμ' hσμ] at p
        have ha := hanti μ μ'
        have e : ∑ z : Site4D (cube4 M), crossKernel q μ' μ z * centredCoord (z σ) =
            1 / 2 * ∑ z : Site4D (cube4 M), crossKernel q μ μ' z * antiDef (z σ) := by
          linarith
        rw [e, abs_mul, h12]
        linarith

/-! ## Section 2 (`HPW2`). The cosine blocks and the sine transforms -/

/-- **`HPW2` (`cubeMomentum`).** The momentum of the integer wave vector `n` on the cubic torus
    of side `M`. -/
def cubeMomentum (M : ℕ) (n : Fin 4 → ℤ) (ν : Fin 4) : ℝ :=
  2 * Real.pi * (n ν : ℝ) / (M : ℝ)

/-- **`HPW2` (`twoInv`).** The two invariant forms with the two numbers of a kernel, on a
    momentum `k` and amplitudes `a`: `(κ/2 + 2r) maxwellForm (k ∧ a) − 2r anisoForm (k ∧ a)`. -/
def twoInv {M : ℕ} [NeZero M] (q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ)
    (k a : Fin 4 → ℝ) : ℝ :=
  (refKappa q / 2 + 2 * refThird q) * maxwellForm (fun μ ν ↦ k μ * a ν - k ν * a μ) -
    2 * refThird q * anisoForm (fun μ ν ↦ k μ * a ν - k ν * a μ)

/-- **`HPW2` (`cosErr`).** The error of a cosine block: the masses, the error of the symbol and
    the fourth moments. -/
def cosErr {M : ℕ} [NeZero M] (q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ)
    (n : Fin 4 → ℤ) (P m4 : ℝ) : ℝ :=
  (M : ℝ) * farTotal q +
    (M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q * (∑ ρ : Fin 4, |cubeMomentum M n ρ|) ^ 2 +
    1 / 2 * P ^ 4 * m4

/-- **`HPW2` (`sinErr`).** The bound of a sine transform: the first moments on the momentum
    and the third moments. -/
def sinErr {M : ℕ} [NeZero M] (q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ)
    (n : Fin 4 → ℤ) (P m3 : ℝ) : ℝ :=
  (∑ ν : Fin 4, |cubeMomentum M n ν|) * (((M : ℝ) + (M : ℝ) ^ 2 / 2) * farTotal q) +
    2 * P ^ 3 * m3

/-- **`HPW2` (`sum_waveCos_sq_pos`).** The squared norm of a cosine wave is positive. -/
theorem sum_waveCos_sq_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℤ) :
    0 < ∑ x : Site4D N, waveCos n x ^ 2 := by
  have h0 : waveCos n (0 : Site4D N) = 1 := by
    unfold waveCos wavePhase centredCoord
    simp
  have h1 : waveCos n (0 : Site4D N) ^ 2 ≤ ∑ x : Site4D N, waveCos n x ^ 2 :=
    Finset.single_le_sum (f := fun x : Site4D N ↦ waveCos n x ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  rw [h0] at h1
  linarith

/-- **`HPW2` (`abs_cosBlock_sub_twoInv_le`).** THE COSINE BLOCK ON ANY AMPLITUDES: the cosine
    transforms of the sixteen cross kernels on `a_μ' a_μ` are the two invariants within
    `(Σ|a|)²` times `cosErr`. -/
theorem abs_cosBlock_sub_twoInv_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) (n : Fin 4 → ℤ) (a : Fin 4 → ℝ) {P m4 : ℝ}
    (hP : ∀ ν : Fin 4, |cubeMomentum M n ν| ≤ P)
    (hm4 : ∀ μ' μ : Fin 4,
      ∑ z : Site4D (cube4 M), |crossKernel q μ' μ z| * centredNorm z ^ 4 ≤ m4) :
    |∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (a μ' * a μ) -
        twoInv q (cubeMomentum M n) a| ≤
      (∑ μ : Fin 4, |a μ|) ^ 2 * cosErr q n P m4 := by
  have hS := sum_waveCos_sq_pos (N := cube4 M) n
  have h := abs_linkForm_cosLinkWave_sub_twoInvariants_le hq hM n a hP hm4
  rw [linkForm_cosLinkWave q hq.translation n a, ← mul_sub, abs_mul, abs_of_pos hS] at h
  exact le_of_mul_le_mul_left h hS

/-- **`HPW2` (`abs_sinBlock_le`).** EVERY SINE TRANSFORM OF A CROSS KERNEL on a cubic torus is
    at most `sinErr`. -/
theorem abs_sinBlock_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (n : Fin 4 → ℤ) {P m3 : ℝ} (hP : ∀ ν : Fin 4, |cubeMomentum M n ν| ≤ P)
    (hm3 : ∀ μ' μ : Fin 4,
      ∑ z : Site4D (cube4 M), |crossKernel q μ' μ z| * centredNorm z ^ 3 ≤ m3)
    (μ' μ : Fin 4) :
    |∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveSin n z| ≤ sinErr q n P m3 :=
  abs_sinTransform_le (crossKernel q μ' μ) n hP
    (fun ν ↦ abs_firstMoment_le_far hq μ' μ ν) (hm3 μ' μ)

/-! ## Section 3 (`HPW3`). The form on a plane-wave link field -/

/-- **`HPW3` (`abs_linkForm_waveLinkField_sub_twoInv_le`).** THE FORM OF A KERNEL WITH THE FIVE
    PROPERTIES ON A PLANE-WAVE LINK FIELD: on a cubic torus of side `M ≥ 2`, with cosine
    amplitudes `α` and sine amplitudes `β`, it is the squared norm of the cosine wave times
    the two invariants on `α` plus the squared norm of the sine wave times the two invariants
    on `β`, up to the two cosine errors and the sine block, which is at most
    `(Σcos² + Σsin²)(Σ|α|)(Σ|β|) sinErr`. -/
theorem abs_linkForm_waveLinkField_sub_twoInv_le {M : ℕ} [NeZero M]
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M) (n : Fin 4 → ℤ) (α β : Fin 4 → ℝ) {P m3 m4 : ℝ}
    (hP : ∀ ν : Fin 4, |cubeMomentum M n ν| ≤ P)
    (hm3 : ∀ μ' μ : Fin 4,
      ∑ z : Site4D (cube4 M), |crossKernel q μ' μ z| * centredNorm z ^ 3 ≤ m3)
    (hm4 : ∀ μ' μ : Fin 4,
      ∑ z : Site4D (cube4 M), |crossKernel q μ' μ z| * centredNorm z ^ 4 ≤ m4) :
    |∑ e' : Link4D (cube4 M),
          (∑ e : Link4D (cube4 M), q e' e * waveLinkField (waveCos n) (waveSin n) α β e) *
            waveLinkField (waveCos n) (waveSin n) α β e' -
        ((∑ x : Site4D (cube4 M), waveCos n x ^ 2) * twoInv q (cubeMomentum M n) α +
          (∑ x : Site4D (cube4 M), waveSin n x ^ 2) * twoInv q (cubeMomentum M n) β)| ≤
      (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
          ((∑ μ : Fin 4, |α μ|) ^ 2 * cosErr q n P m4) +
        (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
          ((∑ μ : Fin 4, |β μ|) ^ 2 * cosErr q n P m4) +
        (∑ x : Site4D (cube4 M), waveCos n x ^ 2 + ∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
          ((∑ μ : Fin 4, |α μ|) * (∑ μ : Fin 4, |β μ|) * sinErr q n P m3) := by
  have hSc : 0 ≤ ∑ x : Site4D (cube4 M), waveCos n x ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSs : 0 ≤ ∑ x : Site4D (cube4 M), waveSin n x ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcα := abs_cosBlock_sub_twoInv_le hq hM n α hP hm4
  have hcβ := abs_cosBlock_sub_twoInv_le hq hM n β hP hm4
  have hsin := abs_sinBlock_le hq n hP hm3
  have hE0 : 0 ≤ sinErr q n P m3 := (abs_nonneg _).trans (hsin 0 0)
  -- the three blocks
  have hform := linkForm_waveLinkField q hq.translation (waveCos_add n) (waveSin_add n)
    (waveCos_neg n) (waveSin_neg n) α β
  have hsplit : ∑ μ' : Fin 4, ∑ μ : Fin 4,
        ((∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) *
            (α μ' * α μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 +
              β μ' * β μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2) +
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveSin n z) *
            (α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 -
              β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2)) =
      (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
          ∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) +
        (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
          ∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (β μ' * β μ) +
        ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveSin n z) *
            (α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 -
              β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2) := by
    have e1 : ∀ a : Fin 4 → ℝ, ∀ S : ℝ,
        S * ∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (a μ' * a μ) =
          ∑ μ' : Fin 4, ∑ μ : Fin 4,
            S * ((∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) *
              (a μ' * a μ)) := fun a S ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ' _ ↦ by rw [Finset.mul_sum]
    rw [e1 α, e1 β, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  have hblock : |∑ μ' : Fin 4, ∑ μ : Fin 4,
        (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveSin n z) *
          (α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 -
            β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2)| ≤
      sinErr q n P m3 *
        ((∑ x : Site4D (cube4 M), waveCos n x ^ 2 + ∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
          ((∑ μ : Fin 4, |α μ|) * (∑ μ : Fin 4, |β μ|))) := by
    have hw : ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (|α μ'| * |β μ| * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 +
            |β μ'| * |α μ| * ∑ x : Site4D (cube4 M), waveSin n x ^ 2) =
        (∑ x : Site4D (cube4 M), waveCos n x ^ 2 +
            ∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
          ((∑ μ : Fin 4, |α μ|) * (∑ μ : Fin 4, |β μ|)) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [← hw]
    refine abs_sum2_le
      (w := fun μ' μ ↦ |α μ'| * |β μ| * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 +
        |β μ'| * |α μ| * ∑ x : Site4D (cube4 M), waveSin n x ^ 2) fun μ' μ ↦ ?_
    rw [abs_mul]
    have hterm : |α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 -
          β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2| ≤
        |α μ'| * |β μ| * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 +
          |β μ'| * |α μ| * ∑ x : Site4D (cube4 M), waveSin n x ^ 2 := by
      have s := abs_sub (α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2)
        (β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2)
      have e1 : |α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2| =
          |α μ'| * |β μ| * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hSc]
      have e2 : |β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2| =
          |β μ'| * |α μ| * ∑ x : Site4D (cube4 M), waveSin n x ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hSs]
      linarith
    exact mul_le_mul (hsin μ' μ) hterm (abs_nonneg _) hE0
  rw [hform, hsplit]
  have e : (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
          ∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) +
        (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
          ∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (β μ' * β μ) +
        ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveSin n z) *
            (α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 -
              β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2) -
        ((∑ x : Site4D (cube4 M), waveCos n x ^ 2) * twoInv q (cubeMomentum M n) α +
          (∑ x : Site4D (cube4 M), waveSin n x ^ 2) * twoInv q (cubeMomentum M n) β) =
      (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
          (∑ μ' : Fin 4, ∑ μ : Fin 4,
              (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) -
            twoInv q (cubeMomentum M n) α) +
        (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
          (∑ μ' : Fin 4, ∑ μ : Fin 4,
              (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (β μ' * β μ) -
            twoInv q (cubeMomentum M n) β) +
        ∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveSin n z) *
            (α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 -
              β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2) := by
    ring
  rw [e]
  have t1 := abs_add_le
    ((∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
        (∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) -
          twoInv q (cubeMomentum M n) α) +
      (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
        (∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (β μ' * β μ) -
          twoInv q (cubeMomentum M n) β))
    (∑ μ' : Fin 4, ∑ μ : Fin 4,
      (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveSin n z) *
        (α μ' * β μ * ∑ x : Site4D (cube4 M), waveCos n x ^ 2 -
          β μ' * α μ * ∑ x : Site4D (cube4 M), waveSin n x ^ 2))
  have t2 := abs_add_le
    ((∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
      (∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) -
        twoInv q (cubeMomentum M n) α))
    ((∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
      (∑ μ' : Fin 4, ∑ μ : Fin 4,
          (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (β μ' * β μ) -
        twoInv q (cubeMomentum M n) β))
  have a1 : |(∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
        (∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (α μ' * α μ) -
          twoInv q (cubeMomentum M n) α)| ≤
      (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
        ((∑ μ : Fin 4, |α μ|) ^ 2 * cosErr q n P m4) := by
    rw [abs_mul, abs_of_nonneg hSc]
    exact mul_le_mul_of_nonneg_left hcα hSc
  have a2 : |(∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
        (∑ μ' : Fin 4, ∑ μ : Fin 4,
            (∑ z : Site4D (cube4 M), crossKernel q μ' μ z * waveCos n z) * (β μ' * β μ) -
          twoInv q (cubeMomentum M n) β)| ≤
      (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
        ((∑ μ : Fin 4, |β μ|) ^ 2 * cosErr q n P m4) := by
    rw [abs_mul, abs_of_nonneg hSs]
    exact mul_le_mul_of_nonneg_left hcβ hSs
  linarith

/-! ## Section 4 (`HPW4`). The first rung in closed form -/

/-- **`HPW4` (`abs_hessForm_waveLinkField_sub_twoInv_le_closedForm`).** THE SECOND DERIVATIVE
    OF THE INTEGRATED SLICE ON A PLANE-WAVE LINK FIELD, AT THE UNIT COARSE FIELD OF THE FIRST
    RUNG, IN CLOSED FORM: for every compact connected simple Lie group, on the cubic doubled
    torus of side `M ≥ 2 (ρ + D_sh + 3)`, with cosine amplitudes `α` and sine amplitudes `β`,
    the Hessian form is the two invariants on `α` and on `β` with the squared norms of the
    two waves, up to the cosine errors and the sine block of the third order, with
    `64 V (a_ker β)² E (F + E) C_sh θ_sh^ρ` for the total far sum and `hessMomentBound` at
    `p = 3`, `p = 4` for the moments. -/
theorem abs_hessForm_waveLinkField_sub_twoInv_le_closedForm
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
        (_hM : 2 * (ρ + D_sh + 3) ≤ M) (n : Fin 4 → ℤ) (α₁ β₁ : Fin 4 → ℝ) {P B : ℝ}
        (_hP : ∀ ν : Fin 4, |cubeMomentum M n ν| ≤ P)
        (_hB : 64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
            ((a_ker * β) ^ 2 *
              (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
              (C_sh * θ_sh ^ ρ))) ≤ B),
        |hessForm (carrierRange L) (a_ker * β) β (cube4 M') (simpleGroupOneParamRegular L X)
              (waveLinkField (N := cube4 M) (waveCos n) (waveSin n) α₁ β₁)
              (waveLinkField (N := cube4 M) (waveCos n) (waveSin n) α₁ β₁) -
            ((∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
                twoInv (M := M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
                  (simpleGroupOneParamRegular L X)) (cubeMomentum M n) α₁ +
              (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
                twoInv (M := M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
                  (simpleGroupOneParamRegular L X)) (cubeMomentum M n) β₁)| ≤
          (∑ x : Site4D (cube4 M), waveCos n x ^ 2) *
              ((∑ μ : Fin 4, |α₁ μ|) ^ 2 *
                ((M : ℝ) * B +
                  (M : ℝ) * ((M : ℝ) + 1) ^ 2 * B *
                    (∑ τ : Fin 4, |cubeMomentum M n τ|) ^ 2 +
                  1 / 2 * P ^ 4 *
                    hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
                      (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
                      (∑ z : Site4D (cube4 M), centredNorm z ^ 4))) +
            (∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
              ((∑ μ : Fin 4, |β₁ μ|) ^ 2 *
                ((M : ℝ) * B +
                  (M : ℝ) * ((M : ℝ) + 1) ^ 2 * B *
                    (∑ τ : Fin 4, |cubeMomentum M n τ|) ^ 2 +
                  1 / 2 * P ^ 4 *
                    hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
                      (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
                      (∑ z : Site4D (cube4 M), centredNorm z ^ 4))) +
            (∑ x : Site4D (cube4 M), waveCos n x ^ 2 +
                ∑ x : Site4D (cube4 M), waveSin n x ^ 2) *
              ((∑ μ : Fin 4, |α₁ μ|) * (∑ μ : Fin 4, |β₁ μ|) *
                ((∑ τ : Fin 4, |cubeMomentum M n τ|) * (((M : ℝ) + (M : ℝ) ^ 2 / 2) * B) +
                  2 * P ^ 3 *
                    hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
                      (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 3
                      (∑ z : Site4D (cube4 M), centredNorm z ^ 3))) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hball⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro M M' _ _ hM' ρ hρ β hβ hρ_sw X hM n α₁ β₁ P B hP hB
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
  have hF64 : farTotal (N := cube4 M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
        (simpleGroupOneParamRegular L X)) ≤
      64 * ((Fintype.card (Site4D (cube4 M)) : ℝ) *
        ((a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
          (C_sh * θ_sh ^ ρ))) :=
    farTotal_le_of_far_bound _ (r := ρ + D_sh) hb0 (fun _ ↦ hM) fun μ' ν z h1 h2 ↦
      hball (Nc := cube4 M) (Nf := cube4 M') (fun _ ↦ hM') (0 : Site4D (cube4 M)) μ' hρ hβ
        hρ_sw X ((z, ν) : Link4D (cube4 M)) h1 h2
  have hF : farTotal (N := cube4 M) (hessKernel (carrierRange L) (a_ker * β) β (cube4 M')
        (simpleGroupOneParamRegular L X)) ≤ B := hF64.trans hB
  have hmom : ∀ (p : ℕ), 1 ≤ p → ∀ μ' μ : Fin 4,
      ∑ z : Site4D (cube4 M), |crossKernel (hessKernel (carrierRange L) (a_ker * β) β
          (cube4 M') (simpleGroupOneParamRegular L X)) μ' μ z| * centredNorm z ^ p ≤
        hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
          (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ p
          (∑ z : Site4D (cube4 M), centredNorm z ^ p) := fun p hp μ' μ ↦
    hessKernel_crossMoment_le_of_ball L hc hC hθ0 hθ1 hβ0 hβc X
      (fun μ'' _ hρ1 hρs e' h1 h2 ↦
        hball (Nc := cube4 M) (Nf := cube4 M') (fun _ ↦ hM') (0 : Site4D (cube4 M)) μ'' hρ1
          hβ hρs X e' h1 h2) μ' μ p hp
  have hF0 := farTotal_nonneg (N := cube4 M) (hessKernel (carrierRange L) (a_ker * β) β
    (cube4 M') (simpleGroupOneParamRegular L X))
  have hmain := abs_linkForm_waveLinkField_sub_twoInv_le hq hM2 n α₁ β₁ hP
    (hmom 3 (by norm_num)) (hmom 4 (by norm_num))
  rw [hessForm_eq_sum_hessKernel (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) β
    (simpleGroupOneParamRegular L X)]
  refine hmain.trans ?_
  unfold cosErr sinErr
  gcongr

end

end Aperanton.HessianFormOnPlaneWaveLinkFieldsAndItsSineBlockOfTheThirdOrder4D
