/-
  Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
  The Maxwell form in a coordinate plane, from the gauge-null law alone: the longitudinal
  entry of the stiffness is the mass coefficient times a number of the circle, exactly; the
  mixed second moment of a cross kernel is minus half the transverse stiffness, up to sums
  over the layers at half the side of the torus.
-/
import Aperanton.LongitudinalStiffnessOnWavesOfItsOwnCoordinateAndTheLowestMode4D
import Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D

set_option linter.style.header false

/-!
# The mixed stiffness of a cross kernel is minus half the transverse stiffness

## What it binds
A kernel `q` on the pairs of links of a torus that is gauge-null (every row annihilates the
lattice gradients), its kernel of one direction `dirKernel`, its cross kernels `crossKernel`,
the stiffness `stiffnessCoeff` and the stiffness tensor `stiffTensor` in the centred
coordinates, the identity `total_mul_circleSecondMoment_eq` of the gauge-null law, and the
Hessian kernel `hessKernel` of the integrated slice of one block step at the unit coarse
field with its gauge-null law, its symmetry and its translations.

## What it proves
* `MSC0` (`side_mul_longitudinalStiffness_eq`, `abs_centredCoord_le_half`,
  `sum_centredCoord_sq_le`, `abs_longitudinalStiffness_le_total`). THE LONGITUDINAL ENTRY IS
  THE MASS COEFFICIENT, EXACTLY: `n κ_μμ = −½ (Σ_z k z) Σ_t c(t)²`, `n` the side along `μ`
  and `c` the centred coordinate, so `|κ_μμ| ≤ |Σ_z k z| n² / 8`. This is the identity
  `total_mul_circleSecondMoment_eq` read on the stiffness; it carries no fourth moment.
* `MSC1` (`shift_coord_same`, `shift_coord_ne`, `gaugeNull_row_dir_sum`,
  `gaugeNull_two_coord`). THE GAUGE-NULL LAW ON A PRODUCT OF TWO COORDINATE FUNCTIONS: for
  two different coordinates `α`, `γ`, every row `μ'`, every `f` of the circle of `α` and `g`
  of the circle of `γ`,
  `Σ_z K_{μ'α}(z) (f(z_α + 1) − f(z_α)) g(z_γ) + Σ_z K_{μ'γ}(z) f(z_α) (g(z_γ + 1) − g(z_γ)) = 0`.
* `MSC2` (`wrapDef`, `seamA`, `antiDef`, `centredCoord_succ_eq`, `centredCoord_neg_exists`,
  `abs_wrapDef_le`, `wrapDef_eq_zero_of_not_far`, `abs_antiDef_le`,
  `antiDef_eq_zero_of_not_far`). The defects of the centred coordinate: one step raises it by
  `1 + wrapDef`, the reflection of the circle changes its sign up to `antiDef`; both defects
  vanish at the points whose centred coordinate is below `n / 2 − 1` in absolute value, and
  are at most `n + 1` and `n`.
* `MSC3` (`plane_secondMoment_relation`, `dirKernel_neg_of_symm_translation`,
  `sum_even_mul_centredCoord`, `transverse_add_two_mixed_eq`). THE RELATION IN A COORDINATE
  PLANE, EXACT: for the row `γ` and the coordinates `α ≠ γ`,
  `κ_⊥ + 2 T_mixed = −½ (S_anti − S_wrap − S_seam)`, with `κ_⊥ = stiffnessCoeff q γ α` the
  transverse stiffness of the direction `γ` along `α`,
  `T_mixed = stiffTensor (crossKernel q γ α) α γ`, and three sums in which every term carries
  a defect of the centred coordinate of `α` or of `γ`.
* `MSC4` (`farAbs`, `abs_sum_mul_farWeight_le`, `abs_transverse_add_two_mixed_le`). THE BOUND:
  `|κ_⊥ + 2 T_mixed|` is at most a polynomial in the two sides times the absolute sums of the
  two kernels over the layers at half the side.
* `MSC5` (`hessKernel_symm`, `dirKernel_hessKernel_neg`,
  `abs_hessKernel_transverse_add_two_mixed_le`, `side_mul_hessKernel_longitudinalStiffness_eq`).
  ON WILSON'S MEASURE, at the unit coarse field of the first rung, with no hypothesis.

## How it meets the other roots
The Maxwell form on a plane wave with the momentum `p` reads `κ (p² δ_μν − p_μ p_ν)` on the
amplitudes. On the stiffness tensors of the sixteen cross kernels this asks: the longitudinal
entries are zero (`MSC0`, exact up to the mass coefficient); in the plane of two coordinates
the entry between the two directions is `−κ p_α p_γ`, which is `T_mixed = −κ_⊥ / 2` (`MSC3`,
`MSC4`). Both follow from the gauge-null law with no reflection of an axis. The entries that
involve a third coordinate are not treated here: under the axis permutations alone they carry
the second invariant of the curvature form.

## Its strength
No named hypothesis. `MSC0` to `MSC4`: a gauge-null kernel; `MSC3`'s second half and `MSC4`
ask the kernel of the direction `γ` to be even, which a symmetric kernel that is invariant
under the translations is. The sums over the layers at half the side are not bounded here by
the decay of the kernel. The value of the transverse stiffness is not treated. The count read
from the finish line of the named statements stays seven.

## The domain of the theorems
`MSC0` to `MSC4`: every torus with sides at least 2 in the two coordinates. `MSC5`: every
compact second-countable Hausdorff group with a regular one-parameter subgroup and a
continuous class function as plaquette function, every doubled torus, every sharpness and
coupling.
-/

set_option autoImplicit false

namespace Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
open Aperanton.LongitudinalStiffnessOnWavesOfItsOwnCoordinateAndTheLowestMode4D

noncomputable section

/-! ## Section 0 (`MSC0`). The longitudinal entry is the mass coefficient, exactly -/

/-- **`MSC0` (`side_mul_longitudinalStiffness_eq`).** THE LONGITUDINAL STIFFNESS OF A
    GAUGE-NULL KERNEL, EXACTLY: the side along `μ` times the stiffness of the direction `μ`
    along its own coordinate is minus half the total of the kernel times the second moment of
    the centred coordinate on the circle. -/
theorem side_mul_longitudinalStiffness_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) :
    (N μ : ℝ) * stiffnessCoeff q μ μ =
      -(1 / 2) * ((∑ z : Site4D N, dirKernel q μ z) *
        ∑ t : ZMod (N μ), centredCoord t ^ 2) := by
  rw [total_mul_circleSecondMoment_eq q hG μ]
  unfold stiffnessCoeff
  ring

/-- **`MSC0` (`abs_centredCoord_le_half`).** The centred coordinate of a point of a circle of
    `n` points is at most `n / 2` in absolute value. -/
theorem abs_centredCoord_le_half {n : ℕ} [NeZero n] (t : ZMod n) :
    |centredCoord t| ≤ (n : ℝ) / 2 := by
  have h1 := ZMod.natAbs_valMinAbs_le t
  have h3 : |centredCoord t| = ((t.valMinAbs.natAbs : ℕ) : ℝ) := by
    unfold centredCoord
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h3]
  have h4 : ((t.valMinAbs.natAbs : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  exact h4.trans Nat.cast_div_le

/-- **`MSC0` (`sum_centredCoord_sq_le`).** The second moment of the centred coordinate on a
    circle of `n` points is at most `n (n / 2)²`. -/
theorem sum_centredCoord_sq_le (n : ℕ) [NeZero n] :
    ∑ t : ZMod n, centredCoord t ^ 2 ≤ (n : ℝ) * ((n : ℝ) / 2) ^ 2 := by
  have h : ∀ t ∈ (Finset.univ : Finset (ZMod n)),
      centredCoord t ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := fun t _ ↦ by
    have h1 := abs_le.mp (abs_centredCoord_le_half t)
    exact sq_le_sq' h1.1 h1.2
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
  exact hs

/-- **`MSC0` (`abs_longitudinalStiffness_le_total`).** The longitudinal stiffness of a
    gauge-null kernel is at most the absolute total of the kernel times `n² / 8`. -/
theorem abs_longitudinalStiffness_le_total {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) :
    |stiffnessCoeff q μ μ| ≤ |∑ z : Site4D N, dirKernel q μ z| * (N μ : ℝ) ^ 2 / 8 := by
  have hn : (0 : ℝ) < (N μ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N μ)))
  have hS0 : 0 ≤ ∑ t : ZMod (N μ), centredCoord t ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  have hS := sum_centredCoord_sq_le (N μ)
  have h2 : |(N μ : ℝ) * stiffnessCoeff q μ μ| =
      1 / 2 * (|∑ z : Site4D N, dirKernel q μ z| * ∑ t : ZMod (N μ), centredCoord t ^ 2) := by
    rw [side_mul_longitudinalStiffness_eq q hG μ, abs_mul, abs_mul, abs_of_nonneg hS0]
    norm_num
  rw [abs_mul, abs_of_pos hn] at h2
  have h3 := mul_le_mul_of_nonneg_left hS (abs_nonneg (∑ z : Site4D N, dirKernel q μ z))
  have h4 : (N μ : ℝ) * |stiffnessCoeff q μ μ| ≤
      (N μ : ℝ) * (|∑ z : Site4D N, dirKernel q μ z| * (N μ : ℝ) ^ 2 / 8) := by
    rw [h2]
    calc 1 / 2 * (|∑ z : Site4D N, dirKernel q μ z| * ∑ t : ZMod (N μ), centredCoord t ^ 2)
        ≤ 1 / 2 * (|∑ z : Site4D N, dirKernel q μ z| *
            ((N μ : ℝ) * ((N μ : ℝ) / 2) ^ 2)) := by linarith
      _ = (N μ : ℝ) * (|∑ z : Site4D N, dirKernel q μ z| * (N μ : ℝ) ^ 2 / 8) := by ring
  exact le_of_mul_le_mul_left h4 hn

/-! ## Section 1 (`MSC1`). The gauge-null law on a product of two coordinate functions -/

/-- **`MSC1` (`shift_coord_same`).** The shifted site has the coordinate raised by one in the
    direction of the shift. -/
theorem shift_coord_same {N : Fin 4 → ℕ} (z : Site4D N) (μ : Fin 4) :
    (shiftSite4D z μ) μ = z μ + 1 := by
  unfold shiftSite4D
  rw [Function.update_self]

/-- **`MSC1` (`shift_coord_ne`).** The shifted site keeps its other coordinates. -/
theorem shift_coord_ne {N : Fin 4 → ℕ} (z : Site4D N) {μ ν : Fin 4} (h : ν ≠ μ) :
    (shiftSite4D z μ) ν = z ν := by
  unfold shiftSite4D
  rw [Function.update_of_ne h]

/-- **`MSC1` (`gaugeNull_row_dir_sum`).** The gauge-null law of the row `(0, μ')`, written by
    directions and sites with the cross kernels. -/
theorem gaugeNull_row_dir_sum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) (F : Site4D N → ℝ) :
    ∑ μ : Fin 4, ∑ z : Site4D N, crossKernel q μ' μ z * (F (shiftSite4D z μ) - F z) = 0 := by
  have h := hG F ((0 : Site4D N), μ')
  rw [sum_link_eq_sum_dir_sum_site] at h
  exact h

/-- **`MSC1` (`gaugeNull_two_coord`).** THE GAUGE-NULL LAW ON A PRODUCT OF TWO COORDINATE
    FUNCTIONS: for two different coordinates `α`, `γ`, the cross kernel of the direction `α`
    against the forward difference of `f` times `g`, plus the cross kernel of the direction
    `γ` against `f` times the forward difference of `g`, is zero in every row. -/
theorem gaugeNull_two_coord {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' : Fin 4) {α γ : Fin 4} (hαγ : α ≠ γ)
    (f : ZMod (N α) → ℝ) (g : ZMod (N γ) → ℝ) :
    ∑ z : Site4D N, crossKernel q μ' α z * ((f (z α + 1) - f (z α)) * g (z γ)) +
      ∑ z : Site4D N, crossKernel q μ' γ z * (f (z α) * (g (z γ + 1) - g (z γ))) = 0 := by
  have h := gaugeNull_row_dir_sum q hG μ' (fun z ↦ f (z α) * g (z γ))
  have hsplit : ∑ μ : Fin 4, ∑ z : Site4D N, crossKernel q μ' μ z *
        (f ((shiftSite4D z μ) α) * g ((shiftSite4D z μ) γ) - f (z α) * g (z γ)) =
      ∑ z : Site4D N, crossKernel q μ' α z *
        (f ((shiftSite4D z α) α) * g ((shiftSite4D z α) γ) - f (z α) * g (z γ)) +
      ∑ z : Site4D N, crossKernel q μ' γ z *
        (f ((shiftSite4D z γ) α) * g ((shiftSite4D z γ) γ) - f (z α) * g (z γ)) := by
    refine Fintype.sum_eq_add α γ hαγ fun μ hμ ↦ ?_
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [shift_coord_ne z hμ.1.symm, shift_coord_ne z hμ.2.symm, sub_self, mul_zero]
  have e1 : ∀ z : Site4D N, crossKernel q μ' α z *
        (f ((shiftSite4D z α) α) * g ((shiftSite4D z α) γ) - f (z α) * g (z γ)) =
      crossKernel q μ' α z * ((f (z α + 1) - f (z α)) * g (z γ)) := fun z ↦ by
    rw [shift_coord_same, shift_coord_ne z hαγ.symm]
    ring
  have e2 : ∀ z : Site4D N, crossKernel q μ' γ z *
        (f ((shiftSite4D z γ) α) * g ((shiftSite4D z γ) γ) - f (z α) * g (z γ)) =
      crossKernel q μ' γ z * (f (z α) * (g (z γ + 1) - g (z γ))) := fun z ↦ by
    rw [shift_coord_same, shift_coord_ne z hαγ]
    ring
  rw [hsplit, Finset.sum_congr rfl fun z _ ↦ e1 z, Finset.sum_congr rfl fun z _ ↦ e2 z] at h
  exact h

/-! ## Section 2 (`MSC2`). The defects of the centred coordinate -/

/-- **`MSC2` (`wrapDef`).** The defect of one step: the centred coordinate after one step,
    minus the centred coordinate, minus one. -/
def wrapDef {n : ℕ} (t : ZMod n) : ℝ := centredCoord (t + 1) - centredCoord t - 1

/-- **`MSC2` (`seamA`).** The defect of the square of the centred coordinate under one step,
    beyond the defect of the coordinate. -/
def seamA {n : ℕ} (t : ZMod n) : ℝ := wrapDef t * (2 * centredCoord t + 1 + wrapDef t)

/-- **`MSC2` (`antiDef`).** The defect of the reflection of the circle: the centred coordinate
    plus the centred coordinate of the opposite point. -/
def antiDef {n : ℕ} (t : ZMod n) : ℝ := centredCoord t + centredCoord (-t)

/-- **`MSC2` (`centredCoord_succ_eq`).** One step raises the centred coordinate by one plus
    the defect. -/
theorem centredCoord_succ_eq {n : ℕ} (t : ZMod n) :
    centredCoord (t + 1) = centredCoord t + 1 + wrapDef t := by
  unfold wrapDef
  ring

/-- **`MSC2` (`centredCoord_neg_exists`).** The centred coordinate of the opposite point is
    minus the centred coordinate, up to a whole number of turns. -/
theorem centredCoord_neg_exists {n : ℕ} (a : ZMod n) :
    ∃ q : ℤ, centredCoord (-a) = -centredCoord a + (n : ℝ) * (q : ℝ) := by
  have hcast : (((-a.valMinAbs : ℤ)) : ZMod n) = (((-a).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_neg, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast
  refine ⟨q, ?_⟩
  have h : ((-a).valMinAbs : ℤ) = -a.valMinAbs + (n : ℤ) * q := by linarith
  unfold centredCoord
  exact_mod_cast h

/-- **`MSC2` (`abs_wrapDef_le`).** The defect of one step is at most `n + 1`. -/
theorem abs_wrapDef_le {n : ℕ} [NeZero n] (t : ZMod n) : |wrapDef t| ≤ (n : ℝ) + 1 := by
  unfold wrapDef
  have h1 := abs_le.mp (abs_centredCoord_le_half (t + 1))
  have h2 := abs_le.mp (abs_centredCoord_le_half t)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`MSC2` (`wrapDef_eq_zero_of_not_far`).** On a circle of at least two points the defect
    of one step vanishes at every point whose centred coordinate is below `n / 2 − 1` in
    absolute value. -/
theorem wrapDef_eq_zero_of_not_far {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ZMod n)
    (h : ¬ ((n : ℝ) / 2 - 1 ≤ |centredCoord t|)) : wrapDef t = 0 := by
  rw [not_le] at h
  obtain ⟨q, hq⟩ := centredCoord_add_one t
  rw [centredCoord_one hn] at hq
  have hw : wrapDef t = (n : ℝ) * (q : ℝ) := by
    unfold wrapDef
    rw [hq]
    ring
  rw [hw]
  by_contra hne
  have hq0 : q ≠ 0 := by
    intro h0
    apply hne
    rw [h0, Int.cast_zero, mul_zero]
  have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by
    have h5 := Int.one_le_abs hq0
    exact_mod_cast h5
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 := abs_centredCoord_le_half (t + 1)
  have h2 : |(n : ℝ) * (q : ℝ)| ≤ (n : ℝ) / 2 + |centredCoord t| + 1 := by
    have e : (n : ℝ) * (q : ℝ) = centredCoord (t + 1) - centredCoord t - 1 := by
      rw [hq]
      ring
    rw [e]
    have a1 := abs_sub (centredCoord (t + 1) - centredCoord t) 1
    have a2 := abs_sub (centredCoord (t + 1)) (centredCoord t)
    rw [abs_one] at a1
    linarith
  rw [abs_mul, abs_of_pos hn0] at h2
  have h3 : (n : ℝ) ≤ (n : ℝ) * |(q : ℝ)| := le_mul_of_one_le_right hn0.le hq1
  linarith

/-- **`MSC2` (`abs_antiDef_le`).** The defect of the reflection is at most `n`. -/
theorem abs_antiDef_le {n : ℕ} [NeZero n] (t : ZMod n) : |antiDef t| ≤ (n : ℝ) := by
  unfold antiDef
  have h1 := abs_le.mp (abs_centredCoord_le_half t)
  have h2 := abs_le.mp (abs_centredCoord_le_half (-t))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **`MSC2` (`antiDef_eq_zero_of_not_far`).** The defect of the reflection vanishes at every
    point whose centred coordinate is below `n / 2 − 1` in absolute value. -/
theorem antiDef_eq_zero_of_not_far {n : ℕ} [NeZero n] (t : ZMod n)
    (h : ¬ ((n : ℝ) / 2 - 1 ≤ |centredCoord t|)) : antiDef t = 0 := by
  rw [not_le] at h
  obtain ⟨q, hq⟩ := centredCoord_neg_exists t
  have hw : antiDef t = (n : ℝ) * (q : ℝ) := by
    unfold antiDef
    rw [hq]
    ring
  rw [hw]
  by_contra hne
  have hq0 : q ≠ 0 := by
    intro h0
    apply hne
    rw [h0, Int.cast_zero, mul_zero]
  have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by
    have h5 := Int.one_le_abs hq0
    exact_mod_cast h5
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 := abs_centredCoord_le_half (-t)
  have h2 : |(n : ℝ) * (q : ℝ)| ≤ |centredCoord t| + (n : ℝ) / 2 := by
    have e : (n : ℝ) * (q : ℝ) = centredCoord t + centredCoord (-t) := by
      rw [hq]
      ring
    rw [e]
    have a1 := abs_add_le (centredCoord t) (centredCoord (-t))
    linarith
  rw [abs_mul, abs_of_pos hn0] at h2
  have h3 : (n : ℝ) ≤ (n : ℝ) * |(q : ℝ)| := le_mul_of_one_le_right hn0.le hq1
  linarith

/-! ## Section 3 (`MSC3`). The relation in a coordinate plane, exact -/

/-- **`MSC3` (`plane_secondMoment_relation`).** THE SECOND MOMENTS IN A COORDINATE PLANE: for a
    gauge-null kernel, the row `γ` and a coordinate `α ≠ γ`, twice the mixed second moment of
    the cross kernel of the direction `α` plus the second moment of the kernel of the
    direction `γ` along `α` is the first moment of that kernel along `α`, minus two sums in
    which every term carries a defect of one step. -/
theorem plane_secondMoment_relation {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    {α γ : Fin 4} (hαγ : α ≠ γ) :
    2 * ∑ z : Site4D N, crossKernel q γ α z * centredCoord (z α) * centredCoord (z γ) +
        ∑ z : Site4D N, crossKernel q γ γ z * centredCoord (z α) ^ 2 =
      ∑ z : Site4D N, crossKernel q γ γ z * centredCoord (z α) -
        ∑ z : Site4D N, crossKernel q γ γ z *
          ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) -
        ∑ z : Site4D N, crossKernel q γ α z * (seamA (z α) * centredCoord (z γ)) := by
  have P1 := gaugeNull_two_coord q hG γ hαγ (fun t ↦ centredCoord t) (fun t ↦ centredCoord t)
  have P2 := gaugeNull_two_coord q hG γ hαγ (fun t ↦ centredCoord t ^ 2)
    (fun t ↦ centredCoord t)
  have hsum : ∑ z : Site4D N,
      (2 * (crossKernel q γ α z * centredCoord (z α) * centredCoord (z γ)) +
        crossKernel q γ γ z * centredCoord (z α) ^ 2 -
        crossKernel q γ γ z * centredCoord (z α) +
        crossKernel q γ γ z *
          ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) +
        crossKernel q γ α z * (seamA (z α) * centredCoord (z γ))) = 0 := by
    have hpt : ∀ z : Site4D N,
        2 * (crossKernel q γ α z * centredCoord (z α) * centredCoord (z γ)) +
          crossKernel q γ γ z * centredCoord (z α) ^ 2 -
          crossKernel q γ γ z * centredCoord (z α) +
          crossKernel q γ γ z *
            ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) +
          crossKernel q γ α z * (seamA (z α) * centredCoord (z γ)) =
        (crossKernel q γ α z *
            ((centredCoord (z α + 1) ^ 2 - centredCoord (z α) ^ 2) * centredCoord (z γ)) +
          crossKernel q γ γ z *
            (centredCoord (z α) ^ 2 * (centredCoord (z γ + 1) - centredCoord (z γ)))) -
        (crossKernel q γ α z *
            ((centredCoord (z α + 1) - centredCoord (z α)) * centredCoord (z γ)) +
          crossKernel q γ γ z *
            (centredCoord (z α) * (centredCoord (z γ + 1) - centredCoord (z γ)))) := by
      intro z
      rw [centredCoord_succ_eq (z α), centredCoord_succ_eq (z γ)]
      unfold seamA
      ring
    rw [Finset.sum_congr rfl fun z _ ↦ hpt z, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, P2, P1, sub_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- **`MSC3` (`dirKernel_neg_of_symm_translation`).** The kernel of one direction of a
    symmetric kernel that is invariant under the translations is even. -/
theorem dirKernel_neg_of_symm_translation {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (hS : ∀ e e' : Link4D N, q e e' = q e' e)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ : Fin 4) (z : Site4D N) : dirKernel q μ (-z) = dirKernel q μ z := by
  unfold dirKernel
  have h := hT z (0 : Site4D N) (-z) μ μ
  rw [zero_add, neg_add_cancel] at h
  rw [← h]
  exact hS _ _

/-- **`MSC3` (`sum_even_mul_centredCoord`).** The first moment of an even kernel along a
    coordinate is half its sum against the defect of the reflection. -/
theorem sum_even_mul_centredCoord {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Site4D N → ℝ) (hE : ∀ z, k (-z) = k z) (α : Fin 4) :
    ∑ z : Site4D N, k z * centredCoord (z α) =
      1 / 2 * ∑ z : Site4D N, k z * antiDef (z α) := by
  have h1 : ∑ z : Site4D N, k (-z) * centredCoord ((-z) α) =
      ∑ z : Site4D N, k z * centredCoord (z α) :=
    Equiv.sum_comp (Equiv.neg (Site4D N)) (fun z ↦ k z * centredCoord (z α))
  have h2 : ∑ z : Site4D N, k z * antiDef (z α) =
      ∑ z : Site4D N, k z * centredCoord (z α) +
        ∑ z : Site4D N, k (-z) * centredCoord ((-z) α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hE z, Pi.neg_apply]
    unfold antiDef
    ring
  rw [h2, h1]
  ring

/-- **`MSC3` (`transverse_add_two_mixed_eq`).** THE RELATION IN A COORDINATE PLANE, ON THE
    STIFFNESS: for a gauge-null kernel whose kernel of the direction `γ` is even, the
    transverse stiffness of the direction `γ` along `α ≠ γ` plus twice the mixed entry of the
    stiffness tensor of the cross kernel of the row `γ` and the direction `α` is minus half
    of three sums, each of whose terms carries a defect of the centred coordinate. -/
theorem transverse_add_two_mixed_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    {α γ : Fin 4} (hαγ : α ≠ γ) (hE : ∀ z, dirKernel q γ (-z) = dirKernel q γ z) :
    stiffnessCoeff q γ α + 2 * stiffTensor (crossKernel q γ α) α γ =
      -(1 / 2) * (1 / 2 * ∑ z : Site4D N, dirKernel q γ z * antiDef (z α) -
        ∑ z : Site4D N, dirKernel q γ z *
          ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)) -
        ∑ z : Site4D N, crossKernel q γ α z * (seamA (z α) * centredCoord (z γ))) := by
  have h := plane_secondMoment_relation q hG hαγ
  have hK : ∀ z : Site4D N, crossKernel q γ γ z = dirKernel q γ z := fun z ↦ rfl
  simp only [hK] at h
  rw [sum_even_mul_centredCoord (dirKernel q γ) hE α] at h
  unfold stiffnessCoeff stiffTensor
  linarith

/-! ## Section 4 (`MSC4`). The bound by the layers at half the side -/

/-- **`MSC4` (`farAbs`).** The absolute sum of a kernel over the sites whose centred coordinate
    `α` is at least `n / 2 − 1` in absolute value. -/
def farAbs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ) (α : Fin 4) : ℝ :=
  ∑ z : Site4D N, if (N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)| then |k z| else 0

/-- **`MSC4` (`abs_sum_mul_farWeight_le`).** A kernel against a weight that is at most `W` and
    vanishes off the far layers of the coordinate `α` is at most `W` times the far absolute
    sum. -/
theorem abs_sum_mul_farWeight_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (α : Fin 4) (w : Site4D N → ℝ) {W : ℝ} (hW : ∀ z, |w z| ≤ W)
    (hsupp : ∀ z, ¬ ((N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)|) → w z = 0) :
    |∑ z : Site4D N, k z * w z| ≤ W * farAbs k α := by
  unfold farAbs
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  by_cases hz : (N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)|
  · rw [ite_eq_left hz, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hW z) (abs_nonneg _)
  · rw [ite_eq_right hz, hsupp z hz, mul_zero, abs_zero, mul_zero]

/-- **`MSC4` (`abs_transverse_add_two_mixed_le`).** THE BOUND IN A COORDINATE PLANE: for a
    gauge-null kernel whose kernel of the direction `γ` is even, on a torus with sides at
    least 2 along `α` and `γ`, `|κ_⊥ + 2 T_mixed|` is at most a polynomial in the two sides
    times the absolute sums of the two kernels over the far layers. -/
theorem abs_transverse_add_two_mixed_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    {α γ : Fin 4} (hαγ : α ≠ γ) (hE : ∀ z, dirKernel q γ (-z) = dirKernel q γ z)
    (hn : 2 ≤ N α) (hm : 2 ≤ N γ) :
    |stiffnessCoeff q γ α + 2 * stiffTensor (crossKernel q γ α) α γ| ≤
      1 / 2 * ((N α : ℝ) / 2 * farAbs (dirKernel q γ) α +
        (((N α : ℝ) / 2) ^ 2 + (N α : ℝ) / 2) * ((N γ : ℝ) + 1) * farAbs (dirKernel q γ) γ +
        ((N α : ℝ) + 1) * (2 * (N α : ℝ) + 2) * ((N γ : ℝ) / 2) *
          farAbs (crossKernel q γ α) α) := by
  have hn0 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (N γ : ℝ) := Nat.cast_nonneg _
  have hcα : ∀ z : Site4D N, |centredCoord (z α)| ≤ (N α : ℝ) / 2 :=
    fun z ↦ abs_centredCoord_le_half (z α)
  have hcγ : ∀ z : Site4D N, |centredCoord (z γ)| ≤ (N γ : ℝ) / 2 :=
    fun z ↦ abs_centredCoord_le_half (z γ)
  -- the antipode term
  have hA : |∑ z : Site4D N, dirKernel q γ z * antiDef (z α)| ≤
      (N α : ℝ) * farAbs (dirKernel q γ) α :=
    abs_sum_mul_farWeight_le (dirKernel q γ) α (fun z ↦ antiDef (z α))
      (fun z ↦ abs_antiDef_le (z α)) (fun z hz ↦ antiDef_eq_zero_of_not_far (z α) hz)
  -- the wrap term of the direction γ
  have hB : |∑ z : Site4D N, dirKernel q γ z *
      ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ))| ≤
      ((((N α : ℝ) / 2) ^ 2 + (N α : ℝ) / 2) * ((N γ : ℝ) + 1)) *
        farAbs (dirKernel q γ) γ := by
    refine abs_sum_mul_farWeight_le (dirKernel q γ) γ
      (fun z ↦ (centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ))
      (fun z ↦ ?_) (fun z hz ↦ ?_)
    · rw [abs_mul]
      have h1 : |centredCoord (z α) ^ 2 - centredCoord (z α)| ≤
          ((N α : ℝ) / 2) ^ 2 + (N α : ℝ) / 2 := by
        have a1 := abs_sub (centredCoord (z α) ^ 2) (centredCoord (z α))
        have a2 : |centredCoord (z α) ^ 2| ≤ ((N α : ℝ) / 2) ^ 2 := by
          rw [abs_pow]
          have b := abs_le.mp (hcα z)
          exact sq_le_sq' (by linarith [abs_nonneg (centredCoord (z α))]) (hcα z)
        linarith [hcα z]
      exact mul_le_mul h1 (abs_wrapDef_le (z γ)) (abs_nonneg _)
        (by positivity)
    · rw [wrapDef_eq_zero_of_not_far hm (z γ) hz, mul_zero]
  -- the seam term of the direction α
  have hC : |∑ z : Site4D N, crossKernel q γ α z * (seamA (z α) * centredCoord (z γ))| ≤
      (((N α : ℝ) + 1) * (2 * (N α : ℝ) + 2) * ((N γ : ℝ) / 2)) *
        farAbs (crossKernel q γ α) α := by
    refine abs_sum_mul_farWeight_le (crossKernel q γ α) α
      (fun z ↦ seamA (z α) * centredCoord (z γ)) (fun z ↦ ?_) (fun z hz ↦ ?_)
    · rw [abs_mul]
      have h1 : |seamA (z α)| ≤ ((N α : ℝ) + 1) * (2 * (N α : ℝ) + 2) := by
        unfold seamA
        rw [abs_mul]
        have a1 := abs_wrapDef_le (z α)
        have a2 : |2 * centredCoord (z α) + 1 + wrapDef (z α)| ≤ 2 * (N α : ℝ) + 2 := by
          have b1 := abs_le.mp (hcα z)
          have b2 := abs_le.mp a1
          rw [abs_le]
          constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
        exact mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      exact mul_le_mul h1 (hcγ z) (abs_nonneg _) (by positivity)
    · unfold seamA
      rw [wrapDef_eq_zero_of_not_far hn (z α) hz, zero_mul, zero_mul]
  rw [transverse_add_two_mixed_eq q hG hαγ hE, abs_mul]
  have h12 : |(-(1 / 2 : ℝ))| = 1 / 2 := by norm_num
  rw [h12]
  have habs := abs_sub (1 / 2 * ∑ z : Site4D N, dirKernel q γ z * antiDef (z α) -
      ∑ z : Site4D N, dirKernel q γ z *
        ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)))
    (∑ z : Site4D N, crossKernel q γ α z * (seamA (z α) * centredCoord (z γ)))
  have habs2 := abs_sub (1 / 2 * ∑ z : Site4D N, dirKernel q γ z * antiDef (z α))
    (∑ z : Site4D N, dirKernel q γ z *
      ((centredCoord (z α) ^ 2 - centredCoord (z α)) * wrapDef (z γ)))
  have hA2 : |1 / 2 * ∑ z : Site4D N, dirKernel q γ z * antiDef (z α)| ≤
      (N α : ℝ) / 2 * farAbs (dirKernel q γ) α := by
    rw [abs_mul]
    have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [this]
    linarith
  linarith

/-! ## Section 5 (`MSC5`). On Wilson's measure, at the unit coarse field of the first rung -/

/-- **`MSC5` (`hessKernel_symm`).** The kernel of the Hessian form is symmetric. -/
theorem hessKernel_symm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (a β : ℝ) (R : OneParamRegular G s)
    (e e' : Link4D Nc) :
    hessKernel G a β Nf R e e' = hessKernel G a β Nf R e' e := by
  unfold hessKernel
  exact hessForm_comm G a β R _ _

/-- **`MSC5` (`dirKernel_hessKernel_neg`).** The kernel of one direction of the Hessian kernel
    is even. -/
theorem dirKernel_hessKernel_neg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (a β : ℝ)
    (R : OneParamRegular G s) (μ : Fin 4) (z : Site4D Nc) :
    dirKernel (hessKernel G a β Nf R) μ (-z) = dirKernel (hessKernel G a β Nf R) μ z :=
  dirKernel_neg_of_symm_translation (hessKernel G a β Nf R)
    (fun e e' ↦ hessKernel_symm G a β R e e')
    (fun v x y μ ν ↦ hessKernel_translation G hNf a β R v x y μ ν) μ z

/-- **`MSC5` (`abs_hessKernel_transverse_add_two_mixed_le`).** THE MAXWELL RELATION IN A
    COORDINATE PLANE FOR THE INTEGRATED SLICE: at the unit coarse field of the first rung, the
    transverse stiffness of the direction `γ` along `α ≠ γ` plus twice the mixed entry of the
    cross kernel of the row `γ` and the direction `α` is at most a polynomial in the two
    sides times the absolute sums of the two kernels over the far layers. -/
theorem abs_hessKernel_transverse_add_two_mixed_le (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    {α γ : Fin 4} (hαγ : α ≠ γ) (hn : 2 ≤ Nc α) (hm : 2 ≤ Nc γ) :
    |stiffnessCoeff (N := Nc) (hessKernel G a β Nf R) γ α +
        2 * stiffTensor (N := Nc) (crossKernel (hessKernel G a β Nf R) γ α) α γ| ≤
      1 / 2 * ((Nc α : ℝ) / 2 * farAbs (N := Nc) (dirKernel (hessKernel G a β Nf R) γ) α +
        (((Nc α : ℝ) / 2) ^ 2 + (Nc α : ℝ) / 2) * ((Nc γ : ℝ) + 1) *
          farAbs (N := Nc) (dirKernel (hessKernel G a β Nf R) γ) γ +
        ((Nc α : ℝ) + 1) * (2 * (Nc α : ℝ) + 2) * ((Nc γ : ℝ) / 2) *
          farAbs (N := Nc) (crossKernel (hessKernel G a β Nf R) γ α) α) :=
  abs_transverse_add_two_mixed_le (hessKernel G a β Nf R)
    (fun φ e' ↦ hessKernel_gaugeNull G hNf hs hs_conj a β R φ e') hαγ
    (fun z ↦ dirKernel_hessKernel_neg G hNf a β R γ z) hn hm

/-- **`MSC5` (`side_mul_hessKernel_longitudinalStiffness_eq`).** THE LONGITUDINAL STIFFNESS OF
    THE INTEGRATED SLICE, EXACTLY: the side along `μ` times the longitudinal stiffness is
    minus half the total of the kernel of the direction `μ` times the second moment of the
    centred coordinate on the circle. -/
theorem side_mul_hessKernel_longitudinalStiffness_eq (G : Type*) [Group G]
    [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (μ : Fin 4) :
    (Nc μ : ℝ) * stiffnessCoeff (N := Nc) (hessKernel G a β Nf R) μ μ =
      -(1 / 2) * ((∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z) *
        ∑ t : ZMod (Nc μ), centredCoord t ^ 2) :=
  side_mul_longitudinalStiffness_eq (hessKernel G a β Nf R)
    (fun φ e' ↦ hessKernel_gaugeNull G hNf hs hs_conj a β R φ e') μ

end

end Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
