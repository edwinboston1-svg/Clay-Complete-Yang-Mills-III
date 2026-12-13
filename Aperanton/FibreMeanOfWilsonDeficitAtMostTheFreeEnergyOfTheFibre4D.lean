/-
  Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
  Gibbs' inequality for the fibre of one block step. Under the fibre law (Wilson's measure
  weighted by a positive kernel) the mean of minus the logarithm of the kernel is at most the
  free energy of the integrated slice, and the mean of the whole exponent is at most the free
  energy of the fibre against the Haar measure. For the stapled kernel at ANY coarse field and
  any coupling: the coupling times the fibre mean of Wilson's deficit sum over the fine
  plaquettes is at most a small-ball term of the fine box plus the logarithm of the kernel's
  supremum plus the integrated slice at that coarse field.
-/
import Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
import Aperanton.StapledLinkKernelUniformSupBound4D

set_option linter.style.header false

/-!
# The fibre mean of Wilson's deficit is at most the free energy of the fibre

## What it binds

Wilson's action `wilsonAction4D`, weight `wilsonBoltzmann4D`, partition function
`wilsonPartition4D` and expectation `ymExpect4D`; the fibre mean `softFibreMean`; the stapled
block kernel `stapledBlockKer` with the bound of its link kernel (`KSB3`,
`stapledLinkKer_le_poly_const`); the small ball of the partition function (`WF2`,
`wilsonPartition4D_ge_smallBall`) with the count of a unitary carrier (`CB2`, `CB3`); the
character `charPlaq` and the Frobenius norm; the global minimiser of the integrated slice
(root 1036, `SDC5`, `SDC8`).

## What it proves

* `FFE0` (`continuous_wilsonAction4D_field`, `softFibreMean_add_const`,
  `dim_sub_charPlaq_eq_half_sq`). Wilson's action is continuous in the field; the fibre mean
  of an observable plus a constant is the fibre mean plus the constant; the deficit
  `d − χ(g)` of a unitary carrier is half the square of the distance of `ρ(g)` from the unit.
* `FFE1` (`softFibreMean_neg_log_le`). GIBBS' INEQUALITY AGAINST WILSON'S MEASURE: for a
  continuous positive kernel `κ`, the fibre mean of `−log κ` is at most `−log E[κ]`, the free
  energy of the integrated slice.
* `FFE2` (`softFibreMean_neg_action_sub_log_le`). GIBBS' INEQUALITY AGAINST THE HAAR MEASURE:
  the fibre mean of the whole exponent `−S_β − log κ` is at most
  `−log Z − log E[κ]`, the free energy of the fibre.
* `FFE3` (`softFibreMean_neg_action_le_of_kernel_le`). For a kernel bounded above by `B`: the
  fibre mean of `−S_β` is at most `log B − log Z − log E[κ]`.
* `FFE4` (`stapledBlockKer_le_linkKerSup_pow`, `stapled_fibreMean_deficit_le`). THE STAPLED
  KERNEL AT ANY COARSE FIELD. The block kernel is at most the bound of the link kernel to the
  number of the coarse links. FROM small-ball data of the group (an open set `W` of positive
  Haar mass on whose plaquettes the character is at least `m`), at every coupling `β ≥ 0` and
  every coarse field `V`: the fibre mean of `β Σ_p (m − χ(U_p))` is at most
  `#links_f (−log Haar(W)) + #links_c log K + F(V)`, `F(V)` the integrated slice at `V`.
* `FFE5` (`stapled_fibreMean_deficit_le_carrier`,
  `exists_isMin_stapled_fibreMean_deficit_le_carrier`). WITH THE COUNT OF THE CARRIER, NO
  HYPOTHESIS ON THE GROUP: for a natural `M ≥ 1` and `ε` with `4 d² < ε M²`, at every coupling
  `β ≥ 0` and every coarse field `V`, the fibre mean of `β Σ_p (d − χ(U_p))` is at most
  `16 ε β #plaquettes_f + #links_f 2 d² log M + #links_c log K + F(V)`; at a global minimiser
  of the integrated slice the last term is at most `0`.

## How it meets the other roots

The right sides of the upper side of part (d1) of the rung tool (roots 1007 and 1017) are
fibre means at the coarse field `V` of sums over the fine plaquettes in which the distance of
a fine plaquette from the unit enters; the plan's entry of 2026-12-10 00:36 names "the mean
under the fibre law of the distance of a fine plaquette from the unit" as the act after them.
`FFE5` is that mean for the sum of the squares over the fine box (`FFE0`: the deficit is half
the squared distance): with `ε = 1 / β` and `M` of the order `d √β` it reads
`(β / 2) Σ_p E_V ‖ρ(U_p) − 1‖² ≤ 16 #plaquettes_f + #links_f d² log (c d² β) + #links_c log K
+ F(V)`. It asks no decay of correlations and no chart: the fibre law's relative entropy
against the Haar measure is not negative. The term `F(V)` is where root 1036 enters: it is at
most `0` at the minimiser and rises from it by at most the ceiling of the second differences
times `t² / 2`. The loops of the far cell are products of conjugates of fine plaquettes; their
distances are read from this sum plaquette by plaquette. The count read from root 961 stays
seven; R2 stays 1 of 4.

## Its strength

`FFE0` to `FFE3` hold for every continuous plaquette function and every continuous positive
kernel. `FFE4` is FROM small-ball data of the group, which `FFE5` supplies for every unitary
carrier. The bound is on the SUM over the fine plaquettes, with the logarithm of the coupling
that the count of the small ball carries; it is not a bound of one plaquette.

## The domain of the theorems

Every compact second countable Hausdorff group; in `FFE4`, `FFE5` every continuous unitary
representation of dimension at least one, every pair of boxes with nonzero sides, every
sharpness, every coupling `β ≥ 0`, every coarse field.
-/

set_option autoImplicit false

namespace Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D

noncomputable section

/-! ## Section 0 (`FFE0`). Three laws -/

/-- **`FFE0` (`continuous_wilsonAction4D_field`).** Wilson's action is a continuous function
    of the field. -/
theorem continuous_wilsonAction4D_field
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous fun U : Link4D N → G ↦ wilsonAction4D s β U := by
  have hw : ∀ U : Link4D N → G, Real.log (wilsonBoltzmann4D s β U) = wilsonAction4D s β U :=
    fun U ↦ by unfold wilsonBoltzmann4D; exact Real.log_exp _
  exact ((continuous_wilsonBoltzmann4D G hs β).log
    fun U ↦ (wilsonBoltzmann4D_pos s β U).ne').congr hw

/-- **`FFE0` (`softFibreMean_add_const`).** The fibre mean of an observable plus a constant is
    the fibre mean plus the constant. -/
theorem softFibreMean_add_const
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ F : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (hF : Continuous F) (c : ℝ) :
    softFibreMean G s β κ (fun U ↦ F U + c) = softFibreMean G s β κ F + c := by
  have hZ : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have hfun : (fun U : Link4D N → G ↦ κ U * (F U + c)) = fun U ↦ κ U * F U + c * κ U := by
    funext U
    ring
  have hc1 : Continuous fun U : Link4D N → G ↦ κ U * F U := hκ.mul hF
  have hc2 : Continuous fun U : Link4D N → G ↦ c * κ U := continuous_const.mul hκ
  change ymExpect4D G s β N (fun U ↦ κ U * (F U + c)) / ymExpect4D G s β N κ =
    ymExpect4D G s β N (fun U ↦ κ U * F U) / ymExpect4D G s β N κ + c
  rw [hfun, ymExpect4D_add G hs β N hc1 hc2, ymExpect4D_const_mul G s β N c κ, add_div,
    mul_div_assoc, div_self hZ.ne', mul_one]

/-- **`FFE0` (`dim_sub_charPlaq_eq_half_sq`).** The deficit of a unitary carrier is half the
    square of the distance of the matrix from the unit. -/
theorem dim_sub_charPlaq_eq_half_sq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    (d : ℝ) - charPlaq G R g = (1 / 2 : ℝ) * frobNorm (R.ρ g - 1) ^ 2 := by
  have h := re_trace_rho_sub_one R g
  have hcp : charPlaq G R g = (Matrix.trace (R.ρ g)).re := rfl
  have htr : (Matrix.trace (R.ρ g - 1)).re = charPlaq G R g - (d : ℝ) := by
    rw [hcp, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
      Complex.natCast_re]
  linarith

/-! ## Section 1 (`FFE1`, `FFE2`). Gibbs' inequality for the fibre -/

/-- **`FFE1` (`softFibreMean_neg_log_le`).** GIBBS' INEQUALITY AGAINST WILSON'S MEASURE: for a
    continuous positive kernel, the fibre mean of minus its logarithm is at most minus the
    logarithm of its Wilson mean. -/
theorem softFibreMean_neg_log_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) :
    softFibreMean G s β κ (fun U ↦ -Real.log (κ U)) ≤
      -Real.log (ymExpect4D G s β N κ) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ymExpect4D G s β N κ := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact ymExpect4D_pos_of_pos hs β hκ hκpos
  rw [← hZdef]
  have hpt : ∀ U : Link4D N → G,
      -Real.log (κ U) ≤ -Real.log Z + (Z * (κ U)⁻¹ - 1) := by
    intro U
    have h := Real.log_le_sub_one_of_pos (mul_pos hZ (inv_pos.mpr (hκpos U)))
    rw [Real.log_mul hZ.ne' (inv_ne_zero (hκpos U).ne'), Real.log_inv] at h
    linarith
  have hlogc : Continuous fun U : Link4D N → G ↦ -Real.log (κ U) :=
    (hκ.log fun U ↦ (hκpos U).ne').neg
  have hrc : Continuous fun U : Link4D N → G ↦ -Real.log Z + (Z * (κ U)⁻¹ - 1) :=
    continuous_const.add
      ((continuous_const.mul (hκ.inv₀ fun U ↦ (hκpos U).ne')).sub continuous_const)
  have h1 := softFibreMean_mono' G hs β hκ hκpos hlogc hrc hpt
  refine h1.trans (le_of_eq ?_)
  have hfun : (fun U : Link4D N → G ↦ κ U * (-Real.log Z + (Z * (κ U)⁻¹ - 1))) =
      fun U ↦ (-Real.log Z - 1) * κ U + Z := by
    funext U
    have hk : κ U * (κ U)⁻¹ = 1 := mul_inv_cancel₀ (hκpos U).ne'
    linear_combination Z * hk
  have hc1 : Continuous fun U : Link4D N → G ↦ (-Real.log Z - 1) * κ U :=
    continuous_const.mul hκ
  have hc2 : Continuous fun _ : Link4D N → G ↦ Z := continuous_const
  have hE : ymExpect4D G s β N (fun U ↦ κ U * (-Real.log Z + (Z * (κ U)⁻¹ - 1))) =
      (-Real.log Z - 1) * Z + Z := by
    rw [hfun, ymExpect4D_add G hs β N hc1 hc2,
      ymExpect4D_const_mul G s β N (-Real.log Z - 1) κ, ymExpect4D_const G hs β N Z,
      ← hZdef]
  change ymExpect4D G s β N (fun U ↦ κ U * (-Real.log Z + (Z * (κ U)⁻¹ - 1))) /
      ymExpect4D G s β N κ = -Real.log Z
  rw [hE, ← hZdef, div_eq_iff hZ.ne']
  ring

/-- **`FFE2` (`softFibreMean_neg_action_sub_log_le`).** GIBBS' INEQUALITY AGAINST THE HAAR
    MEASURE: for a continuous positive kernel, the fibre mean of the whole exponent
    `−S_β − log κ` is at most `−log Z − log E[κ]`. -/
theorem softFibreMean_neg_action_sub_log_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) :
    softFibreMean G s β κ (fun U ↦ -wilsonAction4D s β U - Real.log (κ U)) ≤
      -Real.log (wilsonPartition4D G s β N) - Real.log (ymExpect4D G s β N κ) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ymExpect4D G s β N κ := ⟨_, rfl⟩
  obtain ⟨Zw, hZwdef⟩ : ∃ Zw : ℝ, Zw = wilsonPartition4D G s β N := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact ymExpect4D_pos_of_pos hs β hκ hκpos
  have hZw : 0 < Zw := by
    rw [hZwdef]
    exact wilsonPartition4D_pos G hs β N
  rw [← hZdef, ← hZwdef]
  have hA : 0 < Zw * Z := mul_pos hZw hZ
  have hw : ∀ U : Link4D N → G, 0 < wilsonBoltzmann4D s β U := wilsonBoltzmann4D_pos s β
  have hlogw : ∀ U : Link4D N → G,
      Real.log (wilsonBoltzmann4D s β U) = wilsonAction4D s β U :=
    fun U ↦ by unfold wilsonBoltzmann4D; exact Real.log_exp _
  have hpt : ∀ U : Link4D N → G, -wilsonAction4D s β U - Real.log (κ U) ≤
      -Real.log (Zw * Z) + (Zw * Z * (wilsonBoltzmann4D s β U * κ U)⁻¹ - 1) := by
    intro U
    have hwk : 0 < wilsonBoltzmann4D s β U * κ U := mul_pos (hw U) (hκpos U)
    have h := Real.log_le_sub_one_of_pos (mul_pos hA (inv_pos.mpr hwk))
    rw [Real.log_mul hA.ne' (inv_ne_zero hwk.ne'), Real.log_inv,
      Real.log_mul (hw U).ne' (hκpos U).ne', hlogw U] at h
    linarith
  have hwc : Continuous fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U :=
    continuous_wilsonBoltzmann4D G hs β
  have hlhsc : Continuous fun U : Link4D N → G ↦
      -wilsonAction4D s β U - Real.log (κ U) :=
    (continuous_wilsonAction4D_field G hs β).neg.sub (hκ.log fun U ↦ (hκpos U).ne')
  have hrc : Continuous fun U : Link4D N → G ↦
      -Real.log (Zw * Z) + (Zw * Z * (wilsonBoltzmann4D s β U * κ U)⁻¹ - 1) :=
    continuous_const.add ((continuous_const.mul
      ((hwc.mul hκ).inv₀ fun U ↦ (mul_pos (hw U) (hκpos U)).ne')).sub continuous_const)
  have h1 := softFibreMean_mono' G hs β hκ hκpos hlhsc hrc hpt
  refine h1.trans (le_of_eq ?_)
  have hwinv : ymExpect4D G s β N (fun U ↦ (wilsonBoltzmann4D s β U)⁻¹) = Zw⁻¹ := by
    have hfun1 : (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U * (wilsonBoltzmann4D s β U)⁻¹) = fun _ ↦ (1 : ℝ) := by
      funext U
      exact mul_inv_cancel₀ (hw U).ne'
    change (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (wilsonBoltzmann4D s β U)⁻¹
      ∂(linkHaar4D G N)) / wilsonPartition4D G s β N = Zw⁻¹
    rw [hfun1, integral_const, probReal_univ, one_smul, one_div, ← hZwdef]
  have hfun : (fun U : Link4D N → G ↦
        κ U * (-Real.log (Zw * Z) + (Zw * Z * (wilsonBoltzmann4D s β U * κ U)⁻¹ - 1))) =
      fun U ↦ (-Real.log (Zw * Z) - 1) * κ U + Zw * Z * (wilsonBoltzmann4D s β U)⁻¹ := by
    funext U
    have hk : κ U * (κ U)⁻¹ = 1 := mul_inv_cancel₀ (hκpos U).ne'
    rw [mul_inv]
    linear_combination (Zw * Z * (wilsonBoltzmann4D s β U)⁻¹) * hk
  have hc1 : Continuous fun U : Link4D N → G ↦ (-Real.log (Zw * Z) - 1) * κ U :=
    continuous_const.mul hκ
  have hc2 : Continuous fun U : Link4D N → G ↦ Zw * Z * (wilsonBoltzmann4D s β U)⁻¹ :=
    continuous_const.mul (hwc.inv₀ fun U ↦ (hw U).ne')
  have hzz : Zw * Z * Zw⁻¹ = Z := by
    rw [mul_comm Zw Z, mul_assoc, mul_inv_cancel₀ hZw.ne', mul_one]
  have hE : ymExpect4D G s β N (fun U ↦
        κ U * (-Real.log (Zw * Z) + (Zw * Z * (wilsonBoltzmann4D s β U * κ U)⁻¹ - 1))) =
      (-Real.log (Zw * Z) - 1) * Z + Z := by
    rw [hfun, ymExpect4D_add G hs β N hc1 hc2,
      ymExpect4D_const_mul G s β N (-Real.log (Zw * Z) - 1) κ,
      ymExpect4D_const_mul G s β N (Zw * Z) (fun U ↦ (wilsonBoltzmann4D s β U)⁻¹), hwinv,
      ← hZdef, hzz]
  change ymExpect4D G s β N (fun U ↦
      κ U * (-Real.log (Zw * Z) + (Zw * Z * (wilsonBoltzmann4D s β U * κ U)⁻¹ - 1))) /
      ymExpect4D G s β N κ = -Real.log Zw - Real.log Z
  rw [hE, ← hZdef, div_eq_iff hZ.ne', Real.log_mul hZw.ne' hZ.ne']
  ring

/-! ## Section 2 (`FFE3`). A kernel bounded above -/

/-- **`FFE3` (`softFibreMean_neg_action_le_of_kernel_le`).** For a continuous positive kernel
    bounded above by `B`, the fibre mean of minus Wilson's action is at most
    `log B − log Z − log E[κ]`. -/
theorem softFibreMean_neg_action_le_of_kernel_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) {B : ℝ}
    (hB : ∀ U, κ U ≤ B) :
    softFibreMean G s β κ (fun U ↦ -wilsonAction4D s β U) ≤
      Real.log B - Real.log (wilsonPartition4D G s β N) -
        Real.log (ymExpect4D G s β N κ) := by
  have hac := continuous_wilsonAction4D_field G (N := N) hs β
  have hlhsc : Continuous fun U : Link4D N → G ↦
      -wilsonAction4D s β U - Real.log (κ U) :=
    hac.neg.sub (hκ.log fun U ↦ (hκpos U).ne')
  have hpt : ∀ U : Link4D N → G, -wilsonAction4D s β U ≤
      (-wilsonAction4D s β U - Real.log (κ U)) + Real.log B := by
    intro U
    have h := Real.log_le_log (hκpos U) (hB U)
    linarith
  have hnegc : Continuous fun U : Link4D N → G ↦ -wilsonAction4D s β U := hac.neg
  have hsumc : Continuous fun U : Link4D N → G ↦
      (-wilsonAction4D s β U - Real.log (κ U)) + Real.log B :=
    hlhsc.add continuous_const
  have h1 := softFibreMean_mono' G hs β hκ hκpos hnegc hsumc hpt
  rw [softFibreMean_add_const G hs β hκ hκpos hlhsc] at h1
  have h2 := softFibreMean_neg_action_sub_log_le G hs β hκ hκpos
  linarith

/-! ## Section 3 (`FFE4`, `FFE5`). The stapled kernel at any coarse field -/

/-- **`FFE4` (`stapledBlockKer_le_linkKerSup_pow`).** The stapled block kernel is at most the
    bound of its link kernel to the number of the coarse links. -/
theorem stapledBlockKer_le_linkKerSup_pow
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hd : 1 ≤ d) {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2))) ^
        Fintype.card (Link4D Nc) := by
  have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Link4D Nc)))
    (f := fun ℓ : Link4D Nc ↦ stapledLinkKer G (charPlaq G R) a U ℓ (V ℓ))
    (g := fun _ ↦ Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2)))
    (fun ℓ _ ↦ (stapledLinkKer_pos G (continuous_charPlaq G R) a U ℓ (V ℓ)).le)
    (fun ℓ _ ↦ stapledLinkKer_le_poly_const G R hd a U ℓ (V ℓ))
  rw [Finset.prod_const, Finset.card_univ] at h
  exact h

/-- **`FFE4` (`stapled_fibreMean_deficit_le`).** THE FIBRE MEAN OF WILSON'S DEFICIT AT ANY
    COARSE FIELD, FROM SMALL-BALL DATA: if the character is at least `m` on the plaquettes of
    an open set `W` of positive Haar mass, then at every coupling `β ≥ 0` and every coarse
    field `V` the fibre mean of `β Σ_p (m − χ(U_p))` is at most
    `#links_f (−log Haar(W)) + #links_c log K + F(V)`. -/
theorem stapled_fibreMean_deficit_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hd : 1 ≤ d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) {W : Set G} (hW : IsOpen W) {m : ℝ}
    (hm : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, ∀ w ∈ W, m ≤ charPlaq G R (x * y * z⁻¹ * w⁻¹))
    (hWpos : 0 < ((probHaar G) W).toReal) (V : Link4D Nc → G) :
    softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦ β * ∑ p : Plaquette4D Nf, (m - charPlaq G R (plaquetteHolonomy4D U p))) ≤
      (Fintype.card (Link4D Nf) : ℝ) * -Real.log ((probHaar G) W).toReal +
        (Fintype.card (Link4D Nc) : ℝ) *
          Real.log (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) := by
  have hs := continuous_charPlaq G R
  obtain ⟨κ, hκdef⟩ : ∃ κ : (Link4D Nf → G) → ℝ,
      κ = fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V := ⟨_, rfl⟩
  have hκ : Continuous κ := by
    rw [hκdef]
    exact continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U, 0 < κ U := fun U ↦ by
    rw [hκdef]
    exact stapledBlockKer_pos G hs a U V
  have hκB : ∀ U, κ U ≤ (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2))) ^
      Fintype.card (Link4D Nc) := fun U ↦ by
    rw [hκdef]
    exact stapledBlockKer_le_linkKerSup_pow G R hd a U V
  have hobs : (fun U : Link4D Nf → G ↦
        β * ∑ p : Plaquette4D Nf, (m - charPlaq G R (plaquetteHolonomy4D U p))) =
      fun U ↦ -wilsonAction4D (charPlaq G R) β U +
        β * (m * (Fintype.card (Plaquette4D Nf) : ℝ)) := by
    funext U
    unfold wilsonAction4D
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h3 := softFibreMean_neg_action_le_of_kernel_le G hs β hκ hκpos hκB
  rw [Real.log_pow] at h3
  have hsb := wilsonPartition4D_ge_smallBall hs hW hm hβ Nf
  have hsbpos : 0 < ((probHaar G) W).toReal ^ Fintype.card (Link4D Nf) *
      Real.exp (β * (m * (Fintype.card (Plaquette4D Nf) : ℝ))) :=
    mul_pos (pow_pos hWpos _) (Real.exp_pos _)
  have hlogsb := Real.log_le_log hsbpos hsb
  rw [Real.log_mul (pow_pos hWpos _).ne' (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at hlogsb
  have hnegc : Continuous fun U : Link4D Nf → G ↦ -wilsonAction4D (charPlaq G R) β U :=
    (continuous_wilsonAction4D_field G hs β).neg
  rw [← hκdef, hobs, softFibreMean_add_const G hs β hκ hκpos hnegc]
  linarith

/-- **`FFE5` (`stapled_fibreMean_deficit_le_carrier`).** THE FIBRE MEAN OF WILSON'S DEFICIT AT
    ANY COARSE FIELD, WITH THE COUNT OF THE CARRIER: for a natural `M ≥ 1` and `ε` with
    `4 d² < ε M²`, at every coupling `β ≥ 0` and every coarse field `V` the fibre mean of
    `β Σ_p (d − χ(U_p))` is at most
    `β 16 ε #plaquettes_f + #links_f 2 d² log M + #links_c log K + F(V)`. -/
theorem stapled_fibreMean_deficit_le_carrier
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hd : 1 ≤ d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (hM : 0 < M) {ε : ℝ}
    (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2) (V : Link4D Nc → G) :
    softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦ β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) ≤
      β * (16 * ε * (Fintype.card (Plaquette4D Nf) : ℝ)) +
        (Fintype.card (Link4D Nf) : ℝ) * (((d * (d * 2) : ℕ) : ℝ) * Real.log (M : ℝ)) +
        (Fintype.card (Link4D Nc) : ℝ) *
          Real.log (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) := by
  have hs := continuous_charPlaq G R
  have hWopen : IsOpen {g : G | (d : ℝ) - charPlaq G R g < ε} :=
    isOpen_lt (continuous_const.sub hs) continuous_const
  have hmass := carrier_ball_mass_ge R hM hMε
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpowpos : (0 : ℝ) < (M : ℝ) ^ (d * (d * 2)) := pow_pos hMr _
  have hWpos : 0 < ((probHaar G) {g : G | (d : ℝ) - charPlaq G R g < ε}).toReal :=
    lt_of_lt_of_le (inv_pos.mpr hpowpos) hmass
  have h4 := stapled_fibreMean_deficit_le G R hd (Nc := Nc) (Nf := Nf) a hβ hWopen
    (m := (d : ℝ) - 16 * ε)
    (fun x hx y hy z hz w hw ↦ carrier_plaquette_floor R hx hy hz hw) hWpos V
  have hlogmass := Real.log_le_log (inv_pos.mpr hpowpos) hmass
  rw [Real.log_inv, Real.log_pow] at hlogmass
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hobs : (fun U : Link4D Nf → G ↦ β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) =
      fun U ↦ β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - 16 * ε - charPlaq G R (plaquetteHolonomy4D U p)) +
        β * (16 * ε * (Fintype.card (Plaquette4D Nf) : ℝ)) := by
    funext U
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hFc : Continuous fun U : Link4D Nf → G ↦ β * ∑ p : Plaquette4D Nf,
      ((d : ℝ) - 16 * ε - charPlaq G R (plaquetteHolonomy4D U p)) :=
    continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
  rw [hobs, softFibreMean_add_const G hs β hκ hκpos hFc]
  have hcard : (0 : ℝ) ≤ (Fintype.card (Link4D Nf) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left
    (show -Real.log ((probHaar G) {g : G | (d : ℝ) - charPlaq G R g < ε}).toReal ≤
      ((d * (d * 2) : ℕ) : ℝ) * Real.log (M : ℝ) by linarith) hcard
  linarith

/-- **`FFE5` (`exists_isMin_stapled_fibreMean_deficit_le_carrier`).** AT A GLOBAL MINIMISER OF
    THE INTEGRATED SLICE the term of the coarse field is at most `0`: there is a coarse field
    `V₀` at which, for every natural `M ≥ 1` and `ε` with `4 d² < ε M²`, the fibre mean of
    `β Σ_p (d − χ(U_p))` is at most
    `β 16 ε #plaquettes_f + #links_f 2 d² log M + #links_c log K`. -/
theorem exists_isMin_stapled_fibreMean_deficit_le_carrier
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hd : 1 ≤ d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ V₀ : Link4D Nc → G, ∀ (M : ℕ) (ε : ℝ), 0 < M →
      4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2 →
      softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V₀)
          (fun U ↦ β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))) ≤
        β * (16 * ε * (Fintype.card (Plaquette4D Nf) : ℝ)) +
          (Fintype.card (Link4D Nf) : ℝ) * (((d * (d * 2) : ℕ) : ℝ) * Real.log (M : ℝ)) +
          (Fintype.card (Link4D Nc) : ℝ) *
            Real.log (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2))) := by
  obtain ⟨V₀, hV₀⟩ := exists_isMin_stapled_integratedSlice G (Nc := Nc) (Nf := Nf)
    (continuous_charPlaq G R) a β
  refine ⟨V₀, fun M ε hM hMε ↦ ?_⟩
  have h0 := stapled_integratedSlice_isMin_nonpos G (continuous_charPlaq G R) a β hV₀
  have h5 := stapled_fibreMean_deficit_le_carrier G R hd (Nc := Nc) (Nf := Nf) a hβ hM hMε V₀
  linarith

end

end Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
