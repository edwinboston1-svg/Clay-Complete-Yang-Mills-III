/-
  Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
  Two tools for the lifts that move the links inside the cells. The kernel's bracket to the
  second order holds along ANY pair of moved fine fields and ANY pair of coarse right
  factors, and with it the second difference of the integrated slice along any two moves that
  preserve the Haar measure. The second difference of a product of unitary matrices obeys a
  product rule, so the second difference of the character along any word (a plaquette, a
  wire) is bounded block by block.
-/
import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
import Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

set_option linter.style.header false

/-!
# The kernel's bracket along any pair of moves, and the calculus of unitary words

## What it binds

The stapled link action `stapledLinkAct`, its normaliser, the link and block kernels; the
pairing of two weighted integrals of exponentials (root 1015, `integral_mul_exp_pair_le`);
the second difference of a free energy along two moves that preserve the Haar measure (root
998); Wilson's action, Wilson's expectation `ymExpect4D` and the fibre mean `softFibreMean`;
the character `charPlaq` of a unitary representation and the Frobenius norm with the laws of
root 1016.

## What it proves

* `APM1` (`stapledLinkKer_pairBracket_le`, `stapledBlockKer_pairBracket_le`). THE KERNEL'S
  BRACKET ALONG ANY PAIR: for fine fields `U`, `Up`, `Um` and coarse right factors `wp`, `wm`,
  FROM a bound `ε₁` of `Act(Up, v wp) − Act(U, v)` and a bound `ε₂` of the sum of that change
  and of `Act(Um, v wm) − Act(U, v)`, at every `v`: the bracket
  `2 log ker(U, v) − log ker(Up, v wp) − log ker(Um, v wm)` is at most `2 ε₂ + ε₁²`; for the
  block kernel at the coarse fields `V`, `V Wp`, `V Wm` at most `Σ (2 ε₂ ℓ + (ε₁ ℓ)²)`.
* `APM2` (`stapled_integratedSlice_secondDifference_le_of_pairOfMoves`). THE SECOND DIFFERENCE
  ALONG ANY TWO MOVES: for continuous moves `Tp`, `Tm` of the fine field that preserve the
  Haar measure and coarse fields `V`, `Wp`, `Wm`, FROM continuous bounds `ε₁ ℓ U`, `ε₂ ℓ U` of
  the two changes of the link actions: `F(V Wp) + F(V Wm) − 2 F(V)` is at most the fibre mean
  at `V` of `2 A U − A (Tp U) − A (Tm U)` plus `Σ_ℓ (2 ε₂ ℓ U + (ε₁ ℓ U)²)`.
* `UW1` (`frobNorm_rho_mul_sub_le`, `frobNorm_rho_mul_pair_le`). THE PRODUCT RULE: for group
  elements, with `e(x, x₀) = ‖ρ(x) − ρ(x₀)‖` and
  `D(xp, x₀, xm) = ‖ρ(xp) + ρ(xm) − 2 ρ(x₀)‖`: `e(x y, x₀ y₀) ≤ e(x, x₀) + e(y, y₀)` and
  `D(xp yp, x₀ y₀, xm ym) ≤ D(xp, x₀, xm) + D(yp, y₀, ym) + e(xp, x₀) e(yp, y₀) +
  e(xm, x₀) e(ym, y₀)`.
* `UW2` (`frobNorm_rho_inv_sub_one`, `frobNorm_rho_add_inv_sub_two_le`,
  `frobNorm_rho_mul_right_sub`, `frobNorm_rho_mul_right_pair_le`). THE ELEMENTARY BLOCK:
  `‖ρ(w⁻¹) − 1‖ = ‖ρ(w) − 1‖`; `‖ρ(w) + ρ(w⁻¹) − 2‖ ≤ ‖ρ(w) − 1‖²`;
  a link `u` multiplied on the right by `w` has `e = ‖ρ(w) − 1‖`, and with `w⁻¹` on the other
  side `D ≤ ‖ρ(w) − 1‖²`.
* `UW3` (`abs_charPlaq_pair_sub_le_frobNorm`). The second difference of the character is at
  most the norm of the unit matrix times `D`.

### The move of the smooth lift, with its two bounds (added 2026-12-09)

* `UW4` (`PairClose`, `pairClose_refl`, `pairClose_mono`, `pairClose_mul_right`,
  `pairClose_mul`, `pairClose_inv`, `pairClose_charPlaq`, `abs_charPlaq_sub_le_frobNorm`). THE
  PAIRED DISTANCE: `xp`, `xm` each within `t` of `x₀` and `D(xp, x₀, xm) ≤ t²`. It adds under
  products, is kept by inverses, and is `‖ρ(w) − 1‖` for a link with the right factors `w`,
  `w⁻¹`; the character then moves by at most `‖1‖ t` and its second difference by `‖1‖ t²`.
* `RM1` (`pairClose_condStepHol`, `fwdTurnDist`, `pairClose_fwdTransPath`, `pathTurnDist`,
  `pairClose_stapledPathHolonomy`, `pairClose_stapledWord`). Under the right moves of the fine
  field by ANY FIXED field `S` and by `S⁻¹`, a stapled path is at the paired distance
  `pathTurnDist`: the sum of `‖ρ(S e) − 1‖` over the ten links the path may read.
* `RM2` (`stapledLinkAct_rightMove_sub_abs_le`, `stapledLinkAct_rightMove_pair_abs_le`). THE TWO
  BOUNDS of the kernel's action under such a move with the coarse right factors `w`, `w⁻¹`:
  `ε₁ = (|a| / 192) Σ ‖1‖ (pathTurnDist + ‖ρ(w) − 1‖)` and
  `ε₂ = (|a| / 192) Σ ‖1‖ (pathTurnDist + ‖ρ(w) − 1‖)²`.
* `RM3` (`stapled_integratedSlice_secondDifference_le_of_rightMove`). `APM2` at these moves and
  bounds: the second difference of the integrated slice along `W` is at most the fibre mean of
  Wilson's second difference under the two moves plus `Σ_ℓ (2 ε₂ + ε₁²)`.
* `SLM` (`smoothLiftMove`, `continuous_smoothLiftMove`,
  `measurePreserving_smoothLiftMove_linkHaar4D`,
  `stapled_integratedSlice_secondDifference_le_of_smoothLift`). THE MOVE ITSELF: the right move
  by the curved trilinear smooth field of a coarse chart field (root 929); it is continuous,
  preserves the Haar measure of the fine links, and `RM3` holds for it.

### The second difference from the first difference (added 2026-12-10)

* `UW5` (`re_trace_rho_sub_one`, `frobNorm_rho_mul_inv_sub_one`,
  `pairClose_charPlaq_sq_firstDifference`). THE SECOND DIFFERENCE OF THE CHARACTER IS THE
  SQUARE OF ITS FIRST DIFFERENCE, UP TO THE DISTANCE OF THE MIDDLE WORD FROM THE UNIT: for
  three words at the paired distance `t`, with `D = ‖ρ(xp) − ρ(x₀)‖`,
  `|χ(xp) + χ(xm) − 2 χ(x₀)| ≤ ‖1‖ D² + 2 t⁴ + 2 t² (‖ρ(x₀) − 1‖ + D)`.
  With `a = xp x₀⁻¹`, `b = xm x₀⁻¹`: the second difference is the trace of
  `(ρ(a) + ρ(a)⁻¹ − 2) ρ(x₀)`, at most `‖1‖ D²`, plus the trace of `ρ(a b) − 1` against
  `ρ(x₀ a⁻¹)`; `a b` is within `2 t²` of the unit, the trace of `ρ(a b) − 1` is minus half the
  square of that distance, and `ρ(x₀ a⁻¹)` is within `‖ρ(x₀) − 1‖ + D` of the unit.
* `RM4` (`plaqTurnDist`, `pairClose_plaquetteHolonomy4D_rightMove`, `rightMovePlaqTerm`,
  `wilsonAction4D_rightMove_secondDifference_le`, `continuous_rightMovePlaqTerm`,
  `stapled_integratedSlice_secondDifference_le_of_rightMove_firstDifferences`). WILSON'S HALF
  UNDER A RIGHT MOVE BY ANY FIXED FIELD: a fine plaquette of `U S`, `U`, `U S⁻¹` is three words
  at the paired distance `T_p`, the sum of `‖ρ(S e) − 1‖` over its four links; by `UW5` the
  second difference of Wilson's action is at most the sum over the plaquettes of
  `|β| (‖1‖ D_p² + 2 T_p⁴ + 2 T_p² (‖ρ(p(U)) − 1‖ + D_p))`, `D_p` the first difference of the
  plaquette under the move. With `RM3`: the second difference of the integrated slice with
  no second difference of Wilson's action left on the right side.

## How it meets the other roots

Roots 1014 to 1016 hold the upper side of part (d1) along the transported move, whose turn
sits on the exit links. The lift with the constant 1 is on file as a field (root 929,
`curvedTrilinearSmoothField4D`: its fine Wilson energy is at most `(1 + θ)²` times the coarse
energy plus a fourth-order remainder); a move built from it multiplies links inside the
cells, so its kernel bracket is not of the commutator form. `APM1` and `APM2` are root 1015's
pairing with the move left free; `UW1` to `UW3` bound the second difference of Wilson's action
and of the wires under any paired right or left factors, block by block. This is the tool
half of act (3) of the list under root 1004's entry in the plan of the seven statements (Task
B1) and of act (2d). The count read from root 961 stays seven.

## Its strength

`APM1` and `APM2` take the bounds `ε₁`, `ε₂` as hypotheses. `UW1` to
`UW3` are matrix identities and norm inequalities with no hypothesis beyond a unitary
representation; they bound a second difference by squares and products of first differences
and do not read which second-order terms cancel in a curl. `RM1` to `RM3` and `SLM` build the
move and its two bounds with no hypothesis beyond a continuous unitary representation: the
kernel's term is of the second order in the sum of the distances from the unit of the moving
field along a stapled path and of the coarse turn. That sum is taken link by link; a stapled
path whose turns cancel (a move that is a gauge move along the path) is charged in full, so
the bound does not show the kernel's invariance under the lift. Wilson's second difference
under the two moves stays inside the fibre mean, read as it is.

`UW5` and `RM4` read Wilson's half through the FIRST differences of the fine plaquettes: for a
move whose turns cancel around a plaquette (a smooth lift of a coarse mode, where the first
difference of a fine plaquette is its share of the curl of the mode) the leading term
`‖1‖ D_p²` is the square of that share, and the sizes `T_p` of the turns enter at the fourth
order or times the distance of the plaquette of the fine field from the unit. No statement
bounds that distance under the fibre law, and the kernel's half of `RM3` is still taken link
by link.

## The domain of the theorems

`APM1`, `APM2` for every compact second countable Hausdorff group with its Haar probability,
every continuous `s`, every sharpness and every coupling, on every doubled four-dimensional
torus; `UW1` to `UW3` for every group with a unitary representation in every dimension.
-/

set_option autoImplicit false

namespace Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

noncomputable section

/-! ## Section 1 (`APM1`). The kernel's bracket along any pair -/

/-- **`APM1` (`stapledLinkKer_pairBracket_le`).** THE BRACKET OF ONE LINK KERNEL ALONG ANY PAIR:
    FROM a bound `ε₁` of the change of the action from `(U, v)` to `(Up, v wp)` and a bound `ε₂`
    of the sum of that change and of the change to `(Um, v wm)`, at every `v`, the bracket of
    the link kernel is at most `2 ε₂ + ε₁²`. -/
theorem stapledLinkKer_pairBracket_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U Up Um : Link4D Nf → G) (ℓ : Link4D Nc) (wp wm : G) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁)
    (h1 : ∀ v : G, |stapledLinkAct s a Up ℓ (v * wp) - stapledLinkAct s a U ℓ v| ≤ ε₁)
    (h2 : ∀ v : G, |(stapledLinkAct s a Up ℓ (v * wp) - stapledLinkAct s a U ℓ v) +
      (stapledLinkAct s a Um ℓ (v * wm) - stapledLinkAct s a U ℓ v)| ≤ ε₂) (v : G) :
    2 * Real.log (stapledLinkKer G s a U ℓ v) -
        Real.log (stapledLinkKer G s a Up ℓ (v * wp)) -
        Real.log (stapledLinkKer G s a Um ℓ (v * wm)) ≤ 2 * ε₂ + ε₁ ^ 2 := by
  have hN := stapledLinkNorm_pos G hs a U ℓ
  have hNp := stapledLinkNorm_pos G hs a Up ℓ
  have hNm := stapledLinkNorm_pos G hs a Um ℓ
  have hcA : Continuous fun v : G ↦ stapledLinkAct s a U ℓ v := by
    have h := continuous_stapledLinkAct_mul_right hs a U ℓ (1 : G)
    simp only [mul_one] at h
    exact h
  have hcAp := continuous_stapledLinkAct_mul_right hs a Up ℓ wp
  have hcAm := continuous_stapledLinkAct_mul_right hs a Um ℓ wm
  have hsplit : ∀ x y : ℝ, Real.exp y = Real.exp x * Real.exp (y - x) := fun x y ↦ by
    rw [← Real.exp_add]
    congr 1
    ring
  have hNpeq : stapledLinkNorm G s a Up ℓ =
      ∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) *
        Real.exp (stapledLinkAct s a Up ℓ (v * wp) - stapledLinkAct s a U ℓ v)
          ∂(probHaar G) := by
    have h := (integral_mul_right_eq_self (μ := probHaar G)
      (fun v : G ↦ Real.exp (stapledLinkAct s a Up ℓ v)) wp).symm
    refine h.trans (congrArg (fun f : G → ℝ ↦ ∫ v : G, f v ∂(probHaar G))
      (funext fun v ↦ ?_))
    exact hsplit _ _
  have hNmeq : stapledLinkNorm G s a Um ℓ =
      ∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) *
        Real.exp (stapledLinkAct s a Um ℓ (v * wm) - stapledLinkAct s a U ℓ v)
          ∂(probHaar G) := by
    have h := (integral_mul_right_eq_self (μ := probHaar G)
      (fun v : G ↦ Real.exp (stapledLinkAct s a Um ℓ v)) wm).symm
    refine h.trans (congrArg (fun f : G → ℝ ↦ ∫ v : G, f v ∂(probHaar G))
      (funext fun v ↦ ?_))
    exact hsplit _ _
  have hNeq : stapledLinkNorm G s a U ℓ =
      ∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) ∂(probHaar G) := rfl
  have hpair := integral_mul_exp_pair_le G
    (w := fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v))
    (dp := fun v : G ↦ stapledLinkAct s a Up ℓ (v * wp) - stapledLinkAct s a U ℓ v)
    (dm := fun v : G ↦ stapledLinkAct s a Um ℓ (v * wm) - stapledLinkAct s a U ℓ v)
    (Real.continuous_exp.comp hcA) (fun v ↦ Real.exp_pos _) (hcAp.sub hcA) (hcAm.sub hcA)
    hε₁ h1 h2
  have hprod : stapledLinkNorm G s a Up ℓ * stapledLinkNorm G s a Um ℓ ≤
      Real.exp (ε₂ + ε₁ ^ 2) *
        (stapledLinkNorm G s a U ℓ * stapledLinkNorm G s a U ℓ) := by
    rw [hNpeq, hNmeq, hNeq]
    exact hpair
  have hlog := Real.log_le_log (mul_pos hNp hNm) hprod
  rw [Real.log_mul hNp.ne' hNm.ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos hN hN).ne', Real.log_exp,
    Real.log_mul hN.ne' hN.ne'] at hlog
  have hv := abs_le.mp (h2 v)
  unfold stapledLinkKer
  rw [Real.log_div (Real.exp_pos _).ne' hN.ne', Real.log_div (Real.exp_pos _).ne' hNp.ne',
    Real.log_div (Real.exp_pos _).ne' hNm.ne', Real.log_exp, Real.log_exp, Real.log_exp]
  linarith [hv.1]

/-- **`APM1` (`stapledBlockKer_pairBracket_le`).** THE KERNEL'S BRACKET ALONG ANY PAIR: for the
    block kernel at the coarse fields `V`, `V Wp`, `V Wm` and the fine fields `U`, `Up`, `Um`,
    FROM the bounds `ε₁ ℓ`, `ε₂ ℓ` at every coarse link and every `v`, the bracket is at most
    `Σ (2 ε₂ ℓ + (ε₁ ℓ)²)`. -/
theorem stapledBlockKer_pairBracket_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U Up Um : Link4D Nf → G)
    (V Wp Wm : Link4D Nc → G) {ε₁ ε₂ : Link4D Nc → ℝ} (hε₁ : ∀ ℓ, 0 ≤ ε₁ ℓ)
    (h1 : ∀ (ℓ : Link4D Nc) (v : G),
      |stapledLinkAct s a Up ℓ (v * Wp ℓ) - stapledLinkAct s a U ℓ v| ≤ ε₁ ℓ)
    (h2 : ∀ (ℓ : Link4D Nc) (v : G),
      |(stapledLinkAct s a Up ℓ (v * Wp ℓ) - stapledLinkAct s a U ℓ v) +
        (stapledLinkAct s a Um ℓ (v * Wm ℓ) - stapledLinkAct s a U ℓ v)| ≤ ε₂ ℓ) :
    2 * Real.log (stapledBlockKer G s a U V) -
        Real.log (stapledBlockKer G s a Up (V * Wp)) -
        Real.log (stapledBlockKer G s a Um (V * Wm)) ≤
      ∑ ℓ : Link4D Nc, (2 * ε₂ ℓ + ε₁ ℓ ^ 2) := by
  rw [log_stapledBlockKer_eq_sum G hs a U V, log_stapledBlockKer_eq_sum G hs a Up (V * Wp),
    log_stapledBlockKer_eq_sum G hs a Um (V * Wm), Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  exact stapledLinkKer_pairBracket_le G hs a U Up Um ℓ (Wp ℓ) (Wm ℓ) (hε₁ ℓ) (h1 ℓ) (h2 ℓ)
    (V ℓ)

/-! ## Section 2 (`APM2`). The second difference along any two moves -/

/-- **`APM2` (`stapled_integratedSlice_secondDifference_le_of_pairOfMoves`).** THE SECOND
    DIFFERENCE OF THE INTEGRATED SLICE ALONG ANY TWO MOVES THAT PRESERVE THE HAAR MEASURE: FROM
    continuous bounds `ε₁ ℓ U`, `ε₂ ℓ U` of the changes of the link actions under the two moves,
    the second difference between the coarse fields `V Wp`, `V Wm` and `V` is at most the fibre
    mean at `V` of the second difference of Wilson's action along the moves plus
    `Σ_ℓ (2 ε₂ ℓ U + (ε₁ ℓ U)²)`. -/
theorem stapled_integratedSlice_secondDifference_le_of_pairOfMoves (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {Tp Tm : (Link4D Nf → G) → (Link4D Nf → G)} (hTpc : Continuous Tp)
    (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (linkHaar4D G Nf) (linkHaar4D G Nf))
    (hTm : MeasurePreserving Tm (linkHaar4D G Nf) (linkHaar4D G Nf))
    (V Wp Wm : Link4D Nc → G) {ε₁ ε₂ : Link4D Nc → (Link4D Nf → G) → ℝ}
    (hε₁c : ∀ ℓ, Continuous (ε₁ ℓ)) (hε₂c : ∀ ℓ, Continuous (ε₂ ℓ))
    (hε₁ : ∀ ℓ U, 0 ≤ ε₁ ℓ U)
    (h1 : ∀ (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G),
      |stapledLinkAct s a (Tp U) ℓ (v * Wp ℓ) - stapledLinkAct s a U ℓ v| ≤ ε₁ ℓ U)
    (h2 : ∀ (ℓ : Link4D Nc) (U : Link4D Nf → G) (v : G),
      |(stapledLinkAct s a (Tp U) ℓ (v * Wp ℓ) - stapledLinkAct s a U ℓ v) +
        (stapledLinkAct s a (Tm U) ℓ (v * Wm ℓ) - stapledLinkAct s a U ℓ v)| ≤ ε₂ ℓ U) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * Wp))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * Wm))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦
          (2 * wilsonAction4D s β U - wilsonAction4D s β (Tp U) -
            wilsonAction4D s β (Tm U)) +
          ∑ ℓ : Link4D Nc, (2 * ε₂ ℓ U + ε₁ ℓ U ^ 2)) := by
  have hcK : ∀ Y : Link4D Nc → G,
      Continuous fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y ↦ continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Y
  have hp : ∀ (Y : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Y :=
    fun Y U ↦ stapledBlockKer_pos G hs a U Y
  have hw : ∀ Y : Link4D Nf → G, wilsonBoltzmann4D s β Y ≠ 0 :=
    fun Y ↦ (wilsonBoltzmann4D_pos s β Y).ne'
  have hlog : ∀ Y : Link4D Nf → G,
      Real.log (wilsonBoltzmann4D s β Y) = wilsonAction4D s β Y := fun Y ↦ by
    unfold wilsonBoltzmann4D
    exact Real.log_exp _
  have hcA : Continuous fun U : Link4D Nf → G ↦ wilsonAction4D s β U := by
    have h := (continuous_wilsonBoltzmann4D G (N := Nf) hs β).log
      (fun U ↦ (wilsonBoltzmann4D_pos s β U).ne')
    have he : (fun U : Link4D Nf → G ↦ Real.log (wilsonBoltzmann4D s β U)) =
        fun U ↦ wilsonAction4D s β U := funext hlog
    rw [he] at h
    exact h
  have hcWil : Continuous fun U : Link4D Nf → G ↦
      2 * wilsonAction4D s β U - wilsonAction4D s β (Tp U) - wilsonAction4D s β (Tm U) :=
    ((continuous_const.mul hcA).sub (hcA.comp hTpc)).sub (hcA.comp hTmc)
  have hcKer : Continuous fun U : Link4D Nf → G ↦
      2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (Tp U) (V * Wp)) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (Tm U) (V * Wm)) :=
    ((continuous_const.mul ((hcK V).log fun U ↦ (hp V U).ne')).sub
      (((hcK (V * Wp)).comp hTpc).log fun U ↦ (hp (V * Wp) _).ne')).sub
      (((hcK (V * Wm)).comp hTmc).log fun U ↦ (hp (V * Wm) _).ne')
  have hcEps : Continuous fun U : Link4D Nf → G ↦
      ∑ ℓ : Link4D Nc, (2 * ε₂ ℓ U + ε₁ ℓ U ^ 2) :=
    continuous_finsetSum _ fun ℓ _ ↦
      (continuous_const.mul (hε₂c ℓ)).add ((hε₁c ℓ).pow 2)
  have h := neg_log_ymExpect4D_secondDifference_le_of_lift hs β
    (hcK (V * Wp)) (hcK (V * Wm)) (hcK V) (hp (V * Wp)) (hp (V * Wm)) (hp V)
    (Tp := Tp) (Tm := Tm) hTpc hTmc hTp hTm
  have hpt : ∀ U : Link4D Nf → G,
      -Real.log (wilsonBoltzmann4D s β (Tp U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (Tp U) (V * Wp)) +
        -Real.log (wilsonBoltzmann4D s β (Tm U) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (Tm U) (V * Wm)) -
          2 * -Real.log (wilsonBoltzmann4D s β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
        (2 * wilsonAction4D s β U - wilsonAction4D s β (Tp U) -
            wilsonAction4D s β (Tm U)) +
          (2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
            Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (Tp U) (V * Wp)) -
            Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (Tm U) (V * Wm))) := by
    intro U
    rw [Real.log_mul (hw (Tp U)) (hp (V * Wp) (Tp U)).ne',
      Real.log_mul (hw (Tm U)) (hp (V * Wm) (Tm U)).ne',
      Real.log_mul (hw U) (hp V U).ne', hlog (Tp U), hlog (Tm U), hlog U]
    ring
  refine (h.trans_eq (congrArg
    (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))
    (funext hpt))).trans ?_
  refine softFibreMean_mono' G hs β (hcK V) (hp V) (hcWil.add hcKer) (hcWil.add hcEps)
    fun U ↦ ?_
  have hbr := stapledBlockKer_pairBracket_le G hs a U (Tp U) (Tm U) V Wp Wm
    (ε₁ := fun ℓ ↦ ε₁ ℓ U) (ε₂ := fun ℓ ↦ ε₂ ℓ U) (fun ℓ ↦ hε₁ ℓ U)
    (fun ℓ v ↦ h1 ℓ U v) (fun ℓ v ↦ h2 ℓ U v)
  linarith [hbr]

/-! ## Section 3 (`UW1`). The product rule for unitary words -/

/-- **`UW1` (`frobNorm_rho_mul_sub_le`).** THE FIRST DIFFERENCE OF A PRODUCT is at most the sum
    of the first differences of its two blocks. -/
theorem frobNorm_rho_mul_sub_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x x₀ y y₀ : G) :
    frobNorm (R.ρ (x * y) - R.ρ (x₀ * y₀)) ≤
      frobNorm (R.ρ x - R.ρ x₀) + frobNorm (R.ρ y - R.ρ y₀) := by
  have hid : R.ρ (x * y) - R.ρ (x₀ * y₀) =
      (R.ρ x - R.ρ x₀) * R.ρ y + R.ρ x₀ * (R.ρ y - R.ρ y₀) := by
    rw [R.ρ_mul, R.ρ_mul]
    noncomm_ring
  rw [hid]
  calc frobNorm ((R.ρ x - R.ρ x₀) * R.ρ y + R.ρ x₀ * (R.ρ y - R.ρ y₀))
      ≤ frobNorm ((R.ρ x - R.ρ x₀) * R.ρ y) + frobNorm (R.ρ x₀ * (R.ρ y - R.ρ y₀)) :=
        frobNorm_add_le _ _
    _ = frobNorm (R.ρ x - R.ρ x₀) + frobNorm (R.ρ y - R.ρ y₀) := by
        rw [frobNorm_mul_rho R _ y]
        exact congrArg (frobNorm (R.ρ x - R.ρ x₀) + ·)
          (frobNorm_unitary_mul_left (rhoUnitary R x₀) (R.ρ y - R.ρ y₀))

/-- **`UW1` (`frobNorm_rho_mul_pair_le`).** THE PRODUCT RULE OF THE SECOND DIFFERENCE: the second
    difference of a product of two blocks is at most the sum of the second differences of the
    blocks plus the products of their first differences on each side. -/
theorem frobNorm_rho_mul_pair_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (xp x₀ xm yp y₀ ym : G) :
    frobNorm (R.ρ (xp * yp) + R.ρ (xm * ym) - (R.ρ (x₀ * y₀) + R.ρ (x₀ * y₀))) ≤
      frobNorm (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) +
        frobNorm (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀)) +
        frobNorm (R.ρ xp - R.ρ x₀) * frobNorm (R.ρ yp - R.ρ y₀) +
        frobNorm (R.ρ xm - R.ρ x₀) * frobNorm (R.ρ ym - R.ρ y₀) := by
  have hid : R.ρ (xp * yp) + R.ρ (xm * ym) - (R.ρ (x₀ * y₀) + R.ρ (x₀ * y₀)) =
      (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) * R.ρ y₀ +
        R.ρ x₀ * (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀)) +
        (R.ρ xp - R.ρ x₀) * (R.ρ yp - R.ρ y₀) +
        (R.ρ xm - R.ρ x₀) * (R.ρ ym - R.ρ y₀) := by
    rw [R.ρ_mul, R.ρ_mul, R.ρ_mul]
    noncomm_ring
  rw [hid]
  have t1 := frobNorm_add_le
    ((R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) * R.ρ y₀ +
      R.ρ x₀ * (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀)) +
      (R.ρ xp - R.ρ x₀) * (R.ρ yp - R.ρ y₀))
    ((R.ρ xm - R.ρ x₀) * (R.ρ ym - R.ρ y₀))
  have t2 := frobNorm_add_le
    ((R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) * R.ρ y₀ +
      R.ρ x₀ * (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀)))
    ((R.ρ xp - R.ρ x₀) * (R.ρ yp - R.ρ y₀))
  have t3 := frobNorm_add_le
    ((R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) * R.ρ y₀)
    (R.ρ x₀ * (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀)))
  have u1 : frobNorm ((R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) * R.ρ y₀) =
      frobNorm (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) := frobNorm_mul_rho R _ y₀
  have u2 : frobNorm (R.ρ x₀ * (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀))) =
      frobNorm (R.ρ yp + R.ρ ym - (R.ρ y₀ + R.ρ y₀)) :=
    frobNorm_unitary_mul_left (rhoUnitary R x₀) _
  have m1 := frobNorm_mul_le (R.ρ xp - R.ρ x₀) (R.ρ yp - R.ρ y₀)
  have m2 := frobNorm_mul_le (R.ρ xm - R.ρ x₀) (R.ρ ym - R.ρ y₀)
  linarith

/-! ## Section 4 (`UW2`). The elementary block: a link with a right factor -/

/-- **`UW2` (`frobNorm_rho_inv_sub_one`).** The inverse of a group element is at the same
    distance from the unit as the element. -/
theorem frobNorm_rho_inv_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (w : G) :
    frobNorm (R.ρ w⁻¹ - 1) = frobNorm (R.ρ w - 1) := by
  have hadj : R.ρ w⁻¹ - 1 = (R.ρ w - 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, R.ρ_inv]
  rw [hadj, frobNorm_conjTranspose]

/-- **`UW2` (`frobNorm_rho_add_inv_sub_two_le`).** A unitary matrix plus its inverse is within
    the square of its distance from the unit of twice the unit. -/
theorem frobNorm_rho_add_inv_sub_two_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (w : G) :
    frobNorm (R.ρ w + R.ρ w⁻¹ - (1 + 1)) ≤ frobNorm (R.ρ w - 1) ^ 2 := by
  have hAA' : R.ρ w * R.ρ w⁻¹ = 1 := by rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
  have hid : R.ρ w + R.ρ w⁻¹ - (1 + 1) = -((R.ρ w - 1) * (R.ρ w⁻¹ - 1)) := by
    have hexp : (R.ρ w - 1) * (R.ρ w⁻¹ - 1) =
        R.ρ w * R.ρ w⁻¹ - R.ρ w - R.ρ w⁻¹ + 1 := by noncomm_ring
    rw [hexp, hAA']
    abel
  have hadj : R.ρ w⁻¹ - 1 = (R.ρ w - 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, R.ρ_inv]
  rw [hid, frobNorm_neg]
  calc frobNorm ((R.ρ w - 1) * (R.ρ w⁻¹ - 1))
      ≤ frobNorm (R.ρ w - 1) * frobNorm (R.ρ w⁻¹ - 1) := frobNorm_mul_le _ _
    _ = frobNorm (R.ρ w - 1) ^ 2 := by
        rw [hadj, frobNorm_conjTranspose]
        ring

/-- **`UW2` (`frobNorm_rho_mul_right_sub`).** A link with a right factor `w` is at the distance of
    `w` from the unit. -/
theorem frobNorm_rho_mul_right_sub {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (u w : G) :
    frobNorm (R.ρ (u * w) - R.ρ u) = frobNorm (R.ρ w - 1) := by
  have hid : R.ρ (u * w) - R.ρ u = R.ρ u * (R.ρ w - 1) := by
    rw [R.ρ_mul, Matrix.mul_sub, Matrix.mul_one]
  rw [hid]
  exact frobNorm_unitary_mul_left (rhoUnitary R u) _

/-- **`UW2` (`frobNorm_rho_mul_right_pair_le`).** A link with the right factors `w` and `w⁻¹` on
    the two sides has a second difference at most the square of the distance of `w` from the
    unit. -/
theorem frobNorm_rho_mul_right_pair_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (u w : G) :
    frobNorm (R.ρ (u * w) + R.ρ (u * w⁻¹) - (R.ρ u + R.ρ u)) ≤ frobNorm (R.ρ w - 1) ^ 2 := by
  have hid : R.ρ (u * w) + R.ρ (u * w⁻¹) - (R.ρ u + R.ρ u) =
      R.ρ u * (R.ρ w + R.ρ w⁻¹ - (1 + 1)) := by
    rw [R.ρ_mul, R.ρ_mul]
    noncomm_ring
  rw [hid]
  calc frobNorm (R.ρ u * (R.ρ w + R.ρ w⁻¹ - (1 + 1)))
      = frobNorm (R.ρ w + R.ρ w⁻¹ - (1 + 1)) :=
        frobNorm_unitary_mul_left (rhoUnitary R u) _
    _ ≤ frobNorm (R.ρ w - 1) ^ 2 := frobNorm_rho_add_inv_sub_two_le R w

/-! ## Section 5 (`UW3`). The second difference of the character -/

/-- **`UW3` (`abs_charPlaq_pair_sub_le_frobNorm`).** The second difference of the character at
    three group elements is at most the norm of the unit matrix times the second difference
    of their matrices. -/
theorem abs_charPlaq_pair_sub_le_frobNorm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (xp x₀ xm : G) :
    |charPlaq G R xp + charPlaq G R xm - 2 * charPlaq G R x₀| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) := by
  have hcp : ∀ x : G, charPlaq G R x = (Matrix.trace (R.ρ x)).re := fun _ ↦ rfl
  have heq : charPlaq G R xp + charPlaq G R xm - 2 * charPlaq G R x₀ =
      (Matrix.trace ((1 : Matrix (Fin d) (Fin d) ℂ) *
        (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)))).re := by
    rw [hcp, hcp, hcp, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re]
    ring
  rw [heq]
  exact abs_re_trace_mul_le_frobNorm _ _

/-- **`UW3` (`abs_charPlaq_sub_le_frobNorm`).** The first difference of the character at two
    group elements is at most the norm of the unit matrix times the distance of their
    matrices. -/
theorem abs_charPlaq_sub_le_frobNorm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x x₀ : G) :
    |charPlaq G R x - charPlaq G R x₀| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ x - R.ρ x₀) := by
  have hcp : ∀ z : G, charPlaq G R z = (Matrix.trace (R.ρ z)).re := fun _ ↦ rfl
  have heq : charPlaq G R x - charPlaq G R x₀ =
      (Matrix.trace ((1 : Matrix (Fin d) (Fin d) ℂ) * (R.ρ x - R.ρ x₀))).re := by
    rw [hcp, hcp, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  rw [heq]
  exact abs_re_trace_mul_le_frobNorm _ _

/-! ## Section 6 (`UW4`). The paired distance of three words -/

/-- **`UW4` (`PairClose`).** THE PAIRED DISTANCE OF THREE WORDS: `xp` and `xm` are each within
    `t` of `x₀` in the Frobenius distance of their matrices, and their second difference
    `ρ(xp) + ρ(xm) − 2 ρ(x₀)` is at most `t²`. -/
def PairClose {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (xp x₀ xm : G) (t : ℝ) : Prop :=
  frobNorm (R.ρ xp - R.ρ x₀) ≤ t ∧ frobNorm (R.ρ xm - R.ρ x₀) ≤ t ∧
    frobNorm (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) ≤ t ^ 2

/-- A paired distance is nonnegative. -/
theorem pairClose_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {xp x₀ xm : G} {t : ℝ} (h : PairClose R xp x₀ xm t) : 0 ≤ t := by
  unfold PairClose at h
  exact (frobNorm_nonneg _).trans h.1

/-- **`UW4` (`pairClose_refl`).** A word is at the paired distance `0` from itself. -/
theorem pairClose_refl {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x : G) : PairClose R x x x 0 := by
  have h1 : frobNorm (R.ρ x - R.ρ x) = 0 := by rw [sub_self, frobNorm_zero]
  have h3 : frobNorm (R.ρ x + R.ρ x - (R.ρ x + R.ρ x)) = 0 := by rw [sub_self, frobNorm_zero]
  unfold PairClose
  exact ⟨h1.le, h1.le, h3.le.trans (sq_nonneg 0)⟩

/-- **`UW4` (`pairClose_mono`).** A paired distance may be enlarged. -/
theorem pairClose_mono {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {xp x₀ xm : G} {t t' : ℝ} (h : PairClose R xp x₀ xm t)
    (hle : t ≤ t') : PairClose R xp x₀ xm t' := by
  unfold PairClose at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 0 ≤ t := (frobNorm_nonneg _).trans h1
  exact ⟨h1.trans hle, h2.trans hle, h3.trans (pow_le_pow_left₀ ht hle 2)⟩

/-- **`UW4` (`pairClose_mul_right`).** THE ELEMENTARY BLOCK: a link `u` with the right factors
    `w` and `w⁻¹` on the two sides is at the paired distance `‖ρ(w) − 1‖`. -/
theorem pairClose_mul_right {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (u w : G) :
    PairClose R (u * w) u (u * w⁻¹) (frobNorm (R.ρ w - 1)) := by
  have h2 : frobNorm (R.ρ (u * w⁻¹) - R.ρ u) = frobNorm (R.ρ w - 1) := by
    rw [frobNorm_rho_mul_right_sub R u w⁻¹, frobNorm_rho_inv_sub_one R w]
  unfold PairClose
  exact ⟨(frobNorm_rho_mul_right_sub R u w).le, h2.le, frobNorm_rho_mul_right_pair_le R u w⟩

/-- **`UW4` (`pairClose_mul`).** THE PRODUCT RULE: the paired distances of two blocks add. -/
theorem pairClose_mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {xp x₀ xm yp y₀ ym : G} {t t' : ℝ}
    (hx : PairClose R xp x₀ xm t) (hy : PairClose R yp y₀ ym t') :
    PairClose R (xp * yp) (x₀ * y₀) (xm * ym) (t + t') := by
  unfold PairClose at hx hy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have ht : 0 ≤ t := (frobNorm_nonneg _).trans hx1
  have hprod := frobNorm_rho_mul_pair_le R xp x₀ xm yp y₀ ym
  have hp1 : frobNorm (R.ρ xp - R.ρ x₀) * frobNorm (R.ρ yp - R.ρ y₀) ≤ t * t' :=
    mul_le_mul hx1 hy1 (frobNorm_nonneg _) ht
  have hp2 : frobNorm (R.ρ xm - R.ρ x₀) * frobNorm (R.ρ ym - R.ρ y₀) ≤ t * t' :=
    mul_le_mul hx2 hy2 (frobNorm_nonneg _) ht
  have hsq : (t + t') ^ 2 = t ^ 2 + t' ^ 2 + t * t' + t * t' := by ring
  refine ⟨(frobNorm_rho_mul_sub_le R xp x₀ yp y₀).trans (add_le_add hx1 hy1),
    (frobNorm_rho_mul_sub_le R xm x₀ ym y₀).trans (add_le_add hx2 hy2), ?_⟩
  rw [hsq]
  linarith

/-- **`UW4` (`pairClose_inv`).** The inverses of three words are at the same paired distance. -/
theorem pairClose_inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {xp x₀ xm : G} {t : ℝ} (h : PairClose R xp x₀ xm t) :
    PairClose R xp⁻¹ x₀⁻¹ xm⁻¹ t := by
  unfold PairClose at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : R.ρ xp⁻¹ - R.ρ x₀⁻¹ = (R.ρ xp - R.ρ x₀)ᴴ := by
    rw [Matrix.conjTranspose_sub, R.ρ_inv, R.ρ_inv]
  have e2 : R.ρ xm⁻¹ - R.ρ x₀⁻¹ = (R.ρ xm - R.ρ x₀)ᴴ := by
    rw [Matrix.conjTranspose_sub, R.ρ_inv, R.ρ_inv]
  have e3 : R.ρ xp⁻¹ + R.ρ xm⁻¹ - (R.ρ x₀⁻¹ + R.ρ x₀⁻¹) =
      (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀))ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      R.ρ_inv, R.ρ_inv, R.ρ_inv]
  have n1 : frobNorm (R.ρ xp⁻¹ - R.ρ x₀⁻¹) = frobNorm (R.ρ xp - R.ρ x₀) := by
    rw [e1, frobNorm_conjTranspose]
  have n2 : frobNorm (R.ρ xm⁻¹ - R.ρ x₀⁻¹) = frobNorm (R.ρ xm - R.ρ x₀) := by
    rw [e2, frobNorm_conjTranspose]
  have n3 : frobNorm (R.ρ xp⁻¹ + R.ρ xm⁻¹ - (R.ρ x₀⁻¹ + R.ρ x₀⁻¹)) =
      frobNorm (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) := by
    rw [e3, frobNorm_conjTranspose]
  exact ⟨n1.le.trans h1, n2.le.trans h2, n3.le.trans h3⟩

/-- **`UW4` (`pairClose_charPlaq`).** THE CHARACTER AT A PAIRED DISTANCE: its first difference is
    at most `‖1‖ t` and its second difference at most `‖1‖ t²`. -/
theorem pairClose_charPlaq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {xp x₀ xm : G} {t : ℝ} (h : PairClose R xp x₀ xm t) :
    |charPlaq G R xp - charPlaq G R x₀| ≤ frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * t ∧
      |charPlaq G R xp + charPlaq G R xm - 2 * charPlaq G R x₀| ≤
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * t ^ 2 := by
  unfold PairClose at h
  obtain ⟨h1, _, h3⟩ := h
  exact ⟨(abs_charPlaq_sub_le_frobNorm R xp x₀).trans
      (mul_le_mul_of_nonneg_left h1 (frobNorm_nonneg _)),
    (abs_charPlaq_pair_sub_le_frobNorm R xp x₀ xm).trans
      (mul_le_mul_of_nonneg_left h3 (frobNorm_nonneg _))⟩

/-! ## Section 7 (`RM1`). A right move by a fixed field: the transports and the wires -/

/-- **`RM1` (`pairClose_condStepHol`).** One conditional step of a transport under the right
    moves by a field `S` and by `S⁻¹` is at the paired distance of the turn of its link. -/
theorem pairClose_condStepHol {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (S U : Link4D Nf → G) (y : Site4D Nf)
    (ν : Fin 4) (b : Bool) :
    PairClose R (condStepHol (configRightMul S U) y ν b) (condStepHol U y ν b)
      (condStepHol (configRightMul S⁻¹ U) y ν b) (frobNorm (R.ρ (S (y, ν)) - 1)) := by
  cases b
  · exact pairClose_mono R (pairClose_refl R 1) (frobNorm_nonneg _)
  · exact pairClose_mul_right R (U (y, ν)) (S (y, ν))

/-- **`RM1` (`fwdTurnDist`).** The sum of the distances from the unit of the turns `S` of the
    four links a transport may read. -/
def fwdTurnDist {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf : Fin 4 → ℕ} (S : Link4D Nf → G) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : ℝ :=
  let y0 := z
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  frobNorm (R.ρ (S (y0, σ 0)) - 1) + frobNorm (R.ρ (S (y1, σ 1)) - 1) +
    frobNorm (R.ρ (S (y2, σ 2)) - 1) + frobNorm (R.ρ (S (y3, σ 3)) - 1)

/-- **`RM1` (`pairClose_fwdTransPath`).** A transport under the right moves by `S` and by `S⁻¹`
    is at the paired distance `fwdTurnDist`. -/
theorem pairClose_fwdTransPath {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (S U : Link4D Nf → G) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    PairClose R (fwdTransPath (configRightMul S U) z η σ) (fwdTransPath U z η σ)
      (fwdTransPath (configRightMul S⁻¹ U) z η σ) (fwdTurnDist R S z η σ) := by
  unfold fwdTransPath fwdTurnDist
  exact pairClose_mul R (pairClose_mul R (pairClose_mul R
    (pairClose_condStepHol R S U _ _ _) (pairClose_condStepHol R S U _ _ _))
    (pairClose_condStepHol R S U _ _ _)) (pairClose_condStepHol R S U _ _ _)

/-- **`RM1` (`pathTurnDist`).** The sum of the distances from the unit of the turns `S` of the
    ten links a stapled path may read: the four of each transport and the two of the wire. -/
def pathTurnDist {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} (S : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : ℝ :=
  fwdTurnDist R S (dblSite4D (Nf := Nf) ℓ.1) η σ +
    (frobNorm (R.ρ (S (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)) - 1) +
      frobNorm (R.ρ (S (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)) - 1)) +
    fwdTurnDist R S (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ

/-- **`RM1` (`pairClose_stapledPathHolonomy`).** A stapled path under the right moves by `S` and
    by `S⁻¹` is at the paired distance `pathTurnDist`. -/
theorem pairClose_stapledPathHolonomy {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S U : Link4D Nf → G) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    PairClose R (stapledPathHolonomy (configRightMul S U) ℓ η σ) (stapledPathHolonomy U ℓ η σ)
      (stapledPathHolonomy (configRightMul S⁻¹ U) ℓ η σ) (pathTurnDist R S ℓ η σ) := by
  unfold stapledPathHolonomy longTwoStep pathTurnDist
  exact pairClose_mul R (pairClose_mul R (pairClose_fwdTransPath R S U _ η σ)
    (pairClose_mul R (pairClose_mul_right R (U _) (S _)) (pairClose_mul_right R (U _) (S _))))
    (pairClose_inv R (pairClose_fwdTransPath R S U _ η σ))

/-- The distances of the turns along a stapled path are nonnegative. -/
theorem pathTurnDist_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S : Link4D Nf → G) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : 0 ≤ pathTurnDist R S ℓ η σ :=
  pairClose_nonneg R (pairClose_stapledPathHolonomy R S (fun _ ↦ 1) ℓ η σ)

/-- **`RM1` (`pairClose_stapledWord`).** THE WORD OF THE KERNEL'S ACTION: the inverse stapled
    path times the coarse link value, under the right moves by `S` and `S⁻¹` of the fine field
    and the right factors `w` and `w⁻¹` of the coarse value, is at the paired distance
    `pathTurnDist + ‖ρ(w) − 1‖`. -/
theorem pairClose_stapledWord {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S U : Link4D Nf → G) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v w : G) :
    PairClose R ((stapledPathHolonomy (configRightMul S U) ℓ η σ)⁻¹ * (v * w))
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)
      ((stapledPathHolonomy (configRightMul S⁻¹ U) ℓ η σ)⁻¹ * (v * w⁻¹))
      (pathTurnDist R S ℓ η σ + frobNorm (R.ρ w - 1)) :=
  pairClose_mul R (pairClose_inv R (pairClose_stapledPathHolonomy R S U ℓ η σ))
    (pairClose_mul_right R v w)

/-! ## Section 8 (`RM2`). The two bounds of the kernel's action under a right move -/

/-- **`RM2` (`stapledLinkAct_rightMove_sub_abs_le`).** THE FIRST BOUND: under the right move of
    the fine field by a fixed field `S` and the right factor `w` of the coarse value, the
    action of a coarse link changes by at most `(|a| / 192) Σ ‖1‖ (pathTurnDist + ‖ρ(w) − 1‖)`,
    the sum over the wires and the orders. -/
theorem stapledLinkAct_rightMove_sub_abs_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (a : ℝ) (S U : Link4D Nf → G)
    (ℓ : Link4D Nc) (v w : G) :
    |stapledLinkAct (charPlaq G R) a (configRightMul S U) ℓ (v * w) -
        stapledLinkAct (charPlaq G R) a U ℓ v| ≤
      (|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          (pathTurnDist R S ℓ η σ + frobNorm (R.ρ w - 1)) := by
  have ha' : (0 : ℝ) ≤ |a| / 192 := div_nonneg (abs_nonneg a) (by norm_num)
  have habs : |a / 192| = |a| / 192 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, abs_mul, habs,
    ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ ha'
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  exact (pairClose_charPlaq R (pairClose_stapledWord R S U ℓ η σ v w)).1

/-- **`RM2` (`stapledLinkAct_rightMove_pair_abs_le`).** THE SECOND BOUND: the sum of the changes
    of the action under the right moves by `S` with the factor `w` and by `S⁻¹` with the factor
    `w⁻¹` is at most `(|a| / 192) Σ ‖1‖ (pathTurnDist + ‖ρ(w) − 1‖)²`. -/
theorem stapledLinkAct_rightMove_pair_abs_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (a : ℝ) (S U : Link4D Nf → G)
    (ℓ : Link4D Nc) (v w : G) :
    |(stapledLinkAct (charPlaq G R) a (configRightMul S U) ℓ (v * w) -
          stapledLinkAct (charPlaq G R) a U ℓ v) +
        (stapledLinkAct (charPlaq G R) a (configRightMul S⁻¹ U) ℓ (v * w⁻¹) -
          stapledLinkAct (charPlaq G R) a U ℓ v)| ≤
      (|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          (pathTurnDist R S ℓ η σ + frobNorm (R.ρ w - 1)) ^ 2 := by
  have ha' : (0 : ℝ) ≤ |a| / 192 := div_nonneg (abs_nonneg a) (by norm_num)
  have habs : |a / 192| = |a| / 192 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  have hp := stapledLinkAct_def (charPlaq G R) a (configRightMul S U) ℓ (v * w)
  have hm := stapledLinkAct_def (charPlaq G R) a (configRightMul S⁻¹ U) ℓ (v * w⁻¹)
  have h0 := stapledLinkAct_def (charPlaq G R) a U ℓ v
  have hcomb : (stapledLinkAct (charPlaq G R) a (configRightMul S U) ℓ (v * w) -
        stapledLinkAct (charPlaq G R) a U ℓ v) +
      (stapledLinkAct (charPlaq G R) a (configRightMul S⁻¹ U) ℓ (v * w⁻¹) -
        stapledLinkAct (charPlaq G R) a U ℓ v) =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (charPlaq G R ((stapledPathHolonomy (configRightMul S U) ℓ η σ)⁻¹ * (v * w)) +
          charPlaq G R ((stapledPathHolonomy (configRightMul S⁻¹ U) ℓ η σ)⁻¹ * (v * w⁻¹)) -
          2 * charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) := by
    rw [hp, hm, h0]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hcomb, abs_mul, habs]
  refine mul_le_mul_of_nonneg_left ?_ ha'
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  exact (pairClose_charPlaq R (pairClose_stapledWord R S U ℓ η σ v w)).2

/-! ## Section 9 (`RM3`). The second difference along a right move by a fixed field -/

/-- **`RM3` (`stapled_integratedSlice_secondDifference_le_of_rightMove`).** THE SECOND DIFFERENCE
    OF THE INTEGRATED SLICE ALONG A COARSE FIELD `W`, WITH THE FINE FIELD MOVED ON THE RIGHT BY
    ANY FIXED FIELD `S` AND BY `S⁻¹`: for the character of a continuous unitary representation,
    every sharpness and every coupling, it is at most the fibre mean at `V` of the second
    difference of Wilson's action under the two moves plus, at each coarse link, twice the
    second bound of `RM2` and the square of the first. -/
theorem stapled_integratedSlice_secondDifference_le_of_rightMove (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (S : Link4D Nf → G) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          (2 * wilsonAction4D (charPlaq G R) β U -
            wilsonAction4D (charPlaq G R) β (configRightMul S U) -
            wilsonAction4D (charPlaq G R) β (configRightMul S⁻¹ U)) +
          ∑ ℓ : Link4D Nc,
            (2 * ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)) ^ 2) +
              ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1))) ^ 2)) := by
  have h := stapled_integratedSlice_secondDifference_le_of_pairOfMoves G
    (continuous_charPlaq G R) a β
    (continuous_configRightMul S) (continuous_configRightMul S⁻¹)
    (measurePreserving_configRightMul_linkHaar4D S)
    (measurePreserving_configRightMul_linkHaar4D S⁻¹) V W W⁻¹
    (ε₁ := fun ℓ _ ↦ (|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)))
    (ε₂ := fun ℓ _ ↦ (|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)) ^ 2)
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    (fun ℓ _ ↦ mul_nonneg (div_nonneg (abs_nonneg a) (by norm_num))
      (Finset.sum_nonneg fun η _ ↦ Finset.sum_nonneg fun σ _ ↦
        mul_nonneg (frobNorm_nonneg _)
          (add_nonneg (pathTurnDist_nonneg R S ℓ η σ) (frobNorm_nonneg _))))
    (fun ℓ U v ↦ stapledLinkAct_rightMove_sub_abs_le R a S U ℓ v (W ℓ))
    (fun ℓ U v ↦ stapledLinkAct_rightMove_pair_abs_le R a S U ℓ v (W ℓ))
  exact h

/-! ## Section 10 (`SLM`). The move built from the curved trilinear smooth field -/

open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

/-- **`SLM` (`smoothLiftMove`).** THE MOVE OF THE LIFT WITH THE CONSTANT 1: the right move of the
    fine field by the curved trilinear smooth field of a coarse chart field `Y` and a coarse
    gauge `g_c` (`curvedTrilinearSmoothField4D`, root 929). It multiplies links inside the
    cells as well as the exit links. -/
def smoothLiftMove {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) (U : Link4D Nf → G) :
    Link4D Nf → G :=
  configRightMul (curvedTrilinearSmoothField4D L hNf g_c Y) U

/-- **`SLM` (`continuous_smoothLiftMove`).** The move is continuous in the fine field. -/
theorem continuous_smoothLiftMove {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    Continuous (smoothLiftMove L hNf g_c Y : (Link4D Nf → G) → (Link4D Nf → G)) :=
  continuous_configRightMul (curvedTrilinearSmoothField4D L hNf g_c Y)

/-- **`SLM` (`measurePreserving_smoothLiftMove_linkHaar4D`).** The move preserves the Haar
    measure of the fine links. -/
theorem measurePreserving_smoothLiftMove_linkHaar4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    MeasurePreserving (smoothLiftMove L hNf g_c Y) (linkHaar4D G Nf) (linkHaar4D G Nf) :=
  measurePreserving_configRightMul_linkHaar4D (curvedTrilinearSmoothField4D L hNf g_c Y)

/-- **`SLM` (`stapled_integratedSlice_secondDifference_le_of_smoothLift`).** THE SECOND DIFFERENCE
    OF THE INTEGRATED SLICE ALONG A COARSE FIELD `W` UNDER THE MOVE OF THE SMOOTH LIFT AND ITS
    INVERSE, WITH ITS TWO BOUNDS: `RM3` at the curved trilinear smooth field of `Y` and `g_c`.
    The kernel's term is of the second order in the distances from the unit of the smooth
    field along the stapled paths and of the turn `W ℓ`. -/
theorem stapled_integratedSlice_secondDifference_le_of_smoothLift (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          (2 * wilsonAction4D (charPlaq G R) β U -
            wilsonAction4D (charPlaq G R) β (smoothLiftMove L hNf g_c Y U) -
            wilsonAction4D (charPlaq G R) β
              (configRightMul (curvedTrilinearSmoothField4D L hNf g_c Y)⁻¹ U)) +
          ∑ ℓ : Link4D Nc,
            (2 * ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R (curvedTrilinearSmoothField4D L hNf g_c Y) ℓ η σ +
                    frobNorm (R.ρ (W ℓ) - 1)) ^ 2) +
              ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R (curvedTrilinearSmoothField4D L hNf g_c Y) ℓ η σ +
                    frobNorm (R.ρ (W ℓ) - 1))) ^ 2)) :=
  stapled_integratedSlice_secondDifference_le_of_rightMove G R a β
    (curvedTrilinearSmoothField4D L hNf g_c Y) W V

/-! ## Section 11 (`UW5`). The second difference of the character from its first difference -/

/-- **`UW5` (`re_trace_rho_sub_one`).** For the unitary matrix of a group element, the real part
    of the trace of `ρ(g) − 1` is minus half the square of the distance of `ρ(g)` from the
    unit. -/
theorem re_trace_rho_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    (Matrix.trace (R.ρ g - 1)).re = -((1 / 2 : ℝ) * frobNorm (R.ρ g - 1) ^ 2) := by
  have h := unitaryDefect_eq_half_frobNorm_sub_sq (rhoUnitary R g)
  have hval : ((rhoUnitary R g : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) = R.ρ g := rfl
  unfold unitaryDefect at h
  rw [hval, frobNorm_sub_rev (1 : Matrix (Fin d) (Fin d) ℂ) (R.ρ g)] at h
  have htr : (Matrix.trace (R.ρ g - 1)).re = (Matrix.trace (R.ρ g)).re - (d : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
      Complex.natCast_re]
  rw [htr]
  linarith

/-- **`UW5` (`frobNorm_rho_mul_inv_sub_one`).** The matrix of `x y⁻¹` is at the distance of the
    matrices of `x` and `y` from the unit. -/
theorem frobNorm_rho_mul_inv_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x y : G) :
    frobNorm (R.ρ (x * y⁻¹) - 1) = frobNorm (R.ρ x - R.ρ y) := by
  have hyy : R.ρ y * R.ρ y⁻¹ = 1 := by rw [← R.ρ_mul y y⁻¹, mul_inv_cancel, R.ρ_one]
  have hid : R.ρ (x * y⁻¹) - 1 = (R.ρ x - R.ρ y) * R.ρ y⁻¹ := by
    rw [Matrix.sub_mul, hyy, R.ρ_mul x y⁻¹]
  rw [hid]
  exact frobNorm_unitary_mul_right (R.ρ x - R.ρ y) (rhoUnitary R y⁻¹)

/-- **`UW5` (`pairClose_charPlaq_sq_firstDifference`).** THE SECOND DIFFERENCE OF THE CHARACTER
    IS THE SQUARE OF ITS FIRST DIFFERENCE, UP TO THE DISTANCE OF THE MIDDLE WORD FROM THE UNIT.
    For three words at the paired distance `t`, with `D = ‖ρ(xp) − ρ(x₀)‖`:
    `|χ(xp) + χ(xm) − 2 χ(x₀)| ≤ ‖1‖ D² + 2 t⁴ + 2 t² (‖ρ(x₀) − 1‖ + D)`.
    With `a = xp x₀⁻¹` and `b = xm x₀⁻¹` the second difference is the real part of the trace of
    `(ρ(a) + ρ(a)⁻¹ − 2) ρ(x₀)`, of `(ρ(a b) − 1)(ρ(x₀ a⁻¹) − 1)` and of `ρ(a b) − 1`. -/
theorem pairClose_charPlaq_sq_firstDifference {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {xp x₀ xm : G} {t : ℝ} (h : PairClose R xp x₀ xm t) :
    |charPlaq G R xp + charPlaq G R xm - 2 * charPlaq G R x₀| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ xp - R.ρ x₀) ^ 2 +
        2 * t ^ 4 +
        2 * t ^ 2 * (frobNorm (R.ρ x₀ - 1) + frobNorm (R.ρ xp - R.ρ x₀)) := by
  have ht : 0 ≤ t := pairClose_nonneg R h
  unfold PairClose at h
  obtain ⟨h1, h2, h3⟩ := h
  -- the distances from the unit of `a = xp x₀⁻¹`, `b = xm x₀⁻¹` and `x₀ a⁻¹`
  have hDa : frobNorm (R.ρ (xp * x₀⁻¹) - 1) = frobNorm (R.ρ xp - R.ρ x₀) :=
    frobNorm_rho_mul_inv_sub_one R xp x₀
  have hDb : frobNorm (R.ρ (xm * x₀⁻¹) - 1) = frobNorm (R.ρ xm - R.ρ x₀) :=
    frobNorm_rho_mul_inv_sub_one R xm x₀
  have hDq : frobNorm (R.ρ (x₀ * (xp * x₀⁻¹)⁻¹) - 1) ≤
      frobNorm (R.ρ x₀ - 1) + frobNorm (R.ρ xp - R.ρ x₀) := by
    have hsplit : R.ρ x₀ - R.ρ (xp * x₀⁻¹) = (R.ρ x₀ - 1) - (R.ρ (xp * x₀⁻¹) - 1) := by
      rw [sub_sub_sub_cancel_right]
    rw [frobNorm_rho_mul_inv_sub_one R x₀ (xp * x₀⁻¹), ← hDa, hsplit]
    exact frobNorm_sub_le _ _
  have hAA := frobNorm_rho_add_inv_sub_two_le R (xp * x₀⁻¹)
  have hEre := re_trace_rho_sub_one R (xp * x₀⁻¹ * (xm * x₀⁻¹))
  -- the matrices, named
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin d) (Fin d) ℂ, A = R.ρ (xp * x₀⁻¹) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d) (Fin d) ℂ, B = R.ρ (xm * x₀⁻¹) := ⟨_, rfl⟩
  obtain ⟨Ai, hAi⟩ : ∃ Ai : Matrix (Fin d) (Fin d) ℂ, Ai = R.ρ (xp * x₀⁻¹)⁻¹ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin d) (Fin d) ℂ, P = R.ρ x₀ := ⟨_, rfl⟩
  obtain ⟨Pinv, hPinv⟩ : ∃ Pinv : Matrix (Fin d) (Fin d) ℂ, Pinv = R.ρ x₀⁻¹ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin d) (Fin d) ℂ,
      E = R.ρ (xp * x₀⁻¹ * (xm * x₀⁻¹)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin d) (Fin d) ℂ,
      Q = R.ρ (x₀ * (xp * x₀⁻¹)⁻¹) := ⟨_, rfl⟩
  rw [← hA] at hDa hAA
  rw [← hAi] at hAA
  rw [← hB] at hDb
  rw [← hQ] at hDq
  rw [← hE] at hEre
  -- the relations between them
  have hAP : A * P = R.ρ xp := by
    rw [hA, hP, ← R.ρ_mul (xp * x₀⁻¹) x₀, inv_mul_cancel_right]
  have hBP : B * P = R.ρ xm := by
    rw [hB, hP, ← R.ρ_mul (xm * x₀⁻¹) x₀, inv_mul_cancel_right]
  have hAiA : Ai * A = 1 := by
    rw [hAi, hA, ← R.ρ_mul (xp * x₀⁻¹)⁻¹ (xp * x₀⁻¹), inv_mul_cancel, R.ρ_one]
  have hEAB : E = A * B := by
    rw [hE, hA, hB]
    exact R.ρ_mul _ _
  have hPAi : P * Ai = Q := by
    rw [hP, hAi, hQ]
    exact (R.ρ_mul _ _).symm
  have hPPinv : P * Pinv = 1 := by
    rw [hP, hPinv, ← R.ρ_mul x₀ x₀⁻¹, mul_inv_cancel, R.ρ_one]
  have hAeq : A = R.ρ xp * Pinv := by
    rw [hA, hPinv]
    exact R.ρ_mul _ _
  have hBeq : B = R.ρ xm * Pinv := by
    rw [hB, hPinv]
    exact R.ρ_mul _ _
  -- the second difference of the matrices, in three terms
  have hmat : R.ρ xp + R.ρ xm - (P + P) =
      (A + Ai - (1 + 1)) * P + Ai * ((E - 1) * P) := by
    have h1' : Ai * ((A * B - 1) * P) = Ai * A * (B * P) - Ai * P := by noncomm_ring
    rw [← hAP, ← hBP, hEAB, h1', hAiA]
    noncomm_ring
  have hsplitQ : (E - 1) * Q = (E - 1) * (Q - 1) + (E - 1) := by noncomm_ring
  have htr : Matrix.trace (R.ρ xp + R.ρ xm - (P + P)) =
      Matrix.trace ((A + Ai - (1 + 1)) * P) + Matrix.trace ((E - 1) * (Q - 1)) +
        Matrix.trace (E - 1) := by
    rw [hmat, Matrix.trace_add, Matrix.trace_mul_comm Ai ((E - 1) * P),
      Matrix.mul_assoc (E - 1) P Ai, hPAi, hsplitQ, Matrix.trace_add]
    ring
  have hcp : ∀ x : G, charPlaq G R x = (Matrix.trace (R.ρ x)).re := fun _ ↦ rfl
  have hre : (Matrix.trace (R.ρ xp + R.ρ xm - (P + P))).re =
      charPlaq G R xp + charPlaq G R xm - 2 * charPlaq G R x₀ := by
    rw [hcp, hcp, hcp, hP, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re]
    ring
  have hS : charPlaq G R xp + charPlaq G R xm - 2 * charPlaq G R x₀ =
      (Matrix.trace ((A + Ai - (1 + 1)) * P)).re +
        (Matrix.trace ((E - 1) * (Q - 1))).re + (Matrix.trace (E - 1)).re := by
    rw [← hre, htr, Complex.add_re, Complex.add_re]
  -- the distance of `a b` from the unit
  have hEdec : E - 1 = (A - 1) * (B - 1) + (A + B - (1 + 1)) := by
    rw [hEAB]
    noncomm_ring
  have hABsum : A + B - (1 + 1) = (R.ρ xp + R.ρ xm - (R.ρ x₀ + R.ρ x₀)) * Pinv := by
    have hexp : (R.ρ xp + R.ρ xm - (P + P)) * Pinv =
        R.ρ xp * Pinv + R.ρ xm * Pinv - (P * Pinv + P * Pinv) := by noncomm_ring
    rw [hAeq, hBeq, ← hP, hexp, hPPinv]
  have hABn : frobNorm (A + B - (1 + 1)) ≤ t ^ 2 := by
    rw [hABsum, hPinv]
    exact (frobNorm_unitary_mul_right _ (rhoUnitary R x₀⁻¹)).le.trans h3
  have hEn : frobNorm (E - 1) ≤ 2 * t ^ 2 := by
    have hprod : frobNorm ((A - 1) * (B - 1)) ≤ t * t :=
      (frobNorm_mul_le _ _).trans
        (mul_le_mul (hDa.le.trans h1) (hDb.le.trans h2) (frobNorm_nonneg _) ht)
    rw [hEdec]
    calc frobNorm ((A - 1) * (B - 1) + (A + B - (1 + 1)))
        ≤ frobNorm ((A - 1) * (B - 1)) + frobNorm (A + B - (1 + 1)) := frobNorm_add_le _ _
      _ ≤ t * t + t ^ 2 := add_le_add hprod hABn
      _ = 2 * t ^ 2 := by ring
  -- the three terms
  have hT1 : |(Matrix.trace ((A + Ai - (1 + 1)) * P)).re| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ xp - R.ρ x₀) ^ 2 := by
    have hPn : frobNorm P = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hP]
      exact frobNorm_rho_eq R x₀
    rw [hDa] at hAA
    calc |(Matrix.trace ((A + Ai - (1 + 1)) * P)).re|
        ≤ frobNorm (A + Ai - (1 + 1)) * frobNorm P := abs_re_trace_mul_le_frobNorm _ _
      _ ≤ frobNorm (R.ρ xp - R.ρ x₀) ^ 2 * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [hPn]
          exact mul_le_mul_of_nonneg_right hAA (frobNorm_nonneg _)
      _ = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ xp - R.ρ x₀) ^ 2 :=
          mul_comm _ _
  have ht2 : (0 : ℝ) ≤ 2 * t ^ 2 := by positivity
  have hT2 : |(Matrix.trace ((E - 1) * (Q - 1))).re| ≤
      2 * t ^ 2 * (frobNorm (R.ρ x₀ - 1) + frobNorm (R.ρ xp - R.ρ x₀)) :=
    (abs_re_trace_mul_le_frobNorm (E - 1) (Q - 1)).trans
      (mul_le_mul hEn hDq (frobNorm_nonneg _) ht2)
  have hT3 : |(Matrix.trace (E - 1)).re| ≤ 2 * t ^ 4 := by
    have hsq : frobNorm (E - 1) ^ 2 ≤ (2 * t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) hEn 2
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * frobNorm (E - 1) ^ 2 := by positivity
    rw [hEre, abs_neg, abs_of_nonneg hnn]
    nlinarith [hsq]
  rw [hS]
  have b1 := abs_le.mp hT1
  have b2 := abs_le.mp hT2
  have b3 := abs_le.mp hT3
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-! ## Section 12 (`RM4`). Wilson's action under a right move, from the first differences -/

/-- **`RM4` (`plaqTurnDist`).** The sum of the distances from the unit of the turns `S` of the
    four links of a plaquette. -/
def plaqTurnDist {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} (S : Link4D N → G) (p : Plaquette4D N) : ℝ :=
  frobNorm (R.ρ (S (p.1, p.2.1.1)) - 1) +
    frobNorm (R.ρ (S (shiftSite4D p.1 p.2.1.1, p.2.1.2)) - 1) +
    frobNorm (R.ρ (S (shiftSite4D p.1 p.2.1.2, p.2.1.1)) - 1) +
    frobNorm (R.ρ (S (p.1, p.2.1.2)) - 1)

/-- **`RM4` (`pairClose_plaquetteHolonomy4D_rightMove`).** A plaquette under the right moves of
    the fine field by `S` and by `S⁻¹` is at the paired distance `plaqTurnDist`. -/
theorem pairClose_plaquetteHolonomy4D_rightMove {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S U : Link4D N → G)
    (p : Plaquette4D N) :
    PairClose R (plaquetteHolonomy4D (configRightMul S U) p) (plaquetteHolonomy4D U p)
      (plaquetteHolonomy4D (configRightMul S⁻¹ U) p) (plaqTurnDist R S p) := by
  unfold plaquetteHolonomy4D plaqTurnDist
  exact pairClose_mul R (pairClose_mul R (pairClose_mul R
    (pairClose_mul_right R (U _) (S _)) (pairClose_mul_right R (U _) (S _)))
    (pairClose_inv R (pairClose_mul_right R (U _) (S _))))
    (pairClose_inv R (pairClose_mul_right R (U _) (S _)))

/-- **`RM4` (`rightMovePlaqTerm`).** THE TERM OF ONE PLAQUETTE in the bound of the second
    difference of Wilson's action under a right move: `|β|` times
    `‖1‖ D² + 2 T⁴ + 2 T² (‖ρ(p(U)) − 1‖ + D)`, `D` the first difference of the plaquette
    under the move and `T = plaqTurnDist` the sizes of the turns of its four links. -/
def rightMovePlaqTerm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (β : ℝ) (S U : Link4D N → G)
    (p : Plaquette4D N) : ℝ :=
  |β| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      frobNorm (R.ρ (plaquetteHolonomy4D (configRightMul S U) p) -
        R.ρ (plaquetteHolonomy4D U p)) ^ 2 +
    2 * plaqTurnDist R S p ^ 4 +
    2 * plaqTurnDist R S p ^ 2 *
      (frobNorm (R.ρ (plaquetteHolonomy4D U p) - 1) +
        frobNorm (R.ρ (plaquetteHolonomy4D (configRightMul S U) p) -
          R.ρ (plaquetteHolonomy4D U p))))

/-- **`RM4` (`wilsonAction4D_rightMove_secondDifference_le`).** THE SECOND DIFFERENCE OF WILSON'S
    ACTION UNDER A RIGHT MOVE BY ANY FIXED FIELD, FROM THE FIRST DIFFERENCES OF THE PLAQUETTES:
    `2 A U − A (U S) − A (U S⁻¹)` is at most the sum over the plaquettes of
    `rightMovePlaqTerm`. -/
theorem wilsonAction4D_rightMove_secondDifference_le {G : Type*} [Group G]
    [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (β : ℝ) (S U : Link4D N → G) :
    2 * wilsonAction4D (charPlaq G R) β U -
        wilsonAction4D (charPlaq G R) β (configRightMul S U) -
        wilsonAction4D (charPlaq G R) β (configRightMul S⁻¹ U) ≤
      ∑ p : Plaquette4D N, rightMovePlaqTerm R β S U p := by
  unfold wilsonAction4D
  have hring : ∀ S₀ S₁ S₂ : ℝ,
      2 * (β * S₀) - β * S₁ - β * S₂ = β * (2 * S₀ - S₁ - S₂) := fun S₀ S₁ S₂ ↦ by ring
  rw [hring, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  unfold rightMovePlaqTerm
  have hΔ := pairClose_charPlaq_sq_firstDifference R
    (pairClose_plaquetteHolonomy4D_rightMove R S U p)
  have e : 2 * charPlaq G R (plaquetteHolonomy4D U p) -
        charPlaq G R (plaquetteHolonomy4D (configRightMul S U) p) -
        charPlaq G R (plaquetteHolonomy4D (configRightMul S⁻¹ U) p) =
      -(charPlaq G R (plaquetteHolonomy4D (configRightMul S U) p) +
        charPlaq G R (plaquetteHolonomy4D (configRightMul S⁻¹ U) p) -
        2 * charPlaq G R (plaquetteHolonomy4D U p)) := by ring
  refine (le_abs_self _).trans ?_
  rw [abs_mul, e, abs_neg]
  exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg β)

/-- **`RM4` (`continuous_rightMovePlaqTerm`).** The term of one plaquette is continuous in the
    fine field. -/
theorem continuous_rightMovePlaqTerm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (β : ℝ)
    (S : Link4D N → G) (p : Plaquette4D N) :
    Continuous fun U : Link4D N → G ↦ rightMovePlaqTerm R β S U p := by
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have h0 : Continuous fun U : Link4D N → G ↦ R.ρ (plaquetteHolonomy4D U p) :=
    hρc.comp (continuous_plaquetteHolonomy4D G p)
  have hp : Continuous fun U : Link4D N → G ↦
      R.ρ (plaquetteHolonomy4D (configRightMul S U) p) :=
    h0.comp (continuous_configRightMul S)
  have hD : Continuous fun U : Link4D N → G ↦
      frobNorm (R.ρ (plaquetteHolonomy4D (configRightMul S U) p) -
        R.ρ (plaquetteHolonomy4D U p)) := continuous_frobNorm.comp (hp.sub h0)
  have hP : Continuous fun U : Link4D N → G ↦
      frobNorm (R.ρ (plaquetteHolonomy4D U p) - 1) :=
    continuous_frobNorm.comp (h0.sub continuous_const)
  unfold rightMovePlaqTerm
  exact continuous_const.mul (((continuous_const.mul (hD.pow 2)).add continuous_const).add
    (continuous_const.mul (hP.add hD)))

/-- **`RM4` (`stapled_integratedSlice_secondDifference_le_of_rightMove_firstDifferences`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE ALONG A COARSE FIELD `W`, WITH THE FINE FIELD MOVED
    ON THE RIGHT BY ANY FIXED FIELD `S` AND BY `S⁻¹`, WITH NO SECOND DIFFERENCE OF WILSON'S ACTION
    ON THE RIGHT: it is at most the fibre mean at `V` of the sum over the fine plaquettes of
    `rightMovePlaqTerm` plus the kernel's terms of `RM3`. At the curved trilinear smooth field
    of a coarse chart field it is the statement for the move of the smooth lift. -/
theorem stapled_integratedSlice_secondDifference_le_of_rightMove_firstDifferences
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (S : Link4D Nf → G) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      softFibreMean G (charPlaq G R) β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
        (fun U ↦
          (∑ p : Plaquette4D Nf, rightMovePlaqTerm R β S U p) +
          ∑ ℓ : Link4D Nc,
            (2 * ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)) ^ 2) +
              ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1))) ^ 2)) := by
  have hs := continuous_charPlaq G R
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hcA : Continuous fun U : Link4D Nf → G ↦ wilsonAction4D (charPlaq G R) β U := by
    unfold wilsonAction4D
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp (continuous_plaquetteHolonomy4D G p))
  have hcWil : Continuous fun U : Link4D Nf → G ↦
      2 * wilsonAction4D (charPlaq G R) β U -
        wilsonAction4D (charPlaq G R) β (configRightMul S U) -
        wilsonAction4D (charPlaq G R) β (configRightMul S⁻¹ U) :=
    ((continuous_const.mul hcA).sub (hcA.comp (continuous_configRightMul S))).sub
      (hcA.comp (continuous_configRightMul S⁻¹))
  have hcTerm : Continuous fun U : Link4D Nf → G ↦
      ∑ p : Plaquette4D Nf, rightMovePlaqTerm R β S U p :=
    continuous_finsetSum _ fun p _ ↦ continuous_rightMovePlaqTerm R β S p
  refine (stapled_integratedSlice_secondDifference_le_of_rightMove G R a β S W V).trans ?_
  refine softFibreMean_mono' G hs β hκ hκpos (hcWil.add continuous_const)
    (hcTerm.add continuous_const) fun U ↦ ?_
  exact add_le_add (wilsonAction4D_rightMove_secondDifference_le R β S U) le_rfl

end

end Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
