/-
  Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D
  The fibre variance of an observable under a weighted Wilson measure is at least the
  Cramér-Rao quotient of any right flow of one fine link (the exact Schwinger-Dyson identity
  of the link Haar measure and one Cauchy-Schwarz). With it the second variation of the free
  energy of an integrated slice in a coarse link lies below the kernel's contact term by `a²`
  times that quotient.
-/
import Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
import Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

set_option linter.style.header false

/-!
# The softening of an integrated slice by a flow of one fine link

## What it binds

Wilson's expectation `ymExpect4D` of a fine box, the fibre mean `softFibreMean` and the fibre
variance `softFibreVar` under a continuous positive weight, the right multiplication
`linkRightMul` of one link with the exact integration by parts of the link Haar measure along
it (`linkHaar4D_oneParam_right_ibp`), the stapled kernel `stapledBlockKer`, the curve
`coarseCurve` of one coarse link and the fibre pairing `stapledFibrePair` (root 979).

## What the module proves

* `SCR0` (`softFibreMean_cauchy_schwarz`). The Cauchy-Schwarz inequality of the fibre mean:
  `E[F H]² ≤ E[F²] E[H²]` for continuous `F`, `H` under a continuous positive weight.
* `SCR1` (`softFibreMean_flowDeriv_eq`). THE SCHWINGER-DYSON IDENTITY OF THE FIBRE: FROM the
  derivative `dw` of the fibre weight `wilsonBoltzmann4D * κ` along the flow, with the score
  `S` at the time `0` (`dw 0 = weight * S`), and the derivative `df` of `f` along the flow:
  the fibre mean of `df 0` is the fibre mean of `-(f S)`.
* `SCR2` (`softFibreMean_flowDeriv_sq_le_var_mul_scoreSq`). THE CRAMÉR-RAO BOUND OF THE FIBRE
  VARIANCE: FROM the same flow data for an observable `p`:
  `E[dp 0]² ≤ Var(p) * E[S²]`.
* `SCR3` (`neg_log_weighted_stapled_second_variation_le_cramerRao`). THE SOFTENING OF AN
  INTEGRATED SLICE: for `0 ≤ a`, a continuous positive fine weight `ω` and the curve of one
  coarse link, FROM the flow data of one fine link for the weight `ω * kernel` and for the
  pairing with `X`: the second derivative `D` of the free energy `-log` satisfies
  `D * E[S²] ≤ a * entrySum (X X) * E[S²] - a² * E[dp 0]²`.

## How it meets the other roots

Root 979 is the contact bound `D ≤ a * entrySum (X X)`: the case in which the variance term
of its exact second variation is dropped. Here the variance term is bounded from below. The
identity behind it has no face term: on the chart boxes the same step carries the two faces
of the box (root 954 holds it as an inequality). In the plan of the seven statements this is
the first fact of the mechanism of Task X1-c (the stiffness of the integrated slice is below
the contact term by the fine weight's own softening), which the page carried as a desk
argument, and the upper side of part (d1) of the rung tool on the lattice. The count read
from root 961 stays seven.

## Its strength

`SCR1` to `SCR3` take the flow data as hypotheses: the derivative of the fibre weight along
the right multiplication of one fine link by a curve through the identity, continuous in the
time and the field, its score at the time `0`, and the derivative of the observable. The
module computes no such derivative for Wilson's weight or for the stapled kernel. `SCR3` is
stated as a product with `E[S²]`, which may be `0`.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure in `SCR0` to `SCR2`;
`SCR3` on every compact connected simple Lie group in the range of its carrier, every boxes
with nonzero sides, every coupling, every sharpness `a ≥ 0`, every continuous positive `ω`,
every fine link, every continuous curve through the identity.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (linkRightMul linkHaar4D_oneParam_right_ibp)
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D (ymExpect4D_cauchy_schwarz_sq)

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ## Section 0 (`SCR0`). The Cauchy-Schwarz inequality of the fibre mean -/

/-- **`SCR0` (`softFibreMean_cauchy_schwarz`).** The Cauchy-Schwarz inequality of the fibre
    mean under a continuous positive weight. -/
theorem softFibreMean_cauchy_schwarz {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F H : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) (hH : Continuous H) :
    softFibreMean G s β κ (fun U ↦ F U * H U) ^ 2 ≤
      softFibreMean G s β κ (fun U ↦ F U ^ 2) * softFibreMean G s β κ (fun U ↦ H U ^ 2) := by
  have hr : Continuous fun U : Link4D N → G ↦ Real.sqrt (κ U) := Real.continuous_sqrt.comp hκ
  have hcs := ymExpect4D_cauchy_schwarz_sq hs β
    (A := fun U : Link4D N → G ↦ Real.sqrt (κ U) * F U)
    (B := fun U : Link4D N → G ↦ Real.sqrt (κ U) * H U) (hr.mul hF) (hr.mul hH)
  have e1 : (fun U : Link4D N → G ↦ Real.sqrt (κ U) * F U * (Real.sqrt (κ U) * H U)) =
      fun U ↦ κ U * (F U * H U) := by
    funext U
    have h := Real.mul_self_sqrt (hκpos U).le
    calc Real.sqrt (κ U) * F U * (Real.sqrt (κ U) * H U)
        = (Real.sqrt (κ U) * Real.sqrt (κ U)) * (F U * H U) := by ring
      _ = κ U * (F U * H U) := by rw [h]
  have e2 : (fun U : Link4D N → G ↦ (Real.sqrt (κ U) * F U) ^ 2) =
      fun U ↦ κ U * F U ^ 2 := by
    funext U
    rw [mul_pow, Real.sq_sqrt (hκpos U).le]
  have e3 : (fun U : Link4D N → G ↦ (Real.sqrt (κ U) * H U) ^ 2) =
      fun U ↦ κ U * H U ^ 2 := by
    funext U
    rw [mul_pow, Real.sq_sqrt (hκpos U).le]
  rw [e1, e2, e3] at hcs
  unfold softFibreMean
  rw [div_pow, div_mul_div_comm, ← pow_two (ymExpect4D G s β N κ)]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-! ## Section 1 (`SCR1`). The Schwinger-Dyson identity of the fibre -/

/-- **`SCR1` (`softFibreMean_flowDeriv_eq`).** THE SCHWINGER-DYSON IDENTITY OF THE FIBRE: the
    fibre mean of the derivative of `f` along the flow is the fibre mean of `-(f S)`, `S` the
    score of the fibre weight along the flow. -/
theorem softFibreMean_flowDeriv_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (e : Link4D N) (γ : ℝ → G) (hγ : Continuous γ)
    (hγ0 : γ 0 = 1) {κ f S : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hf : Continuous f)
    (dw df : ℝ → (Link4D N → G) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdf_c : Continuous (Function.uncurry df))
    (hdw : ∀ (σ : ℝ) (U : Link4D N → G), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D s β (linkRightMul e (γ τ) U) * κ (linkRightMul e (γ τ) U))
      (dw σ U) σ)
    (hdf : ∀ (σ : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ f (linkRightMul e (γ τ) U)) (df σ U) σ)
    (hscore : ∀ U, dw 0 U = wilsonBoltzmann4D s β U * κ U * S U) :
    softFibreMean G s β κ (df 0) = softFibreMean G s β κ (fun U ↦ f U * -S U) := by
  have hwB : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hibp := (linkHaar4D_oneParam_right_ibp G e γ hγ hγ0
    (fun U ↦ wilsonBoltzmann4D s β U * κ U) f (fun _ ↦ 1) dw df (fun _ _ ↦ 0)
    (hwB.mul hκ) hf continuous_const hdw_c hdf_c continuous_const hdw hdf
    (fun σ _ ↦ hasDerivAt_const σ (1 : ℝ))).2 S hscore
  have hI : (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (κ U * df 0 U)
        ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (κ U * (f U * -S U))
        ∂(linkHaar4D G N) := by
    calc (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (κ U * df 0 U) ∂(linkHaar4D G N))
        = ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * κ U * (df 0 U * 1)
            ∂(linkHaar4D G N) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
            change wilsonBoltzmann4D s β U * (κ U * df 0 U) =
              wilsonBoltzmann4D s β U * κ U * (df 0 U * 1)
            ring)
      _ = ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * κ U * (f U * (-S U * 1 - 0))
            ∂(linkHaar4D G N) := hibp.symm
      _ = ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (κ U * (f U * -S U))
            ∂(linkHaar4D G N) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
            change wilsonBoltzmann4D s β U * κ U * (f U * (-S U * 1 - 0)) =
              wilsonBoltzmann4D s β U * (κ U * (f U * -S U))
            ring)
  unfold softFibreMean ymExpect4D
  rw [hI]

/-! ## Section 2 (`SCR2`). The Cramér-Rao bound of the fibre variance -/

/-- **`SCR2` (`softFibreMean_flowDeriv_sq_le_var_mul_scoreSq`).** THE CRAMÉR-RAO BOUND OF THE
    FIBRE VARIANCE: the square of the fibre mean of the derivative of `p` along the flow is at
    most the fibre variance of `p` times the fibre mean of the square of the score. -/
theorem softFibreMean_flowDeriv_sq_le_var_mul_scoreSq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e : Link4D N) (γ : ℝ → G) (hγ : Continuous γ)
    (hγ0 : γ 0 = 1) {κ p S : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hp : Continuous p) (hS : Continuous S)
    (dw dp : ℝ → (Link4D N → G) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdp_c : Continuous (Function.uncurry dp))
    (hdw : ∀ (σ : ℝ) (U : Link4D N → G), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D s β (linkRightMul e (γ τ) U) * κ (linkRightMul e (γ τ) U))
      (dw σ U) σ)
    (hdp : ∀ (σ : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ p (linkRightMul e (γ τ) U)) (dp σ U) σ)
    (hscore : ∀ U, dw 0 U = wilsonBoltzmann4D s β U * κ U * S U) :
    softFibreMean G s β κ (dp 0) ^ 2 ≤
      softFibreVar G s β κ p * softFibreMean G s β κ (fun U ↦ S U ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = softFibreMean G s β κ p := ⟨_, rfl⟩
  have hD : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have hDne : ymExpect4D G s β N κ ≠ 0 := hD.ne'
  have hpm : Continuous fun U : Link4D N → G ↦ p U - m := hp.sub continuous_const
  have hsd := softFibreMean_flowDeriv_eq hs β e γ hγ hγ0 (f := fun U ↦ p U - m) (S := S)
    hκ hpm dw dp hdw_c hdp_c hdw (fun σ U ↦ (hdp σ U).sub_const m) hscore
  have hcs := softFibreMean_cauchy_schwarz hs β hκ hκpos hpm (H := fun U ↦ -S U) hS.neg
  have hκp : Continuous fun U : Link4D N → G ↦ κ U * p U := hκ.mul hp
  have hκp2 : Continuous fun U : Link4D N → G ↦ κ U * p U ^ 2 := hκ.mul (hp.pow 2)
  have hfun : (fun U : Link4D N → G ↦ κ U * (p U - m) ^ 2) =
      fun U ↦ (κ U * p U ^ 2 - 2 * m * (κ U * p U)) + m ^ 2 * κ U := by
    funext U
    ring
  have e1 : ymExpect4D G s β N
        (fun U ↦ (κ U * p U ^ 2 - 2 * m * (κ U * p U)) + m ^ 2 * κ U) =
      ymExpect4D G s β N (fun U ↦ κ U * p U ^ 2 - 2 * m * (κ U * p U)) +
        ymExpect4D G s β N (fun U ↦ m ^ 2 * κ U) :=
    WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (hκp2.sub (continuous_const.mul hκp)) (continuous_const.mul hκ)
  have e2 : ymExpect4D G s β N (fun U ↦ κ U * p U ^ 2 - 2 * m * (κ U * p U)) =
      ymExpect4D G s β N (fun U ↦ κ U * p U ^ 2) -
        ymExpect4D G s β N (fun U ↦ 2 * m * (κ U * p U)) :=
    WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hκp2 (continuous_const.mul hκp)
  have e3 : ymExpect4D G s β N (fun U ↦ 2 * m * (κ U * p U)) =
      2 * m * ymExpect4D G s β N (fun U ↦ κ U * p U) :=
    WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (2 * m) _
  have e4 : ymExpect4D G s β N (fun U ↦ m ^ 2 * κ U) = m ^ 2 * ymExpect4D G s β N κ :=
    WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (m ^ 2) κ
  have hm' : m = ymExpect4D G s β N (fun U ↦ κ U * p U) / ymExpect4D G s β N κ := hm
  have hvar : softFibreMean G s β κ (fun U ↦ (p U - m) ^ 2) = softFibreVar G s β κ p := by
    unfold softFibreVar softFibreMean
    rw [hfun, e1, e2, e3, e4, hm']
    field_simp
    ring
  have hneg : (fun U : Link4D N → G ↦ (-S U) ^ 2) = fun U ↦ S U ^ 2 := by
    funext U
    ring
  rw [hvar, hneg] at hcs
  rw [hsd]
  exact hcs

/-! ## Section 3 (`SCR3`). The softening of an integrated slice -/

/-- **`SCR3` (`neg_log_weighted_stapled_second_variation_le_cramerRao`).** THE SOFTENING OF AN
    INTEGRATED SLICE BY A FLOW OF ONE FINE LINK: the second derivative `D` of the free energy
    `-log` of the weighted integrated slice along the curve of one coarse link satisfies
    `D * E[S²] ≤ a * entrySum (X X) * E[S²] - a² * E[dp 0]²`, the means under the fibre at the
    point, `S` the score of the fibre weight and `dp` the derivative of the pairing with `X`
    along the flow. -/
theorem neg_log_weighted_stapled_second_variation_le_cramerRao
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 ≤ a)
    (β : ℝ) {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω)
    (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L) (t : ℝ)
    (e : Link4D Nf) (γ : ℝ → carrierRange L) (hγ : Continuous γ) (hγ0 : γ 0 = 1)
    {S : (Link4D Nf → carrierRange L) → ℝ} (hS : Continuous S)
    (dw dp : ℝ → (Link4D Nf → carrierRange L) → ℝ)
    (hdw_c : Continuous (Function.uncurry dw)) (hdp_c : Continuous (Function.uncurry dp))
    (hdw : ∀ (σ : ℝ) (U : Link4D Nf → carrierRange L), HasDerivAt
      (fun τ ↦ wilsonBoltzmann4D (matrixPlaq L) β (linkRightMul e (γ τ) U) *
        (ω (linkRightMul e (γ τ) U) *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            (linkRightMul e (γ τ) U) (coarseCurve L ℓ₀ V X t)))
      (dw σ U) σ)
    (hdp : ∀ (σ : ℝ) (U : Link4D Nf → carrierRange L), HasDerivAt
      (fun τ ↦ stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t (linkRightMul e (γ τ) U))
      (dp σ U) σ)
    (hscore : ∀ U, dw 0 U = wilsonBoltzmann4D (matrixPlaq L) β U *
      (ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t)) * S U) :
    ∃ D : ℝ,
      HasDerivAt
        (fun τ : ℝ ↦ -(a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X τ))
          (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) D t ∧
      D * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X t)) (fun U ↦ S U ^ 2) ≤
        a * entrySum (X.1 * (X.1 * 1)) *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                  (coarseCurve L ℓ₀ V X t)) (fun U ↦ S U ^ 2) -
          a ^ 2 * softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V X t)) (dp 0) ^ 2 := by
  have hs := continuous_matrixPlaq L
  have hκc : Continuous (fun U : Link4D Nf → carrierRange L ↦ ω U *
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t)) :=
    hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a _)
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
        (coarseCurve L ℓ₀ V X t) := fun U ↦
    mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U _)
  have hpc := continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t
  have hcr := softFibreMean_flowDeriv_sq_le_var_mul_scoreSq hs β e γ hγ hγ0 hκc hκpos hpc hS
    dw dp hdw_c hdp_c hdw hdp hscore
  have hmean := abs_softFibreMean_le hs β hκc hκpos
    (continuous_stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * (X.1 * 1)) t)
    (fun U ↦ abs_stapledFibrePair_le L ℓ₀ V X (X.1 * (X.1 * 1)) t U)
  have hS2 : 0 ≤ softFibreMean (carrierRange L) (matrixPlaq L) β
      (fun U ↦ ω U *
        stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
          (coarseCurve L ℓ₀ V X t)) (fun U ↦ S U ^ 2) := by
    unfold softFibreMean
    exact div_nonneg (WilsonTimeSymmetries4D.ymExpect4D_nonneg (carrierRange L) hs β Nf
      fun U ↦ mul_nonneg (hκpos U).le (sq_nonneg _))
      (ymExpect4D_pos_of_pos hs β hκc hκpos).le
  refine ⟨_, (hasDerivAt_weighted_stapled_first_variation_oneParam L (Nf := Nf) (Nc := Nc)
    a β hω hωpos ℓ₀ V X t).neg, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hmean).1 ha
  have h2 := mul_le_mul_of_nonneg_left hcr (sq_nonneg a)
  have h3 := mul_le_mul_of_nonneg_right h1 hS2
  nlinarith [h2, h3]

end

end Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D
