/-
  Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
  Two nested box integrals exchanged; the tower identity of two coupled boxes; the variance of
  a conditional mean is at most `ℓ^2 / (ℓ^2 + κ^2)` times the variance of the function.
-/
import Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
import Aperanton.LocalLipschitzL2PoincareOnBox4D
import Aperanton.ConditionalMeanLocalSlopeOnBox4D

/-!
# The one-step contraction of the variance of a conditional mean

Two boxes, coordinates `y` (dimension `D'`) and `x` (dimension `D`), with the joint density
`C y + A y x + E₀ x`. The fibre at `y` is `x ↦ A y x + E₀ x`; the potential of the law of `y`
is `C y + F_x[A y · + E₀]` (the free energy of the fibre); the potential of the law of `x` is
`E₀ x + F_y[C + A · x]`.

WHAT THE MODULE PROVES.

* `NBT0` (`boxIterIntegral_swap`, `exp_neg_boxFreeEnergy`, `continuous_condMean`,
  `continuous_fibreFreeEnergy`). Two nested box integrals of a jointly continuous function are
  exchanged (the box integral as a Lebesgue integral, Fubini on the compact product);
  `exp (-F[W])` is the integral of `exp (-W)`; a conditional mean and the free energy of a
  fibre are continuous in the parameter.
* `NBT1` (`boxIterIntegral_tower`, `boxProbExpect_tower`). THE TOWER IDENTITY: the mean over
  `y` of the conditional mean of `ψ (x)` is the mean of `ψ` over `x`.
* `NBT2` (`boxProbExpect_total_variance`). THE LAW OF TOTAL VARIANCE: the variance of `u (x)` is
  the mean over `y` of the conditional variance plus the variance of the conditional mean.
* `NBT3` (`condMean_variance_contraction`). THE ONE-STEP CONTRACTION. If the potential of the
  law of `y` and every fibre are midpoint convex with the modulus `κ`, and `A` has the cross
  constant `ℓ`, then for a continuous `u` bounded on the box:
  `Var_y (E_y u) ≤ ℓ^2 / (ℓ^2 + κ^2) * Var_x (u)`.

THE DOMAIN OF THE THEOREMS. Jointly continuous `A`, continuous `C`, `E₀`, `u`, on boxes
`[a, b]^D'`, `[a, b]^D` with `a < b`; in `NBT3` the two moduli are one number `κ > 0`, and
the factor `ℓ^2 / (ℓ^2 + κ^2)` is below one for every `κ > 0`.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D

namespace Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D

noncomputable section

/-! ## Section 0 (`NBT0`). The exchange of two nested box integrals -/

/-- **`NBT0` (`boxIterIntegral_swap`).** TWO NESTED BOX INTEGRALS OF A JOINTLY CONTINUOUS
    FUNCTION ARE EXCHANGED. -/
theorem boxIterIntegral_swap {a b : ℝ} (hab : a ≤ b) (D' D : ℕ)
    {K : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ}
    (hK : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ K p.1 p.2) :
    boxIterIntegral D' a b (fun y ↦ boxIterIntegral D a b (fun x ↦ K y x)) =
      boxIterIntegral D a b (fun x ↦ boxIterIntegral D' a b (fun y ↦ K y x)) := by
  have hy : ∀ y : Fin D' → ℝ, Continuous fun x : Fin D → ℝ ↦ K y x := fun y ↦
    hK.comp ((continuous_const (y := y)).prodMk continuous_id)
  have hx : ∀ x : Fin D → ℝ, Continuous fun y : Fin D' → ℝ ↦ K y x := fun x ↦
    hK.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hKs : Continuous fun p : (Fin D → ℝ) × (Fin D' → ℝ) ↦ K p.2 p.1 :=
    hK.comp (continuous_snd.prodMk continuous_fst)
  have ho1 : Continuous fun y : Fin D' → ℝ ↦ boxIterIntegral D a b (fun x ↦ K y x) :=
    continuous_boxIterIntegral_parameter D a b (F := fun y x ↦ K y x) hK
  have ho2 : Continuous fun x : Fin D → ℝ ↦ boxIterIntegral D' a b (fun y ↦ K y x) :=
    continuous_boxIterIntegral_parameter D' a b (F := fun x y ↦ K y x) hKs
  rw [boxIterIntegral_eq_setIntegral hab D' ho1, boxIterIntegral_eq_setIntegral hab D ho2]
  have e1 : (∫ y in boxSet D' a b, boxIterIntegral D a b (fun x ↦ K y x)) =
      ∫ y in boxSet D' a b, ∫ x in boxSet D a b, K y x :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      boxIterIntegral_eq_setIntegral hab D (hy y))
  have e2 : (∫ x in boxSet D a b, boxIterIntegral D' a b (fun y ↦ K y x)) =
      ∫ x in boxSet D a b, ∫ y in boxSet D' a b, K y x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      boxIterIntegral_eq_setIntegral hab D' (hx x))
  rw [e1, e2]
  have hKc : IsCompact (boxSet D' a b ×ˢ boxSet D a b) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hInt : IntegrableOn (fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ K p.1 p.2)
      (boxSet D' a b ×ˢ boxSet D a b) ((volume : Measure (Fin D' → ℝ)).prod volume) :=
    ContinuousOn.integrableOn_compact hKc hK.continuousOn
  have hInt' : Integrable (Function.uncurry K)
      (((volume : Measure (Fin D' → ℝ)).restrict (boxSet D' a b)).prod
        ((volume : Measure (Fin D → ℝ)).restrict (boxSet D a b))) := by
    rw [Measure.prod_restrict]
    exact hInt
  exact integral_integral_swap hInt'

/-- `exp (-F[W])` is the integral of `exp (-W)`. -/
theorem exp_neg_boxFreeEnergy {a b : ℝ} (hlt : a < b) {D : ℕ} {W : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) :
    Real.exp (-boxFreeEnergy D a b W) = boxIterIntegral D a b (fun x ↦ Real.exp (-W x)) := by
  unfold boxFreeEnergy
  rw [neg_neg, Real.exp_log (boxPartition_pos hlt hW)]

/-- A conditional mean is continuous in the parameter. -/
theorem continuous_condMean {a b : ℝ} (hlt : a < b) {D' D : ℕ}
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {E₀ ψ : (Fin D → ℝ) → ℝ}
    (hA : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ A p.1 p.2) (hE : Continuous E₀)
    (hψ : Continuous ψ) :
    Continuous fun y : Fin D' → ℝ ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) ψ := by
  have hjd : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦
      Real.exp (-(A p.1 p.2 + E₀ p.2)) :=
    Real.continuous_exp.comp (hA.add (hE.comp continuous_snd)).neg
  have hjn : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦
      ψ p.2 * Real.exp (-(A p.1 p.2 + E₀ p.2)) := (hψ.comp continuous_snd).mul hjd
  have hn : Continuous fun y : Fin D' → ℝ ↦
      boxIterIntegral D a b (fun x ↦ ψ x * Real.exp (-(A y x + E₀ x))) :=
    continuous_boxIterIntegral_parameter D a b
      (F := fun y x ↦ ψ x * Real.exp (-(A y x + E₀ x))) hjn
  have hd : Continuous fun y : Fin D' → ℝ ↦
      boxIterIntegral D a b (fun x ↦ Real.exp (-(A y x + E₀ x))) :=
    continuous_boxIterIntegral_parameter D a b
      (F := fun y x ↦ Real.exp (-(A y x + E₀ x))) hjd
  exact hn.div hd (fun y ↦ (boxPartition_pos hlt
    ((hA.comp ((continuous_const (y := y)).prodMk continuous_id)).add hE)).ne')

/-- The free energy of a fibre is continuous in the parameter. -/
theorem continuous_fibreFreeEnergy {a b : ℝ} (hlt : a < b) {D' D : ℕ}
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {E₀ : (Fin D → ℝ) → ℝ}
    (hA : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ A p.1 p.2) (hE : Continuous E₀) :
    Continuous fun y : Fin D' → ℝ ↦ boxFreeEnergy D a b (fun x ↦ A y x + E₀ x) := by
  have hjd : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦
      Real.exp (-(A p.1 p.2 + E₀ p.2)) :=
    Real.continuous_exp.comp (hA.add (hE.comp continuous_snd)).neg
  have hd : Continuous fun y : Fin D' → ℝ ↦
      boxIterIntegral D a b (fun x ↦ Real.exp (-(A y x + E₀ x))) :=
    continuous_boxIterIntegral_parameter D a b
      (F := fun y x ↦ Real.exp (-(A y x + E₀ x))) hjd
  exact (hd.log (fun y ↦ (boxPartition_pos hlt
    ((hA.comp ((continuous_const (y := y)).prodMk continuous_id)).add hE)).ne')).neg

/-! ## Section 1 (`NBT1`). The tower identity -/

/-- **`NBT1` (`boxIterIntegral_tower`).** The integral over `y` of the conditional mean of
    `ψ (x)` against the weight of the law of `y` is the integral over `x` of `ψ` against the
    weight of the law of `x`. -/
theorem boxIterIntegral_tower {a b : ℝ} (hlt : a < b) {D' D : ℕ}
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {C : (Fin D' → ℝ) → ℝ} {E₀ ψ : (Fin D → ℝ) → ℝ}
    (hA : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ A p.1 p.2) (hC : Continuous C)
    (hE : Continuous E₀) (hψ : Continuous ψ) :
    boxIterIntegral D' a b (fun y ↦
        boxProbExpect D a b (fun x ↦ A y x + E₀ x) ψ *
          Real.exp (-(C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x)))) =
      boxIterIntegral D a b (fun x ↦
        ψ x * Real.exp (-(E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x)))) := by
  have hWy : ∀ y : Fin D' → ℝ, Continuous fun x : Fin D → ℝ ↦ A y x + E₀ x := fun y ↦
    (hA.comp ((continuous_const (y := y)).prodMk continuous_id)).add hE
  have hWx : ∀ x : Fin D → ℝ, Continuous fun y : Fin D' → ℝ ↦ C y + A y x := fun x ↦
    hC.add (hA.comp (continuous_id.prodMk (continuous_const (y := x))))
  have hL : (fun y : Fin D' → ℝ ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) ψ *
        Real.exp (-(C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x)))) =
      fun y ↦ boxIterIntegral D a b (fun x ↦
        Real.exp (-C y) * (ψ x * Real.exp (-(A y x + E₀ x)))) := by
    funext y
    have hcN : Continuous fun x : Fin D → ℝ ↦ ψ x * Real.exp (-(A y x + E₀ x)) :=
      hψ.mul (Real.continuous_exp.comp (hWy y).neg)
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
        Z = boxIterIntegral D a b (fun x ↦ Real.exp (-(A y x + E₀ x))) := ⟨_, rfl⟩
    obtain ⟨Nn, hNn⟩ : ∃ Nn : ℝ,
        Nn = boxIterIntegral D a b (fun x ↦ ψ x * Real.exp (-(A y x + E₀ x))) := ⟨_, rfl⟩
    have hZne : Z ≠ 0 := by
      rw [hZ]
      exact (boxPartition_pos hlt (hWy y)).ne'
    have e1 : boxProbExpect D a b (fun x ↦ A y x + E₀ x) ψ = Nn / Z := by
      rw [hNn, hZ]
      rfl
    have e2 : Real.exp (-(C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))) =
        Real.exp (-C y) * Z := by
      rw [neg_add, Real.exp_add, exp_neg_boxFreeEnergy hlt (hWy y), ← hZ]
    rw [boxIterIntegral_const_mul' hlt.le D (Real.exp (-C y)) hcN, ← hNn, e1, e2]
    field_simp
  rw [hL]
  have hKc : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦
      Real.exp (-C p.1) * (ψ p.2 * Real.exp (-(A p.1 p.2 + E₀ p.2))) :=
    (Real.continuous_exp.comp (hC.comp continuous_fst).neg).mul
      ((hψ.comp continuous_snd).mul
        (Real.continuous_exp.comp (hA.add (hE.comp continuous_snd)).neg))
  rw [boxIterIntegral_swap hlt.le D' D
    (K := fun y x ↦ Real.exp (-C y) * (ψ x * Real.exp (-(A y x + E₀ x)))) hKc]
  refine congrArg (boxIterIntegral D a b) (funext fun x ↦ ?_)
  have e : (fun y : Fin D' → ℝ ↦ Real.exp (-C y) * (ψ x * Real.exp (-(A y x + E₀ x)))) =
      fun y ↦ (ψ x * Real.exp (-E₀ x)) * Real.exp (-(C y + A y x)) := by
    funext y
    have e1 : Real.exp (-(A y x + E₀ x)) = Real.exp (-A y x) * Real.exp (-E₀ x) := by
      rw [neg_add, Real.exp_add]
    have e2 : Real.exp (-(C y + A y x)) = Real.exp (-C y) * Real.exp (-A y x) := by
      rw [neg_add, Real.exp_add]
    rw [e1, e2]
    ring
  have hcx : Continuous fun y : Fin D' → ℝ ↦ Real.exp (-(C y + A y x)) :=
    Real.continuous_exp.comp (hWx x).neg
  calc boxIterIntegral D' a b
        (fun y ↦ Real.exp (-C y) * (ψ x * Real.exp (-(A y x + E₀ x))))
      = boxIterIntegral D' a b
          (fun y ↦ (ψ x * Real.exp (-E₀ x)) * Real.exp (-(C y + A y x))) := by rw [e]
    _ = (ψ x * Real.exp (-E₀ x)) *
          boxIterIntegral D' a b (fun y ↦ Real.exp (-(C y + A y x))) :=
        boxIterIntegral_const_mul' hlt.le D' (ψ x * Real.exp (-E₀ x)) hcx
    _ = (ψ x * Real.exp (-E₀ x)) *
          Real.exp (-boxFreeEnergy D' a b (fun y ↦ C y + A y x)) :=
        congrArg (fun v : ℝ ↦ (ψ x * Real.exp (-E₀ x)) * v)
          (exp_neg_boxFreeEnergy hlt (hWx x)).symm
    _ = ψ x * Real.exp (-(E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))) := by
        rw [neg_add, Real.exp_add, mul_assoc]

/-- **`NBT1`, the means (`boxProbExpect_tower`).** THE TOWER IDENTITY. -/
theorem boxProbExpect_tower {a b : ℝ} (hlt : a < b) {D' D : ℕ}
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {C : (Fin D' → ℝ) → ℝ} {E₀ ψ : (Fin D → ℝ) → ℝ}
    (hA : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ A p.1 p.2) (hC : Continuous C)
    (hE : Continuous E₀) (hψ : Continuous ψ) :
    boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
        (fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) ψ) =
      boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x)) ψ := by
  have hWy : ∀ y : Fin D' → ℝ, Continuous fun x : Fin D → ℝ ↦ A y x + E₀ x := fun y ↦
    (hA.comp ((continuous_const (y := y)).prodMk continuous_id)).add hE
  have hnum := boxIterIntegral_tower hlt hA hC hE hψ
  have hden := boxIterIntegral_tower hlt hA hC hE (ψ := fun _ ↦ (1 : ℝ)) continuous_const
  have e1 : (fun y : Fin D' → ℝ ↦
        boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun _ ↦ (1 : ℝ)) *
          Real.exp (-(C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x)))) =
      fun y ↦ Real.exp (-(C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))) := by
    funext y
    rw [boxProbExpect_const hlt (hWy y), one_mul]
  have e2 : (fun x : Fin D → ℝ ↦
        (1 : ℝ) * Real.exp (-(E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x)))) =
      fun x ↦ Real.exp (-(E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))) := by
    funext x
    rw [one_mul]
  rw [e1, e2] at hden
  exact congrArg₂ (fun u v : ℝ ↦ u / v) hnum hden

/-! ## Section 2 (`NBT2`). The law of total variance -/

/-- **`NBT2` (`boxProbExpect_total_variance`).** THE LAW OF TOTAL VARIANCE. -/
theorem boxProbExpect_total_variance {a b : ℝ} (hlt : a < b) {D' D : ℕ}
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {C : (Fin D' → ℝ) → ℝ} {E₀ u : (Fin D → ℝ) → ℝ}
    (hA : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ A p.1 p.2) (hC : Continuous C)
    (hE : Continuous E₀) (hu : Continuous u) :
    boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
          (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
          u) ^ 2 =
      boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
          (fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
            (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) +
        (boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
            (fun y ↦ (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) -
          (boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
            (fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) u)) ^ 2) := by
  have hu2 : Continuous fun x : Fin D → ℝ ↦ u x ^ 2 := hu.pow 2
  have hV : Continuous fun y : Fin D' → ℝ ↦
      C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x) :=
    hC.add (continuous_fibreFreeEnergy hlt hA hE)
  have hF : Continuous fun y : Fin D' → ℝ ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) u :=
    continuous_condMean hlt hA hE hu
  have hF2 : Continuous fun y : Fin D' → ℝ ↦
      boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) :=
    continuous_condMean hlt hA hE hu2
  have hFs : Continuous fun y : Fin D' → ℝ ↦
      (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2 := hF.pow 2
  have t1 := boxProbExpect_tower hlt hA hC hE hu
  have t2 := boxProbExpect_tower hlt hA hC hE hu2
  rw [← t1, ← t2,
    boxProbExpect_sub
      (φ := fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2))
      (ψ := fun y ↦ (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) hV hF2 hFs]
  ring

/-! ## Section 3 (`NBT3`). The one-step contraction -/

/-- **`NBT3` (`condMean_variance_contraction`).** THE VARIANCE OF A CONDITIONAL MEAN IS AT MOST
    `ℓ^2 / (ℓ^2 + κ^2)` TIMES THE VARIANCE OF THE FUNCTION. -/
theorem condMean_variance_contraction {a b κ ℓ Bu : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) {D' D : ℕ} {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {C : (Fin D' → ℝ) → ℝ}
    {E₀ u : (Fin D → ℝ) → ℝ}
    (hA : Continuous fun p : (Fin D' → ℝ) × (Fin D → ℝ) ↦ A p.1 p.2) (hC : Continuous C)
    (hE : Continuous E₀) (hu : Continuous u)
    (hν : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      C (fun j ↦ (y j + y' j) / 2) +
          boxFreeEnergy D a b (fun x ↦ A (fun j ↦ (y j + y' j) / 2) x + E₀ x) ≤
        ((C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x)) +
            (C y' + boxFreeEnergy D a b (fun x ↦ A y' x + E₀ x))) / 2 -
          (κ / 8) * ∑ j : Fin D', (y j - y' j) ^ 2)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ x x' : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A y (fun i ↦ (x i + x' i) / 2) + E₀ (fun i ↦ (x i + x' i) / 2) ≤
        ((A y x + E₀ x) + (A y x' + E₀ x')) / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hX : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hub : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |u x| ≤ Bu) :
    boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
          (fun y ↦ (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) -
        (boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
          (fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) u)) ^ 2 ≤
      ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2) *
        (boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
            (fun x ↦ u x ^ 2) -
          (boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
            u) ^ 2) := by
  have hWy : ∀ y : Fin D' → ℝ, Continuous fun x : Fin D → ℝ ↦ A y x + E₀ x := fun y ↦
    (hA.comp ((continuous_const (y := y)).prodMk continuous_id)).add hE
  have hu2 : Continuous fun x : Fin D → ℝ ↦ u x ^ 2 := hu.pow 2
  have hV : Continuous fun y : Fin D' → ℝ ↦
      C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x) :=
    hC.add (continuous_fibreFreeEnergy hlt hA hE)
  have hF : Continuous fun y : Fin D' → ℝ ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) u :=
    continuous_condMean hlt hA hE hu
  have hF2 : Continuous fun y : Fin D' → ℝ ↦
      boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) :=
    continuous_condMean hlt hA hE hu2
  have hcv : Continuous fun y : Fin D' → ℝ ↦
      boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2 := hF2.sub (hF.pow 2)
  have hΓc : Continuous fun y : Fin D' → ℝ ↦ ℓ ^ 2 / κ *
      (boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) := continuous_const.mul hcv
  -- the conditional variance is nonnegative
  have hv0 : ∀ y : Fin D' → ℝ, 0 ≤
      boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2 := by
    intro y
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = boxProbExpect D a b (fun x ↦ A y x + E₀ x) u := ⟨_, rfl⟩
    have hcc : Continuous fun x : Fin D → ℝ ↦ (u x - m) ^ 2 :=
      (hu.sub continuous_const).pow 2
    have h := boxProbExpect_nonneg hlt (hWy y) (φ := fun x ↦ (u x - m) ^ 2) hcc
      (fun x _ ↦ sq_nonneg (u x - m))
    rw [boxProbExpect_centered_sq hlt (hWy y) hu m hm] at h
    rw [← hm]
    exact h
  have hΓ0 : ∀ y : Fin D' → ℝ, 0 ≤ ℓ ^ 2 / κ *
      (boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) := fun y ↦
    mul_nonneg (div_nonneg (sq_nonneg ℓ) hκ.le) (hv0 y)
  -- the conditional mean is bounded
  have hFb : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      |boxProbExpect D a b (fun x ↦ A y x + E₀ x) u| ≤ Bu := by
    intro y _
    rw [abs_le]
    constructor
    · have h := boxProbExpect_mono hlt (hWy y) (φ := fun _ ↦ -Bu) (ψ := u) continuous_const hu
        (fun x hx ↦ (abs_le.mp (hub x hx)).1)
      rwa [boxProbExpect_const hlt (hWy y)] at h
    · have h := boxProbExpect_mono hlt (hWy y) (φ := u) (ψ := fun _ ↦ Bu) hu continuous_const
        (fun x hx ↦ (abs_le.mp (hub x hx)).2)
      rwa [boxProbExpect_const hlt (hWy y)] at h
  -- the variance of the conditional mean, by the bound with the mean squared slope
  have h1 := boxProbExpect_variance_le_of_local_lipschitz
    (M := condMeanSlopeConst D' a b κ ℓ Bu) (BF := Bu)
    (V := fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
    (F := fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) u)
    (Γ := fun y ↦ ℓ ^ 2 / κ *
      (boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2))
    hlt hκ hV hF hΓc hΓ0 hν
    (fun y y' hy hy' ↦ condMean_local_slope hlt hκ hℓ hWy hu hsc hX hub y y' hy hy') hFb
  rw [boxProbExpect_const_mul
    (φ := fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
      (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) hV hcv (ℓ ^ 2 / κ)] at h1
  have h2 := boxProbExpect_total_variance hlt hA hC hE hu
  obtain ⟨Vf, hVf⟩ : ∃ Vf : ℝ, Vf =
      boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
          (fun y ↦ (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) -
        (boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
          (fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) u)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Wm, hWm⟩ : ∃ Wm : ℝ, Wm =
      boxProbExpect D' a b (fun y ↦ C y + boxFreeEnergy D a b (fun x ↦ A y x + E₀ x))
        (fun y ↦ boxProbExpect D a b (fun x ↦ A y x + E₀ x) (fun x ↦ u x ^ 2) -
          (boxProbExpect D a b (fun x ↦ A y x + E₀ x) u) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Vx, hVx⟩ : ∃ Vx : ℝ, Vx =
      boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
          (fun x ↦ u x ^ 2) -
        (boxProbExpect D a b (fun x ↦ E₀ x + boxFreeEnergy D' a b (fun y ↦ C y + A y x))
          u) ^ 2 := ⟨_, rfl⟩
  rw [← hVf, ← hWm] at h1
  rw [← hVx, ← hWm, ← hVf] at h2
  rw [← hVf, ← hVx]
  have hpos : 0 < ℓ ^ 2 + κ ^ 2 := by positivity
  have e : ℓ ^ 2 / κ * Wm / κ = ℓ ^ 2 * Wm / κ ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (pow_pos hκ 2)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith [h1, h2]

end

end Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
