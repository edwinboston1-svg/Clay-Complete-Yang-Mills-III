/-
  Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
  The lift law on the lattice, under the Haar measure of the fine links. The free energy of a
  potential of the fine configuration is unchanged by every move of the configuration that
  preserves the Haar measure of the links. Along a time and any curve of such moves, the first
  variation of the free energy is the fibre mean of the joint derivative and the response of
  that mean is the fibre mean of the second joint derivative minus the fibre variance of the
  first, with no face term.
-/
import Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

set_option linter.style.header false

/-!
# The lift law under the Haar measure of the links, along any curve of moves

## What it binds

The product Haar measure `linkHaar4D` of the fine links, Wilson's expectation `ymExpect4D`,
the fibre mean `softFibreMean` and the fibre variance `softFibreVar` under a continuous
positive weight (roots 978, 986, 987), Wilson's weight `wilsonBoltzmann4D` and the partition
function `wilsonPartition4D`.

## What the module proves

* `LLH0` (`configRightMul`, `measurePreserving_configRightMul_linkHaar4D`,
  `integral_comp_of_measurePreserving`). A MOVE THAT PRESERVES THE HAAR MEASURE: the Haar
  integral of a continuous function is unchanged by it; multiplying every fine link `e` on the
  right by `g e` is such a move.
* `LLH1` (`haarFreeEnergy`, `haarFibreMean`, `haarFreeEnergy_comp_of_measurePreserving`,
  `haarFibreMean_comp_of_measurePreserving`, `haarFibreMean_eq_softFibreMean`,
  `softFibreMean_eq_haarFibreMean`). THE FREE ENERGY AND THE FIBRE MEAN OF A POTENTIAL UNDER
  THE HAAR MEASURE are unchanged by such a move; the fibre mean under a positive weight `κ`
  and Wilson's measure is the fibre mean of the potential `−log (wilsonBoltzmann4D · κ)`.
* `LLH2` (`hasDerivAt_haarFreeEnergy_lift`). THE FIRST VARIATION ALONG A LIFT: for a potential
  `Φ τ U` and a curve `T` of continuous moves that preserve the Haar measure, with `T 0` the
  identity, FROM the derivative `Ψ₁` in `k` of the moved potential `Φ (t + k) (T k U)`, the
  free energy has at `t` the derivative the fibre mean of `Ψ₁ 0`.
* `LLH3` (`hasDerivAt_haarFibreMean_jointDerivative_lift`,
  `haarFibreMean_jointDerivative_response_le`). THE RESPONSE OF THE MEAN OF THE JOINT
  DERIVATIVE: FROM the joint derivative `J` of the potential and the joint derivative `J₂` of
  `J` along the moves, the fibre mean of `J` has at `t` the derivative
  `E[J₂] − (E[J²] − E[J]²)`; it is at most `E[J₂]`.
* `LLH4` (`haarFibreMean_flowDerivative_eq_zero`). THE SCHWINGER-DYSON IDENTITY ALONG ANY
  CURVE OF MOVES: the fibre mean of the derivative of the potential along the curve is `0`.
* `LLH5` (`hasDerivAt_movedAlong_of_flow`, `configRightMul_add`). FOR A ONE-PARAMETER CURVE
  (`T (k + r) = T r ∘ T k`) the derivative of the moved potential at every `k` is the joint
  derivative at the moved point: the hypotheses of `LLH2`, `LLH3` follow from the derivative
  at `0`.
* `LLH6` (`wilsonPotential`, `hasDerivAt_neg_log_ymExpect4D_lift`,
  `hasDerivAt_softFibreMean_jointDerivative_lift`). THE LAW UNDER WILSON'S MEASURE: for a
  positive weight `κ τ`, `−log (ymExpect4D (κ τ))` has the derivative
  `softFibreMean (κ t) (Ψ₁ 0)` and the fibre mean of `J` the derivative
  `softFibreMean (κ t) (J₂ t) − softFibreVar (κ t) (J t)`.

## How it meets the other roots

Roots 978, 979, 986, 987 differentiate the integrated slice in a coarse link with the fine
configuration held: the curve `T = id`. Roots 991 to 994 hold the same law on a chart box, where
every coordinate has two face terms. Under the Haar measure of the links the translation of any
set of fine links is measure preserving (on the right here; on the left for one link in
`measurePreserving_linkMul`), so the law holds with no face term and with any lift of the
coarse direction. Part (d1) of the rung tool (Task B1 of the plan of the seven statements)
reads the stiffness of the integrated slice in a coarse direction: by `LLH3` it is the fibre
mean of the second joint derivative along a lift minus the fibre variance of the first. The
count read from root 961 stays seven.

## Its strength

Identities and one sign. The derivative data `Ψ₁`, `J`, `J₂` are hypotheses, continuous in the
configuration and bounded uniformly in the time and the configuration. No statement of the
module computes the joint derivative of Wilson's action or of the stapled kernel, and none
bounds the variance from above.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every box with nonzero
sides, every curve of continuous moves that preserve the Haar measure of the links with the
identity at `0`, every time; `LLH6` at every coupling and every continuous positive weight.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

noncomputable section

/-! ## Section 0 (`LLH0`). Moves that preserve the Haar measure of the links -/

/-- The right move of a configuration `U` by a configuration `g`: every link `e` is multiplied
    on the right by `g e`. -/
def configRightMul {G : Type*} [Mul G] {N : Fin 4 → ℕ} (g U : Link4D N → G) : Link4D N → G :=
  fun e ↦ U e * g e

theorem configRightMul_apply {G : Type*} [Mul G] {N : Fin 4 → ℕ} (g U : Link4D N → G)
    (e : Link4D N) : configRightMul g U e = U e * g e := rfl

/-- The right move by the unit configuration moves nothing. -/
theorem configRightMul_one {G : Type*} [Group G] {N : Fin 4 → ℕ} (U : Link4D N → G) :
    configRightMul (fun _ ↦ (1 : G)) U = U := by
  funext e
  change U e * (1 : G) = U e
  exact mul_one _

/-- Two right moves compose to the right move by the product. -/
theorem configRightMul_configRightMul {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (g h U : Link4D N → G) :
    configRightMul h (configRightMul g U) = configRightMul (fun e ↦ g e * h e) U := by
  funext e
  change U e * g e * h e = U e * (g e * h e)
  exact mul_assoc _ _ _

theorem continuous_configRightMul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} (g : Link4D N → G) :
    Continuous (configRightMul g : (Link4D N → G) → (Link4D N → G)) :=
  continuous_pi fun e ↦ (continuous_apply e).mul continuous_const

/-- **`LLH0` (`measurePreserving_configRightMul_linkHaar4D`).** The right move of a
    configuration preserves the Haar measure of the links. -/
theorem measurePreserving_configRightMul_linkHaar4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (g : Link4D N → G) :
    MeasurePreserving (configRightMul g) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (configRightMul g : (Link4D N → G) → (Link4D N → G)) :=
    (continuous_configRightMul g).measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS)]
  have hpre : (configRightMul g) ⁻¹' (Set.univ.pi S) =
      Set.univ.pi (fun e : Link4D N ↦ (fun u : G ↦ 1 * u * g e) ⁻¹' (S e)) := by
    ext U
    rw [Set.mem_preimage, Set.mem_pi, Set.mem_pi]
    constructor
    · intro h e he
      simpa [configRightMul] using h e he
    · intro h e he
      simpa [configRightMul] using h e he
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact (measurePreserving_bilateral_mul G (1 : G) (g e)).measure_preimage
    (hS e).nullMeasurableSet

/-- **`LLH0` (`integral_comp_of_measurePreserving`).** The Haar integral of a continuous
    function of the configuration is unchanged by a move that preserves the Haar measure. -/
theorem integral_comp_of_measurePreserving
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {T₀ : (Link4D N → G) → (Link4D N → G)}
    (hT : MeasurePreserving T₀ (linkHaar4D G N) (linkHaar4D G N))
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    (∫ U : Link4D N → G, F (T₀ U) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
  have hmap : (∫ V : Link4D N → G, F V ∂(Measure.map T₀ (linkHaar4D G N))) =
      ∫ U : Link4D N → G, F (T₀ U) ∂(linkHaar4D G N) :=
    integral_map hT.measurable.aemeasurable
      (by rw [hT.map_eq]; exact hF.aestronglyMeasurable)
  rw [hT.map_eq] at hmap
  exact hmap.symm

/-! ## Section 1 (`LLH1`). The free energy and the fibre mean under the Haar measure -/

/-- The free energy of a potential `Φ` of the fine configuration under the Haar measure of
    the links: `−log ∫ exp (−Φ)`. -/
def haarFreeEnergy {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (Φ : (Link4D N → G) → ℝ) : ℝ :=
  -Real.log (∫ U : Link4D N → G, Real.exp (-Φ U) ∂(linkHaar4D G N))

/-- The fibre mean of `A` under the weight `exp (−Φ)` and the Haar measure of the links. -/
def haarFibreMean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (Φ A : (Link4D N → G) → ℝ) : ℝ :=
  (∫ U : Link4D N → G, Real.exp (-Φ U) * A U ∂(linkHaar4D G N)) /
    ∫ U : Link4D N → G, Real.exp (-Φ U) ∂(linkHaar4D G N)

/-- **`LLH1` (`haarFreeEnergy_comp_of_measurePreserving`).** The free energy of a potential
    is unchanged by a move that preserves the Haar measure. -/
theorem haarFreeEnergy_comp_of_measurePreserving
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {T₀ : (Link4D N → G) → (Link4D N → G)}
    (hT : MeasurePreserving T₀ (linkHaar4D G N) (linkHaar4D G N))
    {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) :
    haarFreeEnergy (fun U ↦ Φ (T₀ U)) = haarFreeEnergy Φ :=
  congrArg (fun x : ℝ ↦ -Real.log x)
    (integral_comp_of_measurePreserving hT (F := fun U ↦ Real.exp (-Φ U))
      (Real.continuous_exp.comp hΦ.neg))

/-- **`LLH1` (`haarFibreMean_comp_of_measurePreserving`).** The fibre mean of a moved
    observable under the moved potential is the fibre mean of the observable under the
    potential. -/
theorem haarFibreMean_comp_of_measurePreserving
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {T₀ : (Link4D N → G) → (Link4D N → G)}
    (hT : MeasurePreserving T₀ (linkHaar4D G N) (linkHaar4D G N))
    {Φ A : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) (hA : Continuous A) :
    haarFibreMean (fun U ↦ Φ (T₀ U)) (fun U ↦ A (T₀ U)) = haarFibreMean Φ A := by
  have h1 : (∫ U : Link4D N → G, Real.exp (-Φ (T₀ U)) * A (T₀ U) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, Real.exp (-Φ U) * A U ∂(linkHaar4D G N) :=
    integral_comp_of_measurePreserving hT (F := fun U ↦ Real.exp (-Φ U) * A U)
      ((Real.continuous_exp.comp hΦ.neg).mul hA)
  have h2 : (∫ U : Link4D N → G, Real.exp (-Φ (T₀ U)) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, Real.exp (-Φ U) ∂(linkHaar4D G N) :=
    integral_comp_of_measurePreserving hT (F := fun U ↦ Real.exp (-Φ U))
      (Real.continuous_exp.comp hΦ.neg)
  change (∫ U : Link4D N → G, Real.exp (-Φ (T₀ U)) * A (T₀ U) ∂(linkHaar4D G N)) /
      (∫ U : Link4D N → G, Real.exp (-Φ (T₀ U)) ∂(linkHaar4D G N)) =
    (∫ U : Link4D N → G, Real.exp (-Φ U) * A U ∂(linkHaar4D G N)) /
      ∫ U : Link4D N → G, Real.exp (-Φ U) ∂(linkHaar4D G N)
  rw [h1, h2]

/-- **`LLH1` (`haarFibreMean_eq_softFibreMean`).** The fibre mean under the Haar measure is
    the fibre mean at the coupling `0` under the weight `1 · exp (−1 · Φ)`. -/
theorem haarFibreMean_eq_softFibreMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (Φ A : (Link4D N → G) → ℝ) :
    haarFibreMean Φ A =
      softFibreMean G s 0 (fun U ↦ (1 : ℝ) * Real.exp ((-1) * Φ U)) A := by
  unfold haarFibreMean softFibreMean
  rw [ymExpect4D_zero_eq_integral, ymExpect4D_zero_eq_integral]
  simp only [one_mul, neg_one_mul]

/-- The fibre mean of a constant is the constant. -/
theorem haarFibreMean_const
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ)
    (c : ℝ) : haarFibreMean Φ (fun _ ↦ c) = c := by
  have hpos : 0 < ∫ U : Link4D N → G, Real.exp (-Φ U) ∂(linkHaar4D G N) :=
    integral_linkHaar4D_pos (Real.continuous_exp.comp hΦ.neg) (fun U ↦ Real.exp_pos _)
  change (∫ U : Link4D N → G, Real.exp (-Φ U) * c ∂(linkHaar4D G N)) /
      (∫ U : Link4D N → G, Real.exp (-Φ U) ∂(linkHaar4D G N)) = c
  rw [integral_mul_const, div_eq_iff hpos.ne']
  exact mul_comm _ _

/-- The fibre variance under the Haar measure is not negative. -/
theorem haarFibreVar_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ A : (Link4D N → G) → ℝ} (hΦ : Continuous Φ)
    (hA : Continuous A) :
    0 ≤ haarFibreMean Φ (fun U ↦ A U ^ 2) - haarFibreMean Φ A ^ 2 := by
  rw [haarFibreMean_eq_softFibreMean (fun _ ↦ (0 : ℝ)) Φ (fun U ↦ A U ^ 2),
    haarFibreMean_eq_softFibreMean (fun _ ↦ (0 : ℝ)) Φ A]
  exact softFibreVar_nonneg (G := G) (N := N) (s := fun _ ↦ (0 : ℝ)) continuous_const 0
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hΦ)))
    (fun U ↦ mul_pos one_pos (Real.exp_pos _)) hA

/-- **`LLH1` (`softFibreMean_eq_haarFibreMean`).** The fibre mean under a positive weight `κ`
    and Wilson's measure is the fibre mean under the Haar measure of the potential
    `−log (wilsonBoltzmann4D · κ)`. -/
theorem softFibreMean_eq_haarFibreMean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (A : (Link4D N → G) → ℝ) :
    softFibreMean G s β κ A =
      haarFibreMean (fun U ↦ -Real.log (wilsonBoltzmann4D s β U * κ U)) A := by
  have hZ : wilsonPartition4D G s β N ≠ 0 := (wilsonPartition4D_pos G hs β N).ne'
  have hY : 0 < ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * κ U ∂(linkHaar4D G N) :=
    integral_linkHaar4D_pos ((continuous_wilsonBoltzmann4D G hs β).mul hκ)
      (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U))
  have hexp : ∀ U : Link4D N → G,
      Real.exp (-(-Real.log (wilsonBoltzmann4D s β U * κ U))) =
        wilsonBoltzmann4D s β U * κ U := fun U ↦ by
    rw [neg_neg, Real.exp_log (mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U))]
  unfold softFibreMean ymExpect4D haarFibreMean
  simp only [hexp]
  rw [div_eq_div_iff (div_ne_zero hY.ne' hZ) hY.ne']
  simp only [mul_assoc]
  ring

/-! ## Section 2 (`LLH2`). The first variation along a lift -/

/-- The function `Φ` at the time `t + k` at the configuration moved by `T k`. -/
def movedAlong {G : Type*} {N : Fin 4 → ℕ} (Φ : ℝ → (Link4D N → G) → ℝ)
    (T : ℝ → (Link4D N → G) → (Link4D N → G)) (t k : ℝ) (U : Link4D N → G) : ℝ :=
  Φ (t + k) (T k U)

theorem movedAlong_apply {G : Type*} {N : Fin 4 → ℕ} (Φ : ℝ → (Link4D N → G) → ℝ)
    (T : ℝ → (Link4D N → G) → (Link4D N → G)) (t k : ℝ) (U : Link4D N → G) :
    movedAlong Φ T t k U = Φ (t + k) (T k U) := rfl

/-- At `k = 0` the moved function is the function at the time `t`. -/
theorem movedAlong_zero {G : Type*} {N : Fin 4 → ℕ} {Φ : ℝ → (Link4D N → G) → ℝ}
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hT0 : ∀ U, T 0 U = U) (t : ℝ) :
    movedAlong Φ T t 0 = Φ t := by
  funext U
  change Φ (t + 0) (T 0 U) = Φ t U
  rw [add_zero, hT0]

/-- A function of the time whose translate by `t` has a derivative at `0` has that derivative
    at `t`. -/
theorem hasDerivAt_of_translate {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivAt (fun k : ℝ ↦ f (t + k)) f' 0) : HasDerivAt f f' t := by
  have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := (hasDerivAt_id t).sub_const t
  have h0 : HasDerivAt (fun k : ℝ ↦ f (t + k)) f' ((fun τ : ℝ ↦ τ - t) t) := by
    change HasDerivAt (fun k : ℝ ↦ f (t + k)) f' (t - t)
    rw [sub_self]
    exact h
  have h1 : HasDerivAt ((fun k : ℝ ↦ f (t + k)) ∘ fun τ : ℝ ↦ τ - t) (f' * 1) t :=
    HasDerivAt.comp t h0 hsub
  refine (h1.congr_deriv (mul_one f')).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  change f τ = f (t + (τ - t))
  rw [(show t + (τ - t) = τ by ring)]

/-- **`LLH2` (`hasDerivAt_haarFreeEnergy_lift`).** THE FIRST VARIATION ALONG A LIFT: FROM the
    derivative `Ψ₁` in `k` of the moved potential `Φ (t + k) (T k U)`, the free energy has at
    `t` the derivative the fibre mean of `Ψ₁ 0`. -/
theorem hasDerivAt_haarFreeEnergy_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ : ℝ → (Link4D N → G) → ℝ}
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G N) (linkHaar4D G N))
    (hT0 : ∀ U, T 0 U = U) (hΦ : ∀ t, Continuous (Φ t))
    {Ψ₁ : ℝ → (Link4D N → G) → ℝ} (hΨ₁ : ∀ k, Continuous (Ψ₁ k)) {C0 C1 : ℝ}
    (hC0 : ∀ t U, |Φ t U| ≤ C0) (hC1 : ∀ k U, |Ψ₁ k U| ≤ C1) (t : ℝ)
    (hd : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong Φ T t h U) (Ψ₁ k U) k) :
    HasDerivAt (fun τ : ℝ ↦ haarFreeEnergy (Φ τ)) (haarFibreMean (Φ t) (Ψ₁ 0)) t := by
  have hΨc : ∀ k, Continuous (movedAlong Φ T t k) := fun k ↦ (hΦ (t + k)).comp (hTc k)
  have hlog := hasDerivAt_log_fibreWeight (G := G) (N := N) (s := fun _ ↦ (0 : ℝ))
    continuous_const 0 (-1) (κ₀ := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ one_pos)
    (f := movedAlong Φ T t) (f1 := Ψ₁) hΨc hΨ₁ (fun k U ↦ hC0 (t + k) (T k U)) hC1 hd 0
  have hneg : HasDerivAt (fun k : ℝ ↦ -Real.log (ymExpect4D G (fun _ ↦ (0 : ℝ)) 0 N
        (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t k U))))
      (-((-1 : ℝ) * softFibreMean G (fun _ ↦ (0 : ℝ)) 0
        (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t 0 U)) (Ψ₁ 0))) 0 := hlog.neg
  have hval : -((-1 : ℝ) * softFibreMean G (fun _ ↦ (0 : ℝ)) 0
        (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t 0 U)) (Ψ₁ 0)) =
      haarFibreMean (Φ t) (Ψ₁ 0) := by
    rw [haarFibreMean_eq_softFibreMean (fun _ ↦ (0 : ℝ)) (Φ t) (Ψ₁ 0), movedAlong_zero hT0 t]
    ring
  have hfun : ∀ k : ℝ, haarFreeEnergy (Φ (t + k)) =
      -Real.log (ymExpect4D G (fun _ ↦ (0 : ℝ)) 0 N
        (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t k U))) := by
    intro k
    rw [ymExpect4D_zero_eq_integral]
    simp only [one_mul, neg_one_mul]
    exact (haarFreeEnergy_comp_of_measurePreserving (hTmp k) (hΦ (t + k))).symm
  exact hasDerivAt_of_translate (f := fun τ : ℝ ↦ haarFreeEnergy (Φ τ))
    ((hneg.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall hfun))

/-! ## Section 3 (`LLH3`). The response of the mean of the joint derivative -/

/-- **`LLH3` (`hasDerivAt_haarFibreMean_jointDerivative_lift`).** THE RESPONSE OF THE MEAN OF
    THE JOINT DERIVATIVE: FROM the joint derivative `J` of the potential along the moves and
    the joint derivative `J₂` of `J`, the fibre mean of `J` has at `t` the derivative
    `E[J₂] − (E[J²] − E[J]²)`. -/
theorem hasDerivAt_haarFibreMean_jointDerivative_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ J J₂ : ℝ → (Link4D N → G) → ℝ}
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G N) (linkHaar4D G N))
    (hT0 : ∀ U, T 0 U = U)
    (hΦ : ∀ t, Continuous (Φ t)) (hJ : ∀ t, Continuous (J t)) (hJ₂ : ∀ t, Continuous (J₂ t))
    {C0 C1 C2 : ℝ} (hC0 : ∀ t U, |Φ t U| ≤ C0) (hC1 : ∀ t U, |J t U| ≤ C1)
    (hC2 : ∀ t U, |J₂ t U| ≤ C2) (t : ℝ)
    (hd : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong Φ T t h U) (movedAlong J T t k U) k)
    (hd2 : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong J T t h U) (movedAlong J₂ T t k U) k) :
    HasDerivAt (fun τ : ℝ ↦ haarFibreMean (Φ τ) (J τ))
      (haarFibreMean (Φ t) (J₂ t) -
        (haarFibreMean (Φ t) (fun U ↦ J t U ^ 2) - haarFibreMean (Φ t) (J t) ^ 2)) t := by
  have hΨc : ∀ k, Continuous (movedAlong Φ T t k) := fun k ↦ (hΦ (t + k)).comp (hTc k)
  have hgc : ∀ k, Continuous (movedAlong J T t k) := fun k ↦ (hJ (t + k)).comp (hTc k)
  have hg2c : ∀ k, Continuous (movedAlong J₂ T t k) := fun k ↦ (hJ₂ (t + k)).comp (hTc k)
  have hmov := hasDerivAt_softFibreMean_moving_observable (G := G) (N := N)
    (s := fun _ ↦ (0 : ℝ)) continuous_const 0 (-1) (κ₀ := fun _ ↦ (1 : ℝ)) continuous_const
    (fun _ ↦ one_pos) (f := movedAlong Φ T t) (f1 := movedAlong J T t)
    (g := movedAlong J T t) (g1 := movedAlong J₂ T t) hΨc hgc hgc hg2c
    (fun k U ↦ hC0 (t + k) (T k U)) (fun k U ↦ hC1 (t + k) (T k U))
    (fun k U ↦ hC1 (t + k) (T k U)) (fun k U ↦ hC2 (t + k) (T k U)) hd hd2 0
  have hsq : (fun U : Link4D N → G ↦ J t U * J t U) = fun U ↦ J t U ^ 2 :=
    funext fun U ↦ (sq (J t U)).symm
  have hval : softFibreMean G (fun _ ↦ (0 : ℝ)) 0
        (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t 0 U)) (movedAlong J₂ T t 0) +
      (-1 : ℝ) * (softFibreMean G (fun _ ↦ (0 : ℝ)) 0
          (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t 0 U))
          (fun U ↦ movedAlong J T t 0 U * movedAlong J T t 0 U) -
        softFibreMean G (fun _ ↦ (0 : ℝ)) 0
            (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t 0 U)) (movedAlong J T t 0) *
          softFibreMean G (fun _ ↦ (0 : ℝ)) 0
            (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t 0 U))
            (movedAlong J T t 0)) =
      haarFibreMean (Φ t) (J₂ t) -
        (haarFibreMean (Φ t) (fun U ↦ J t U ^ 2) - haarFibreMean (Φ t) (J t) ^ 2) := by
    simp only [movedAlong_zero hT0 t]
    rw [hsq, haarFibreMean_eq_softFibreMean (fun _ ↦ (0 : ℝ)) (Φ t) (J₂ t),
      haarFibreMean_eq_softFibreMean (fun _ ↦ (0 : ℝ)) (Φ t) (fun U ↦ J t U ^ 2),
      haarFibreMean_eq_softFibreMean (fun _ ↦ (0 : ℝ)) (Φ t) (J t)]
    ring
  have hfun : ∀ k : ℝ, haarFibreMean (Φ (t + k)) (J (t + k)) =
      softFibreMean G (fun _ ↦ (0 : ℝ)) 0
        (fun U ↦ (1 : ℝ) * Real.exp ((-1) * movedAlong Φ T t k U)) (movedAlong J T t k) := by
    intro k
    rw [← haarFibreMean_eq_softFibreMean (fun _ ↦ (0 : ℝ)) (movedAlong Φ T t k)
      (movedAlong J T t k)]
    exact (haarFibreMean_comp_of_measurePreserving (hTmp k) (hΦ (t + k)) (hJ (t + k))).symm
  exact hasDerivAt_of_translate (f := fun τ : ℝ ↦ haarFibreMean (Φ τ) (J τ))
    ((hmov.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall hfun))

/-- **`LLH3` (`haarFibreMean_jointDerivative_response_le`).** THE SOFTENING ALONG A LIFT: the
    response of the mean of the joint derivative is at most the fibre mean of the second joint
    derivative. -/
theorem haarFibreMean_jointDerivative_response_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ J J₂ : ℝ → (Link4D N → G) → ℝ}
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G N) (linkHaar4D G N))
    (hT0 : ∀ U, T 0 U = U)
    (hΦ : ∀ t, Continuous (Φ t)) (hJ : ∀ t, Continuous (J t)) (hJ₂ : ∀ t, Continuous (J₂ t))
    {C0 C1 C2 : ℝ} (hC0 : ∀ t U, |Φ t U| ≤ C0) (hC1 : ∀ t U, |J t U| ≤ C1)
    (hC2 : ∀ t U, |J₂ t U| ≤ C2) (t : ℝ)
    (hd : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong Φ T t h U) (movedAlong J T t k U) k)
    (hd2 : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong J T t h U) (movedAlong J₂ T t k U) k) :
    ∃ Dv : ℝ, HasDerivAt (fun τ : ℝ ↦ haarFibreMean (Φ τ) (J τ)) Dv t ∧
      Dv ≤ haarFibreMean (Φ t) (J₂ t) := by
  refine ⟨_, hasDerivAt_haarFibreMean_jointDerivative_lift hTc hTmp hT0 hΦ hJ hJ₂ hC0 hC1 hC2
    t hd hd2, ?_⟩
  have hvar := haarFibreVar_nonneg (hΦ t) (hJ t)
  linarith

/-! ## Section 4 (`LLH4`). The Schwinger-Dyson identity along any curve of moves -/

/-- **`LLH4` (`haarFibreMean_flowDerivative_eq_zero`).** THE SCHWINGER-DYSON IDENTITY ALONG ANY
    CURVE OF MOVES: the fibre mean of the derivative of the potential along the curve is
    `0`. -/
theorem haarFibreMean_flowDerivative_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G N) (linkHaar4D G N))
    (hT0 : ∀ U, T 0 U = U)
    {φ : (Link4D N → G) → ℝ} (hφ : Continuous φ)
    {D : ℝ → (Link4D N → G) → ℝ} (hD : ∀ k, Continuous (D k)) {C1 : ℝ}
    (hC1 : ∀ k U, |D k U| ≤ C1)
    (hd : ∀ k U, HasDerivAt (fun h : ℝ ↦ φ (T h U)) (D k U) k) :
    haarFibreMean φ (D 0) = 0 := by
  obtain ⟨B, hB⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
      hφ.continuousOn
  have hC0 : ∀ (_ : ℝ) (U : Link4D N → G), |φ U| ≤ B := fun _ U ↦ by
    simpa [Real.norm_eq_abs] using hB U (Set.mem_univ U)
  have h : HasDerivAt (fun _ : ℝ ↦ haarFreeEnergy φ) (haarFibreMean φ (D 0)) 0 :=
    hasDerivAt_haarFreeEnergy_lift (Φ := fun _ ↦ φ) hTc hTmp hT0 (fun _ ↦ hφ) hD hC0 hC1 0 hd
  exact h.unique (hasDerivAt_const 0 _)

/-! ## Section 5 (`LLH5`). A one-parameter curve: the derivative at `0` gives every `k` -/

/-- **`LLH5` (`hasDerivAt_movedAlong_of_flow`).** For a curve with `T (k + r) = T r ∘ T k`,
    FROM the derivative `J t U` at `0` of the moved function at every time and configuration,
    the moved function has at every `k` the derivative `J` at the moved point. -/
theorem hasDerivAt_movedAlong_of_flow {G : Type*} {N : Fin 4 → ℕ}
    {Φ J : ℝ → (Link4D N → G) → ℝ} {T : ℝ → (Link4D N → G) → (Link4D N → G)}
    (hTadd : ∀ (k r : ℝ) (U : Link4D N → G), T (k + r) U = T r (T k U))
    (h0 : ∀ (t : ℝ) (U : Link4D N → G),
      HasDerivAt (fun r : ℝ ↦ movedAlong Φ T t r U) (J t U) 0)
    (t k : ℝ) (U : Link4D N → G) :
    HasDerivAt (fun h : ℝ ↦ movedAlong Φ T t h U) (movedAlong J T t k U) k := by
  have hsub : HasDerivAt (fun h : ℝ ↦ h - k) 1 k := (hasDerivAt_id k).sub_const k
  have hb : HasDerivAt (fun r : ℝ ↦ movedAlong Φ T (t + k) r (T k U))
      (J (t + k) (T k U)) ((fun h : ℝ ↦ h - k) k) := by
    change HasDerivAt (fun r : ℝ ↦ movedAlong Φ T (t + k) r (T k U)) (J (t + k) (T k U)) (k - k)
    rw [sub_self]
    exact h0 (t + k) (T k U)
  have hcomp : HasDerivAt
      ((fun r : ℝ ↦ movedAlong Φ T (t + k) r (T k U)) ∘ fun h : ℝ ↦ h - k)
      (J (t + k) (T k U) * 1) k := HasDerivAt.comp k hb hsub
  have hshift := hcomp.congr_deriv (mul_one (J (t + k) (T k U)))
  refine hshift.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
  change Φ (t + h) (T h U) = Φ (t + k + (h - k)) (T (h - k) (T k U))
  rw [← hTadd, (show t + k + (h - k) = t + h by ring), (show k + (h - k) = h by ring)]

/-- The right moves by a one-parameter curve of configurations compose. -/
theorem configRightMul_add {G : Type*} [Group G] {N : Fin 4 → ℕ} {γ : ℝ → Link4D N → G}
    (hγadd : ∀ k r : ℝ, γ (k + r) = fun e ↦ γ k e * γ r e) (k r : ℝ) (U : Link4D N → G) :
    configRightMul (γ (k + r)) U = configRightMul (γ r) (configRightMul (γ k) U) := by
  rw [configRightMul_configRightMul, hγadd]

/-! ## Section 6 (`LLH6`). The law under Wilson's measure -/

/-- The potential of a weight `κ τ` under Wilson's measure, read under the Haar measure:
    `−log (wilsonBoltzmann4D s β U · κ τ U)`. -/
def wilsonPotential {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (β : ℝ) (κ : ℝ → (Link4D N → G) → ℝ) (τ : ℝ) (U : Link4D N → G) : ℝ :=
  -Real.log (wilsonBoltzmann4D s β U * κ τ U)

theorem continuous_wilsonPotential
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : ℝ → (Link4D N → G) → ℝ} (hκ : ∀ t, Continuous (κ t)) (hκpos : ∀ t U, 0 < κ t U)
    (τ : ℝ) : Continuous (wilsonPotential s β κ τ) :=
  (((continuous_wilsonBoltzmann4D G hs β).mul (hκ τ)).log
    (fun U ↦ (mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos τ U)).ne')).neg

/-- **`LLH6` (`hasDerivAt_neg_log_ymExpect4D_lift`).** THE FIRST VARIATION ALONG A LIFT UNDER
    WILSON'S MEASURE: for a positive weight `κ τ`, FROM the derivative `Ψ₁` in `k` of the moved
    potential, `−log (ymExpect4D (κ τ))` has at `t` the derivative the fibre mean of `Ψ₁ 0`
    under `κ t`. -/
theorem hasDerivAt_neg_log_ymExpect4D_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : ℝ → (Link4D N → G) → ℝ} (hκ : ∀ t, Continuous (κ t)) (hκpos : ∀ t U, 0 < κ t U)
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G N) (linkHaar4D G N))
    (hT0 : ∀ U, T 0 U = U)
    {Ψ₁ : ℝ → (Link4D N → G) → ℝ} (hΨ₁ : ∀ k, Continuous (Ψ₁ k)) {C0 C1 : ℝ}
    (hC0 : ∀ t U, |wilsonPotential s β κ t U| ≤ C0) (hC1 : ∀ k U, |Ψ₁ k U| ≤ C1) (t : ℝ)
    (hd : ∀ k U,
      HasDerivAt (fun h : ℝ ↦ movedAlong (wilsonPotential s β κ) T t h U) (Ψ₁ k U) k) :
    HasDerivAt (fun τ : ℝ ↦ -Real.log (ymExpect4D G s β N (κ τ)))
      (softFibreMean G s β (κ t) (Ψ₁ 0)) t := by
  have hlift := hasDerivAt_haarFreeEnergy_lift hTc hTmp hT0
    (continuous_wilsonPotential hs β hκ hκpos) hΨ₁ hC0 hC1 t hd
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hfun : ∀ τ : ℝ, -Real.log (ymExpect4D G s β N (κ τ)) =
      haarFreeEnergy (wilsonPotential s β κ τ) + Real.log (wilsonPartition4D G s β N) := by
    intro τ
    have hY : 0 < ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * κ τ U ∂(linkHaar4D G N) :=
      integral_linkHaar4D_pos ((continuous_wilsonBoltzmann4D G hs β).mul (hκ τ))
        (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos τ U))
    have hexp : ∀ U : Link4D N → G, Real.exp (-wilsonPotential s β κ τ U) =
        wilsonBoltzmann4D s β U * κ τ U := fun U ↦ by
      unfold wilsonPotential
      rw [neg_neg, Real.exp_log (mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos τ U))]
    unfold ymExpect4D haarFreeEnergy
    simp only [hexp]
    rw [Real.log_div hY.ne' hZ.ne']
    ring
  have h1 := hlift.add_const (Real.log (wilsonPartition4D G s β N))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall hfun)).congr_deriv ?_
  exact (softFibreMean_eq_haarFibreMean hs β (hκ t) (hκpos t) (Ψ₁ 0)).symm

/-- **`LLH6` (`hasDerivAt_softFibreMean_jointDerivative_lift`).** THE RESPONSE OF THE MEAN OF
    THE JOINT DERIVATIVE UNDER WILSON'S MEASURE: the fibre mean of `J` under `κ τ` has at `t`
    the derivative `softFibreMean (κ t) (J₂ t) − softFibreVar (κ t) (J t)`. -/
theorem hasDerivAt_softFibreMean_jointDerivative_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : ℝ → (Link4D N → G) → ℝ} (hκ : ∀ t, Continuous (κ t)) (hκpos : ∀ t U, 0 < κ t U)
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G N) (linkHaar4D G N))
    (hT0 : ∀ U, T 0 U = U)
    {J J₂ : ℝ → (Link4D N → G) → ℝ} (hJ : ∀ t, Continuous (J t))
    (hJ₂ : ∀ t, Continuous (J₂ t)) {C0 C1 C2 : ℝ}
    (hC0 : ∀ t U, |wilsonPotential s β κ t U| ≤ C0) (hC1 : ∀ t U, |J t U| ≤ C1)
    (hC2 : ∀ t U, |J₂ t U| ≤ C2) (t : ℝ)
    (hd : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong (wilsonPotential s β κ) T t h U)
      (movedAlong J T t k U) k)
    (hd2 : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong J T t h U) (movedAlong J₂ T t k U) k) :
    HasDerivAt (fun τ : ℝ ↦ softFibreMean G s β (κ τ) (J τ))
      (softFibreMean G s β (κ t) (J₂ t) - softFibreVar G s β (κ t) (J t)) t := by
  have hlift := hasDerivAt_haarFibreMean_jointDerivative_lift hTc hTmp hT0
    (continuous_wilsonPotential hs β hκ hκpos) hJ hJ₂ hC0 hC1 hC2 t hd hd2
  have hfun : ∀ τ : ℝ, softFibreMean G s β (κ τ) (J τ) =
      haarFibreMean (wilsonPotential s β κ τ) (J τ) := fun τ ↦
    softFibreMean_eq_haarFibreMean hs β (hκ τ) (hκpos τ) (J τ)
  refine (hlift.congr_of_eventuallyEq (Eventually.of_forall hfun)).congr_deriv ?_
  unfold softFibreVar
  rw [softFibreMean_eq_haarFibreMean hs β (hκ t) (hκpos t) (J₂ t),
    softFibreMean_eq_haarFibreMean hs β (hκ t) (hκpos t) (fun U ↦ J t U ^ 2),
    softFibreMean_eq_haarFibreMean hs β (hκ t) (hκpos t) (J t)]
  rfl

end

end Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
