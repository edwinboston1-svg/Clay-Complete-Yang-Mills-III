/-
  Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
  The Hessian form of the integrated slice at the unit coarse field, along a one-parameter
  subgroup, has a kernel on the pairs of coarse links: minus the fibre covariance of the two
  kernel forces, minus the fibre mean of the second force on the diagonal. The kernel is
  invariant under the translations and gauge-null, so on the real profiles of one direction
  the second derivative of the integrated slice is the total of the kernel times the squared
  norm of the profile minus half the kernel-weighted squared increments of the profile, and
  the total of the kernel is bounded by its second moment along its direction.
-/
import Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
import Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D

set_option linter.style.header false

/-!
# The Hessian kernel of the integrated slice on the profiles of one direction

## What it binds

The Hessian form `hessForm` of the integrated slice with its gauge-null law and its ray
derivative (root 1048), the forms `dirForm`, `dirKernel` of a kernel on the pairs of links
with the no-mass identity and the bound of the total (root 1047), the fibre mean
`softFibreMean` at the unit coarse field, the link action `stapledLinkAct`, the shift
`shiftConfig` of a configuration with the shift covariance of the stapled block kernel.

## What it proves

* `HKP0` (`softFibreMean_finset_sum`, `softFibreMean_const_mul`, `softFibreMean_forceSum`,
  `softFibreMean_mul_forceSum`). The fibre mean is linear over finite sums and scalar
  multiples; the fibre mean of a force sum, and of a continuous function times a force sum,
  is the weighted sum of the fibre means link by link.
* `HKP1` (`linkDelta`, `forceSum_linkDelta`, `forceSum_mul_linkDelta`, `hessKernel`,
  `hessForm_comm`, `hessForm_linkDelta_right`, `hessForm_eq_sum_right`,
  `hessForm_eq_sum_hessKernel`, `hessKernel_eq`). THE KERNEL OF THE HESSIAN FORM:
  `K(e, e') = H(δ_e, δ_e')`, and `H(X, Y) = Σ_{e'} (Σ_e K(e', e) X_e) Y_{e'}`. In the fibre's
  words `K(e, e') = −(E[p_e p_e'] − E[p_e] E[p_e']) − [e' = e] E[p²_e']`, `p_e` the kernel
  force of the coarse link `e` and `p²_e` its second force.
* `HKP2` (`hessKernel_gaugeNull`). THE KERNEL IS GAUGE-NULL: for every real site field and
  every coarse link `e'`, the sum over the coarse links `e` of `K(e', e)` times the lattice
  gradient at `e` is zero.
* `HKP3` (`stapledLinkAct_shiftConfig`, `shiftConfig_const_one`,
  `softFibreMean_unit_shiftConfig`, `hessKernel_translation`). THE KERNEL IS INVARIANT UNDER
  THE TRANSLATIONS of the coarse torus: the link action of any function is carried by the
  doubled shift of the fine field, and the fibre at the unit coarse field is invariant.
* `HKP4` (`profileField`, `hessForm_profileField`,
  `hessForm_profileField_eq_total_sub_half_increments`,
  `abs_hessKernel_total_mul_circleSecondMoment_le`,
  `hasDerivAt_ray_force_mean_profileField`). THE SECOND DERIVATIVE OF THE INTEGRATED SLICE ON
  A PROFILE OF ONE DIRECTION: with `k z = K((0, μ), (z, μ))`,
  `H(u e_μ, u e_μ) = (Σ_z k z) Σ_x u(x)² − ½ Σ_z k z Σ_x (u(x + z) − u(x))²`,
  and `|Σ_z k z| Σ_t c(t)² ≤ (side) Σ_z |k z| c(z μ)²`. The first derivative of the integrated
  slice along the ray of the profile has at `0` that value as its derivative.
* `HKP5` (`hessForm_profileField_simpleGroup`). ON EVERY SIMPLE GROUP OF THE TARGET, along
  every vector of the tangent space of the matrix range: the identity of `HKP4`.

## How it meets the other roots

Roots 1046, 1047 and 1048 meet here in one statement on Wilson's measure. The upper side
and the lower side of part (d1) of the rung tool ask the second derivative of the
integrated slice on a smooth mode with no term of the order of the squared size of the
mode. `HKP4` is that second derivative on the profiles of one direction, as an identity
with no hypothesis beyond the data of the subgroup: a term `(Σ_z k z) Σ_x u(x)²` and a
kernel-weighted sum of squared increments. The first term is the only one that does not
vanish on a constant profile; its coefficient is the common layer sum of the kernel times
the side, and it is at most `(side) M₂ / Σ_t c(t)²`, of the order `12 M₂ / n²`, FROM the
second moment `M₂` of the kernel along its direction. `M₂` is a statement on the decay, in
the distance of two coarse links of one direction, of the fibre covariance of their kernel
forces at the unit coarse field: the statement the second route to S2 asks of the fibre
(root 1042), here in the form that part (d1) reads. THE ACTS AFTER THIS MODULE, BY NAME: the
decay of that covariance from the shield of one rung (root 1008) through the tower rule of
the one-rung mean; the cross terms of two directions, which read the first moments of the
kernel; the value of the coefficient of the squared increments, the stiffness of the next
rung. The count read from root 961 stays seven.

## Its strength

`HKP0` to `HKP3` and the identity of `HKP4` hold with no hypothesis beyond the continuity of
the plaquette function, its invariance under conjugation and the data `OneParamRegular`; the
bound of `HKP4` has the second moment of the kernel on its right side.

## The domain of the theorems

Every compact second countable Hausdorff group, every continuous class function as plaquette
function with the data `OneParamRegular` (in particular the matrix range of every compact
connected simple Lie group with every vector of its tangent space), every doubled pair of
boxes, every sharpness and coupling, every direction, every real profile.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D

open Filter Set Topology MeasureTheory Finset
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

noncomputable section

/-! ## Section 0 (`HKP0`). The fibre mean is linear -/

/-- **`HKP0` (`softFibreMean_finset_sum`).** The fibre mean of a finite sum of continuous
    functions is the sum of the fibre means. -/
theorem softFibreMean_finset_sum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) {ι : Type*}
    (t : Finset ι) (F : ι → (Link4D N → G) → ℝ) (hF : ∀ i ∈ t, Continuous (F i)) :
    softFibreMean G s β κ (fun U ↦ ∑ i ∈ t, F i U) =
      ∑ i ∈ t, softFibreMean G s β κ (F i) := by
  have hfun : (fun U : Link4D N → G ↦ κ U * ∑ i ∈ t, F i U) =
      fun U ↦ ∑ i ∈ t, κ U * F i U := by
    funext U
    rw [Finset.mul_sum]
  change ymExpect4D G s β N (fun U ↦ κ U * ∑ i ∈ t, F i U) / ymExpect4D G s β N κ =
    ∑ i ∈ t, ymExpect4D G s β N (fun U ↦ κ U * F i U) / ymExpect4D G s β N κ
  rw [hfun, ymExpect4D_sum hs β t (fun i U ↦ κ U * F i U) (fun i hi ↦ hκ.mul (hF i hi)),
    Finset.sum_div]

/-- **`HKP0` (`softFibreMean_const_mul`).** The fibre mean of a constant times a function is
    the constant times the fibre mean. -/
theorem softFibreMean_const_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (β : ℝ) (κ : (Link4D N → G) → ℝ) (c : ℝ) (F : (Link4D N → G) → ℝ) :
    softFibreMean G s β κ (fun U ↦ c * F U) = c * softFibreMean G s β κ F := by
  have hfun : (fun U : Link4D N → G ↦ κ U * (c * F U)) = fun U ↦ c * (κ U * F U) := by
    funext U
    ring
  change ymExpect4D G s β N (fun U ↦ κ U * (c * F U)) / ymExpect4D G s β N κ =
    c * (ymExpect4D G s β N (fun U ↦ κ U * F U) / ymExpect4D G s β N κ)
  rw [hfun, WilsonTimeSymmetries4D.ymExpect4D_const_mul, mul_div_assoc]

/-- **`HKP0` (`softFibreMean_forceSum`).** The fibre mean of a force sum is the weighted sum of
    the fibre means of the link actions. -/
theorem softFibreMean_forceSum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D Nf → G) → ℝ} (hκ : Continuous κ) {r : G → ℝ} (hr : Continuous r) (a : ℝ)
    (Y : Link4D Nc → ℝ) :
    softFibreMean G s β κ (forceSum (Nf := Nf) r a Y) =
      ∑ e' : Link4D Nc, Y e' *
        softFibreMean G s β κ (fun U ↦ stapledLinkAct r a U e' 1) := by
  have h := softFibreMean_finset_sum hs β hκ Finset.univ
    (fun (e' : Link4D Nc) (U : Link4D Nf → G) ↦ Y e' * stapledLinkAct r a U e' 1)
    (fun e' _ ↦ continuous_const.mul (continuous_stapledLinkAct_fineField hr a e' 1))
  change softFibreMean G s β κ
    (fun U ↦ ∑ e' : Link4D Nc, Y e' * stapledLinkAct r a U e' 1) = _
  rw [h]
  exact Finset.sum_congr rfl fun e' _ ↦ softFibreMean_const_mul s β κ (Y e') _

/-- **`HKP0` (`softFibreMean_mul_forceSum`).** The fibre mean of a continuous function times a
    force sum is the weighted sum of the fibre means of the function times the link
    actions. -/
theorem softFibreMean_mul_forceSum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D Nf → G) → ℝ} (hκ : Continuous κ) {F : (Link4D Nf → G) → ℝ}
    (hF : Continuous F) {r : G → ℝ} (hr : Continuous r) (a : ℝ) (Y : Link4D Nc → ℝ) :
    softFibreMean G s β κ (fun U ↦ F U * forceSum r a Y U) =
      ∑ e' : Link4D Nc, Y e' *
        softFibreMean G s β κ (fun U ↦ F U * stapledLinkAct r a U e' 1) := by
  have hfun : (fun U : Link4D Nf → G ↦ F U * forceSum r a Y U) =
      fun U ↦ ∑ e' : Link4D Nc, Y e' * (F U * stapledLinkAct r a U e' 1) := by
    funext U
    unfold forceSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    ring
  have h := softFibreMean_finset_sum hs β hκ Finset.univ
    (fun (e' : Link4D Nc) (U : Link4D Nf → G) ↦ Y e' * (F U * stapledLinkAct r a U e' 1))
    (fun e' _ ↦ continuous_const.mul
      (hF.mul (continuous_stapledLinkAct_fineField hr a e' 1)))
  rw [hfun, h]
  exact Finset.sum_congr rfl fun e' _ ↦ softFibreMean_const_mul s β κ (Y e') _

/-! ## Section 1 (`HKP1`). The kernel of the Hessian form -/

/-- **`HKP1` (`linkDelta`).** The real link field that is one on the link `e` and zero on the
    others. -/
def linkDelta {N : Fin 4 → ℕ} (e : Link4D N) : Link4D N → ℝ :=
  fun ℓ ↦ if ℓ = e then 1 else 0

/-- **`HKP1` (`forceSum_linkDelta`).** The force sum with the weights of one link is the link
    action of that link. -/
theorem forceSum_linkDelta {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (r : G → ℝ) (a : ℝ) (e : Link4D Nc) (U : Link4D Nf → G) :
    forceSum r a (linkDelta e) U = stapledLinkAct r a U e 1 := by
  simp only [forceSum, linkDelta]
  rw [Finset.sum_eq_single e]
  · rw [ite_eq_left rfl, one_mul]
  · intro ℓ _ hℓ
    rw [ite_eq_right hℓ, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- **`HKP1` (`forceSum_mul_linkDelta`).** The force sum with the weights `X` times the weights
    of one link is the weight of that link times its link action. -/
theorem forceSum_mul_linkDelta {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (r : G → ℝ) (a : ℝ) (X : Link4D Nc → ℝ) (e : Link4D Nc)
    (U : Link4D Nf → G) :
    forceSum r a (fun ℓ ↦ X ℓ * linkDelta e ℓ) U = X e * stapledLinkAct r a U e 1 := by
  simp only [forceSum, linkDelta]
  rw [Finset.sum_eq_single e]
  · rw [ite_eq_left rfl, mul_one]
  · intro ℓ _ hℓ
    rw [ite_eq_right hℓ, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- **`HKP1` (`hessKernel`).** THE KERNEL OF THE HESSIAN FORM on the pairs of coarse links: the
    form at the two link fields of one link each. -/
def hessKernel (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a β : ℝ)
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (R : OneParamRegular G s) (e e' : Link4D Nc) : ℝ :=
  hessForm G a β Nf R (linkDelta e) (linkDelta e')

/-- **`HKP1` (`hessForm_comm`).** The Hessian form is symmetric. -/
theorem hessForm_comm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (a β : ℝ) (R : OneParamRegular G s) (X Y : Link4D Nc → ℝ) :
    hessForm G a β Nf R X Y = hessForm G a β Nf R Y X := by
  unfold hessForm
  have h1 : (fun U : Link4D Nf → G ↦ forceSum R.s₁ a X U * forceSum R.s₁ a Y U) =
      fun U ↦ forceSum R.s₁ a Y U * forceSum R.s₁ a X U := by
    funext U
    ring
  have h2 : (fun ℓ : Link4D Nc ↦ X ℓ * Y ℓ) = fun ℓ ↦ Y ℓ * X ℓ := by
    funext ℓ
    ring
  rw [h1, h2]
  ring

/-- **`HKP1` (`hessForm_linkDelta_right`).** The Hessian form against the field of one link,
    in the fibre's words. -/
theorem hessForm_linkDelta_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (a β : ℝ) (R : OneParamRegular G s)
    (X : Link4D Nc → ℝ) (e' : Link4D Nc) :
    hessForm G a β Nf R X (linkDelta e') =
      -(softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
            (fun U ↦ forceSum R.s₁ a X U * stapledLinkAct R.s₁ a U e' 1) -
          softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (forceSum (Nf := Nf) R.s₁ a X) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (fun U ↦ stapledLinkAct R.s₁ a U e' 1)) -
        X e' * softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (fun U ↦ stapledLinkAct R.s₂ a U e' 1) := by
  unfold hessForm
  have h1 : (fun U : Link4D Nf → G ↦
        forceSum R.s₁ a X U * forceSum R.s₁ a (linkDelta e') U) =
      fun U ↦ forceSum R.s₁ a X U * stapledLinkAct R.s₁ a U e' 1 := by
    funext U
    rw [forceSum_linkDelta]
  have h2 : forceSum (Nf := Nf) R.s₁ a (linkDelta e') =
      fun U ↦ stapledLinkAct R.s₁ a U e' 1 :=
    funext fun U ↦ forceSum_linkDelta R.s₁ a e' U
  have h3 : forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * linkDelta e' ℓ) =
      fun U ↦ X e' * stapledLinkAct R.s₂ a U e' 1 :=
    funext fun U ↦ forceSum_mul_linkDelta R.s₂ a X e' U
  rw [h1, h2, h3, softFibreMean_const_mul]

/-- **`HKP1` (`hessForm_eq_sum_right`).** THE HESSIAN FORM IS LINEAR IN ITS SECOND SLOT: it is
    the sum over the coarse links of the form against the field of one link, times the value
    of the second field at that link. -/
theorem hessForm_eq_sum_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (R : OneParamRegular G s)
    (X Y : Link4D Nc → ℝ) :
    hessForm G a β Nf R X Y =
      ∑ e' : Link4D Nc, hessForm G a β Nf R X (linkDelta e') * Y e' := by
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hA1 := softFibreMean_mul_forceSum (Nf := Nf) hs β hκ
    (continuous_forceSum R.cont_s₁ a X) R.cont_s₁ a Y
  have hA2 := softFibreMean_forceSum (Nf := Nf) hs β hκ R.cont_s₁ a Y
  have hA3 := softFibreMean_forceSum (Nf := Nf) hs β hκ R.cont_s₂ a (fun ℓ ↦ X ℓ * Y ℓ)
  rw [Finset.sum_congr rfl fun e' _ ↦
    congrArg (· * Y e') (hessForm_linkDelta_right G a β R X e')]
  unfold hessForm
  rw [hA1, hA2, hA3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  ring

/-- **`HKP1` (`hessForm_eq_sum_hessKernel`).** THE HESSIAN FORM IS THE FORM OF ITS KERNEL:
    `H(X, Y) = Σ_{e'} (Σ_e K(e', e) X_e) Y_{e'}`. -/
theorem hessForm_eq_sum_hessKernel (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (R : OneParamRegular G s)
    (X Y : Link4D Nc → ℝ) :
    hessForm G a β Nf R X Y =
      ∑ e' : Link4D Nc, (∑ e : Link4D Nc, hessKernel G a β Nf R e' e * X e) * Y e' := by
  rw [hessForm_eq_sum_right G hs a β R X Y]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [hessForm_comm G a β R X (linkDelta e'),
    hessForm_eq_sum_right G hs a β R (linkDelta e') X]
  rfl

/-- **`HKP1` (`hessKernel_eq`).** THE KERNEL IN THE FIBRE'S WORDS: minus the fibre covariance of
    the two kernel forces, minus the fibre mean of the second force on the diagonal. -/
theorem hessKernel_eq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (a β : ℝ) (R : OneParamRegular G s) (e e' : Link4D Nc) :
    hessKernel G a β Nf R e e' =
      -(softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
            (fun U ↦ stapledLinkAct R.s₁ a U e 1 * stapledLinkAct R.s₁ a U e' 1) -
          softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (fun U ↦ stapledLinkAct R.s₁ a U e 1) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (fun U ↦ stapledLinkAct R.s₁ a U e' 1)) -
        (if e' = e then 1 else 0) * softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (fun U ↦ stapledLinkAct R.s₂ a U e' 1) := by
  unfold hessKernel
  rw [hessForm_linkDelta_right G a β R (linkDelta e) e']
  have h1 : (fun U : Link4D Nf → G ↦
        forceSum R.s₁ a (linkDelta e) U * stapledLinkAct R.s₁ a U e' 1) =
      fun U ↦ stapledLinkAct R.s₁ a U e 1 * stapledLinkAct R.s₁ a U e' 1 := by
    funext U
    rw [forceSum_linkDelta]
  have h2 : forceSum (Nf := Nf) R.s₁ a (linkDelta e) =
      fun U ↦ stapledLinkAct R.s₁ a U e 1 :=
    funext fun U ↦ forceSum_linkDelta R.s₁ a e U
  rw [h1, h2]
  rfl

/-! ## Section 2 (`HKP2`). The kernel is gauge-null -/

/-- **`HKP2` (`hessKernel_gaugeNull`).** THE KERNEL OF THE HESSIAN FORM IS GAUGE-NULL: for every
    real site field `φ` and every coarse link `e'`, the sum over the coarse links `e` of
    `K(e', e)` times the lattice gradient of `φ` at `e` is zero. -/
theorem hessKernel_gaugeNull (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (φ : Site4D Nc → ℝ) (e' : Link4D Nc) :
    ∑ e : Link4D Nc, hessKernel G a β Nf R e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0 := by
  have h1 := hessForm_eq_sum_right G (Nf := Nf) hs a β R (linkDelta e')
    (fun e ↦ φ (shiftSite4D e.1 e.2) - φ e.1)
  have h2 := hessForm_gradient_left G (Nf := Nf) hNf hs hs_conj a β R φ (linkDelta e')
  rw [hessForm_comm G a β R] at h2
  rw [h2] at h1
  exact h1.symm

/-! ## Section 3 (`HKP3`). The kernel is invariant under the translations -/

private lemma condStepSite_add_shift_hkp {Nf : Fin 4 → ℕ} (y d : Site4D Nf) (ν : Fin 4)
    (b : Bool) : condStepSite (y + d) ν b = condStepSite y ν b + d := by
  cases b
  · rfl
  · exact Peristrophe.shiftSite4D_add y d ν

private lemma condStepHol_shiftConfig_hkp {G : Type*} [One G] [MeasurableSpace G]
    {Nf : Fin 4 → ℕ} (d : Site4D Nf) (U : Link4D Nf → G) (y : Site4D Nf) (ν : Fin 4)
    (b : Bool) : condStepHol (shiftConfig d U) (y + d) ν b = condStepHol U y ν b := by
  cases b
  · rfl
  · exact Peristrophe.shiftConfig_apply d U y ν

private lemma fwdTransPath_shiftConfig_hkp {G : Type*} [Group G] [MeasurableSpace G]
    {Nf : Fin 4 → ℕ} (d : Site4D Nf) (U : Link4D Nf → G) (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (shiftConfig d U) (z + d) η σ = fwdTransPath U z η σ := by
  unfold fwdTransPath
  simp only [condStepSite_add_shift_hkp, condStepHol_shiftConfig_hkp]

private lemma stapledPathHolonomy_shiftConfig_hkp {G : Type*} [Group G] [MeasurableSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (v : Site4D Nc) (U : Link4D Nf → G) (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (shiftConfig (dblSite4D (Nf := Nf) v) U) (x + v, μ) η σ =
      stapledPathHolonomy U (x, μ) η σ := by
  unfold stapledPathHolonomy
  dsimp only
  have hdbl1 : dblSite4D (Nf := Nf) (x + v) =
      dblSite4D (Nf := Nf) x + dblSite4D (Nf := Nf) v :=
    PolymerSoftBlockAndCovariantWalsh4D.dblSite4D_add_even hNf x v
  have hsh_add : shiftSite4D (x + v) μ = shiftSite4D x μ + v :=
    Peristrophe.shiftSite4D_add x v μ
  have hdbl2 : dblSite4D (Nf := Nf) (shiftSite4D (x + v) μ) =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) + dblSite4D (Nf := Nf) v := by
    rw [hsh_add, PolymerSoftBlockAndCovariantWalsh4D.dblSite4D_add_even hNf (shiftSite4D x μ) v]
  have hblk : blockSite4D (Nf := Nf) (x + v) η =
      blockSite4D (Nf := Nf) x η + dblSite4D (Nf := Nf) v := by
    unfold blockSite4D
    rw [hdbl1]
    abel
  have hlong : longTwoStep (shiftConfig (dblSite4D (Nf := Nf) v) U)
      (blockSite4D (Nf := Nf) x η + dblSite4D (Nf := Nf) v) μ =
      longTwoStep U (blockSite4D (Nf := Nf) x η) μ := by
    unfold longTwoStep
    rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftConfig_apply,
      Peristrophe.shiftConfig_apply]
  rw [hdbl1, hdbl2, hblk, fwdTransPath_shiftConfig_hkp, hlong, fwdTransPath_shiftConfig_hkp]

/-- **`HKP3` (`stapledLinkAct_shiftConfig`).** The link action of ANY function is carried by
    the doubled shift of the fine field: the action of the translated coarse link at the
    shifted fine field is the action of the coarse link at the fine field. -/
theorem stapledLinkAct_shiftConfig {G : Type*} [Group G] [MeasurableSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (r : G → ℝ) (a : ℝ) (v : Site4D Nc) (U : Link4D Nf → G) (x : Site4D Nc) (μ : Fin 4)
    (w : G) :
    stapledLinkAct r a (shiftConfig (dblSite4D (Nf := Nf) v) U) (x + v, μ) w =
      stapledLinkAct r a U (x, μ) w := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [stapledPathHolonomy_shiftConfig_hkp hNf v U x μ η σ]

/-- **`HKP3` (`shiftConfig_const_one`).** The shift of the unit field is the unit field. -/
theorem shiftConfig_const_one {G : Type*} [MeasurableSpace G] [One G] {N : Fin 4 → ℕ}
    (v : Site4D N) :
    shiftConfig v (fun _ : Link4D N ↦ (1 : G)) = fun _ ↦ 1 := by
  funext e
  obtain ⟨y, ν⟩ := e
  have h := Peristrophe.shiftConfig_apply v (fun _ : Link4D N ↦ (1 : G)) (y - v) ν
  rw [sub_add_cancel] at h
  exact h

/-- **`HKP3` (`softFibreMean_unit_shiftConfig`).** The fibre at the unit coarse field is
    invariant under the doubled shifts of the fine field. -/
theorem softFibreMean_unit_shiftConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ)
    (v : Site4D Nc) (F : (Link4D Nf → G) → ℝ) :
    softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (fun U ↦ F (shiftConfig (dblSite4D (Nf := Nf) v) U)) =
      softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) F := by
  have hκ : ∀ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (shiftConfig (dblSite4D (Nf := Nf) v) U) (fun _ ↦ 1) =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) := fun U ↦ by
    have h := stapledBlockKer_shift_covariant G hNf s a v U (fun _ : Link4D Nc ↦ (1 : G))
    rw [shiftConfig_const_one] at h
    exact h
  have hnum : ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          F (shiftConfig (dblSite4D (Nf := Nf) v) U)) =
      ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) * F U) := by
    have h := Peristrophe.ymExpect4D_shiftConfig (G := G) s β (dblSite4D (Nf := Nf) v)
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) * F U)
    rw [← h]
    congr 1
    funext U
    change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        F (shiftConfig (dblSite4D (Nf := Nf) v) U) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (shiftConfig (dblSite4D (Nf := Nf) v) U) (fun _ ↦ 1) *
        F (shiftConfig (dblSite4D (Nf := Nf) v) U)
    rw [hκ U]
  change ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          F (shiftConfig (dblSite4D (Nf := Nf) v) U)) /
      ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) =
    ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) * F U) /
      ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
  rw [hnum]

/-- **`HKP3` (`hessKernel_translation`).** THE KERNEL OF THE HESSIAN FORM IS INVARIANT UNDER THE
    TRANSLATIONS of the coarse torus. -/
theorem hessKernel_translation (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (a β : ℝ)
    (R : OneParamRegular G s) (v x y : Site4D Nc) (μ ν : Fin 4) :
    hessKernel G a β Nf R (x + v, μ) (y + v, ν) = hessKernel G a β Nf R (x, μ) (y, ν) := by
  rw [hessKernel_eq, hessKernel_eq]
  have h11 := softFibreMean_unit_shiftConfig G (Nf := Nf) hNf s a β v
    (fun U ↦ stapledLinkAct R.s₁ a U (x + v, μ) 1 * stapledLinkAct R.s₁ a U (y + v, ν) 1)
  have h1x := softFibreMean_unit_shiftConfig G (Nf := Nf) hNf s a β v
    (fun U ↦ stapledLinkAct R.s₁ a U (x + v, μ) 1)
  have h1y := softFibreMean_unit_shiftConfig G (Nf := Nf) hNf s a β v
    (fun U ↦ stapledLinkAct R.s₁ a U (y + v, ν) 1)
  have h2y := softFibreMean_unit_shiftConfig G (Nf := Nf) hNf s a β v
    (fun U ↦ stapledLinkAct R.s₂ a U (y + v, ν) 1)
  simp only [stapledLinkAct_shiftConfig hNf] at h11 h1x h1y h2y
  have hiff : ((y + v, ν) : Link4D Nc) = (x + v, μ) ↔ ((y, ν) : Link4D Nc) = (x, μ) := by
    rw [Prod.mk.injEq, Prod.mk.injEq, add_left_inj]
  rw [← h11, ← h1x, ← h1y, ← h2y]
  simp only [hiff]

/-! ## Section 4 (`HKP4`). The second derivative on the profiles of one direction -/

/-- **`HKP4` (`profileField`).** The real link field of one direction with a profile: the link
    `(x, μ)` carries `u x`, the links of the other directions carry zero. -/
def profileField {N : Fin 4 → ℕ} (μ : Fin 4) (u : Site4D N → ℝ) : Link4D N → ℝ :=
  fun ℓ ↦ if ℓ.2 = μ then u ℓ.1 else 0

/-- **`HKP4` (`hessForm_profileField`).** On a profile of one direction the Hessian form is the
    form of its kernel on the links of that direction. -/
theorem hessForm_profileField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (R : OneParamRegular G s)
    (μ : Fin 4) (u : Site4D Nc → ℝ) :
    hessForm G a β Nf R (profileField μ u) (profileField μ u) =
      dirForm (hessKernel G a β Nf R) μ u := by
  have hBμ : ∀ x : Site4D Nc, profileField μ u (x, μ) = u x := fun x ↦ by
    simp [profileField]
  have hBν : ∀ (x : Site4D Nc) (ν : Fin 4), ν ≠ μ → profileField μ u (x, ν) = 0 :=
    fun x ν hν ↦ by simp [profileField, hν]
  rw [hessForm_eq_sum_hessKernel G hs a β R]
  unfold dirForm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single μ]
  · rw [hBμ x, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single μ]
    · rw [hBμ y]
      ring
    · intro ν _ hν
      rw [hBν y ν hν, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ μ) h
  · intro ν _ hν
    rw [hBν x ν hν, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ μ) h

/-- **`HKP4` (`hessForm_profileField_eq_total_sub_half_increments`).** THE SECOND DERIVATIVE OF
    THE INTEGRATED SLICE ON A PROFILE OF ONE DIRECTION: the Hessian form at the profile is
    the total of the kernel of that direction times the squared norm of the profile, minus
    half the kernel-weighted squared increments of the profile. -/
theorem hessForm_profileField_eq_total_sub_half_increments (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (R : OneParamRegular G s) (μ : Fin 4)
    (u : Site4D Nc → ℝ) :
    hessForm G a β Nf R (profileField μ u) (profileField μ u) =
      (∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z) * ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2 := by
  rw [hessForm_profileField G hs a β R μ u]
  exact dirForm_eq_total_mul_sq_sub_half_increments (hessKernel G a β Nf R)
    (fun z x y μ ν ↦ hessKernel_translation G hNf a β R z x y μ ν) μ u

/-- **`HKP4` (`abs_hessKernel_total_mul_circleSecondMoment_le`).** THE BOUND OF THE COEFFICIENT
    OF THE SQUARED NORM: the total of the kernel of one direction, times the second moment of
    the centred coordinate on the circle, is at most the side times the second moment of the
    absolute kernel along its direction. -/
theorem abs_hessKernel_total_mul_circleSecondMoment_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (R : OneParamRegular G s) (μ : Fin 4) :
    |∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z| *
        ∑ t : ZMod (Nc μ), centredCoord t ^ 2 ≤
      (Nc μ : ℝ) * ∑ z : Site4D Nc,
        |dirKernel (hessKernel G a β Nf R) μ z| * centredCoord (z μ) ^ 2 :=
  abs_total_mul_circleSecondMoment_le (hessKernel G a β Nf R)
    (fun φ e' ↦ hessKernel_gaugeNull G hNf hs hs_conj a β R φ e') μ

/-- **`HKP4` (`hasDerivAt_ray_force_mean_profileField`).** Along the ray of a profile of one
    direction, the first derivative of the integrated slice has at `0` the derivative given
    by the total of the kernel and the kernel-weighted squared increments. -/
theorem hasDerivAt_ray_force_mean_profileField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a β : ℝ) (R : OneParamRegular G s) (μ : Fin 4) (u : Site4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) (profileField μ u) τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) (profileField μ u)
          (profileField μ u) τ U))
      ((∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z) * ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2) 0 :=
  (hasDerivAt_ray_force_mean G (Nf := Nf) hs a β R (profileField μ u)).congr_deriv
    (hessForm_profileField_eq_total_sub_half_increments G hNf hs a β R μ u)

/-! ## Section 5 (`HKP5`). On the matrix range of every simple group -/

/-- **`HKP5` (`hessForm_profileField_simpleGroup`).** ON EVERY SIMPLE GROUP OF THE TARGET, along
    the one-parameter subgroup of every vector `X` of the tangent space of the matrix range:
    the second derivative of the integrated slice on a profile of one direction is the total
    of the kernel times the squared norm of the profile minus half the kernel-weighted
    squared increments of the profile. -/
theorem hessForm_profileField_simpleGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L) (μ : Fin 4)
    (u : Site4D Nc → ℝ) :
    hessForm (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) (profileField μ u)
        (profileField μ u) =
      (∑ z : Site4D Nc, dirKernel
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z) *
          ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel
            (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2 :=
  hessForm_profileField_eq_total_sub_half_increments (carrierRange L) hNf
    (continuous_matrixPlaq L) a β (simpleGroupOneParamRegular L X) μ u

end

end Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
