/-
  Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
  Read on the real link fields through a one-parameter subgroup along which the plaquette
  function has two derivatives, the integrated slice of one block step has, at the unit
  coarse field, a second derivative along every ray: minus the fibre covariance of the summed
  kernel forces, minus the fibre mean of the summed second forces. That form vanishes against
  every lattice gradient: it is the Ward identity of the integrated slice differentiated
  twice, the first time into a Gauss law of the fibre at every field of the subgroup.
-/
import Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
import Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

set_option linter.style.header false

/-!
# The Hessian of the integrated slice along a one-parameter subgroup is gauge-null

## What it binds

Wilson's expectation `ymExpect4D`, the fibre mean `softFibreMean`, the stapled block kernel
`stapledBlockKer` with its link action `stapledLinkAct`, the fields `oneParamField` of a
one-parameter subgroup with their Ward identity (root 1046,
`ymExpect4D_stapledBlockKer_oneParamField_sub_gradient`), the derivative of a fibre weight
`hasDerivAt_fibreWeight` and the response of the fibre mean of a moving observable
`hasDerivAt_softFibreMean_moving_observable` (roots 986, 987).

## What it proves

* `HIS0` (`OneParamRegular`, `hasDerivAt_mul_oneParam`). A ONE-PARAMETER SUBGROUP ALONG WHICH
  THE PLAQUETTE FUNCTION HAS TWO DERIVATIVES: a homomorphism `φ` of the real line into the
  group and two continuous functions `s₁`, `s₂` with `d/dε s(g φ(ε)) = s₁(g)` and
  `d/dε s₁(g φ(ε)) = s₂(g)` at `ε = 0`, for every `g`. By the homomorphism law the
  derivatives hold at every point of an affine parameter.
* `HIS1` (`hasDerivAt_stapledLinkAct_oneParam`, `continuous_stapledLinkAct_fineField`,
  `abs_stapledLinkAct_le`, `exists_abs_le_of_continuous`). The link action of a coarse link
  at `φ(b + c τ)` has the derivative `c` times the link action OF THE DERIVATIVE FUNCTION at
  the same point; the link action is continuous in the fine field and at most `|a| C` for a
  plaquette function bounded by `C`.
* `HIS2` (`linkKerRatio_eq_exp_sub`, `unitKerRatio_eq_exp_sum`,
  `stapledBlockKer_eq_unit_mul_exp_sum`). The block kernel at a coarse field is the block
  kernel at the unit field times the exponential of the summed differences of the link
  actions.
* `HIS3` (`rayExp`, `weightedForce`, `forceSum`, with their derivatives, continuity and
  bounds). The exponent of the kernel along the ray `A + τ B` of real link fields, the
  weighted sum of the link actions of a function along the ray, and its value at the unit
  field.
* `HIS4` (`ymExpect4D_stapledBlockKer_mul_gradientForce_eq_zero`). THE GAUSS LAW OF THE FIBRE,
  at EVERY real link field `A` and every real site field `lam`: Wilson's mean of the kernel
  at the field of `A`, times the sum over the coarse links of the lattice gradient of `lam`
  times the kernel force, is zero.
* `HIS5` (`hessForm`, `hessForm_gradient_left`, `hasDerivAt_neg_log_ymExpect4D_ray`,
  `hasDerivAt_ray_force_mean`). THE HESSIAN FORM at the unit coarse field,
  `H(X, Y) = −(E[P_X P_Y] − E[P_X] E[P_Y]) − E[P²_{XY}]`, `P_X` the sum of the kernel forces
  weighted by `X`, `P²_{XY}` the sum of the second forces weighted by `X Y`, `E` the fibre
  mean at the unit coarse field. IT IS GAUGE-NULL: `H(grad lam, B) = 0` for every real site
  field `lam` and every real link field `B`. IT IS THE SECOND DERIVATIVE OF THE INTEGRATED
  SLICE ALONG EVERY RAY: `τ ↦ −log E_Wilson[kernel at the field of τ B]` has at every `t` the
  derivative minus the fibre mean, at the field of `t B`, of the force along `B`, and that
  first derivative has at `0` the derivative `H(B, B)`.
* `HIS6` (`simpleGroupOneParamRegular`, `hessForm_gradient_left_simpleGroup`,
  `hasDerivAt_ray_force_mean_simpleGroup`). THE DATA EXIST ON EVERY SIMPLE GROUP OF THE
  TARGET: on the matrix range of the carrier with the plaquette function `matrixPlaq`, every
  vector `X` of the tangent space gives the one-parameter subgroup `oneParam L X` with the
  derivative functions `Re tr (X V)` and `Re tr (X X V)`. So on every compact connected
  simple Lie group, along every Lie algebra direction, the Hessian form is gauge-null and is
  the second derivative of the integrated slice along every ray.

## How it meets the other roots

Root 1046 gives the invariance of the integrated slice, read through a one-parameter
subgroup, under the subtraction of a lattice gradient; root 1047 shows that a kernel on the
pairs of links with the gauge-null law (and the translations) has no mass term on the fields
of one direction. This module is the bridge: the second derivative of the integrated slice
at the unit coarse field exists along every ray, is the explicit form `H` in the fibre's
covariances of the kernel forces, and `H` has the gauge-null law. The law is not assumed: it
is the derivative of the Gauss law `HIS4`, which is the derivative of the Ward identity. No
decay of the fibre covariances is used or proved; the stiffness (the coefficient of the
squared increments in root 1047's identity) is not computed here. The count read from root
961 stays seven.

## Its strength

Every statement is FROM the data `OneParamRegular` alone (a one-parameter subgroup and two
derivative functions of the plaquette function along it), the continuity of the plaquette
function and its invariance under conjugation. `HIS6` holds the data on the matrix range of
every compact connected simple Lie group, for every vector of the tangent space, so the
statements are not asked of an empty class.

## The domain of the theorems

Every compact second countable Hausdorff group, every continuous class function as plaquette
function with the data `OneParamRegular`, every doubled pair of boxes, every sharpness and
coupling, every real link field and real site field.
-/

set_option autoImplicit false

namespace Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D

noncomputable section

/-! ## Section 0 (`HIS0`). A one-parameter subgroup with two derivatives of the plaquette
function -/

/-- **`HIS0` (`OneParamRegular`).** A one-parameter subgroup of the group together with two
    derivative functions of the plaquette function along it: `s₁ g` is the derivative of
    `ε ↦ s (g φ(ε))` at `0`, and `s₂ g` the derivative of `ε ↦ s₁ (g φ(ε))` at `0`. -/
structure OneParamRegular (G : Type*) [Group G] [TopologicalSpace G] (s : G → ℝ) where
  /-- The one-parameter subgroup. -/
  φ : Multiplicative ℝ →* G
  /-- The first derivative function of the plaquette function along the subgroup. -/
  s₁ : G → ℝ
  /-- The second derivative function of the plaquette function along the subgroup. -/
  s₂ : G → ℝ
  cont_s₁ : Continuous s₁
  cont_s₂ : Continuous s₂
  deriv₁ : ∀ g : G, HasDerivAt (fun ε : ℝ ↦ s (g * φ (Multiplicative.ofAdd ε))) (s₁ g) 0
  deriv₂ : ∀ g : G, HasDerivAt (fun ε : ℝ ↦ s₁ (g * φ (Multiplicative.ofAdd ε))) (s₂ g) 0

/-- **`HIS0` (`hasDerivAt_mul_oneParam`).** A derivative at the unit of the subgroup is a
    derivative at every point of an affine parameter: FROM `d/dε r(g φ(ε)) = r'(g)` at `0`
    for every `g`, the function `τ ↦ r(g φ(b + c τ))` has at `t` the derivative
    `c r'(g φ(b + c t))`. -/
theorem hasDerivAt_mul_oneParam {G : Type*} [Group G] (φ : Multiplicative ℝ →* G)
    {r r' : G → ℝ}
    (h : ∀ g : G, HasDerivAt (fun ε : ℝ ↦ r (g * φ (Multiplicative.ofAdd ε))) (r' g) 0)
    (g : G) (b c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ r (g * φ (Multiplicative.ofAdd (b + c * τ))))
      (c * r' (g * φ (Multiplicative.ofAdd (b + c * t)))) t := by
  have h0 : HasDerivAt
      (fun ε : ℝ ↦ r (g * φ (Multiplicative.ofAdd (b + c * t)) * φ (Multiplicative.ofAdd ε)))
      (r' (g * φ (Multiplicative.ofAdd (b + c * t)))) (c * t - c * t) := by
    rw [sub_self]
    exact h _
  have hin : HasDerivAt (fun τ : ℝ ↦ c * τ - c * t) c t := by
    have h1 := ((hasDerivAt_id' t).const_mul c).sub_const (c * t)
    rw [mul_one] at h1
    exact h1
  have hc := h0.comp t hin
  have hfun : (fun τ : ℝ ↦ r (g * φ (Multiplicative.ofAdd (b + c * τ)))) =
      (fun ε : ℝ ↦
          r (g * φ (Multiplicative.ofAdd (b + c * t)) * φ (Multiplicative.ofAdd ε))) ∘
        fun τ : ℝ ↦ c * τ - c * t := by
    funext τ
    have harith : b + c * t + (c * τ - c * t) = b + c * τ := by ring
    change r (g * φ (Multiplicative.ofAdd (b + c * τ))) =
      r (g * φ (Multiplicative.ofAdd (b + c * t)) * φ (Multiplicative.ofAdd (c * τ - c * t)))
    rw [mul_assoc, ← map_mul, ← ofAdd_add, harith]
  rw [hfun]
  exact hc.congr_deriv (mul_comm _ _)

/-! ## Section 1 (`HIS1`). The link action along the subgroup -/

/-- **`HIS1` (`hasDerivAt_stapledLinkAct_oneParam`).** THE DERIVATIVE OF THE LINK ACTION ALONG
    THE SUBGROUP is the link action of the derivative function: for a pair `r`, `r'` with
    `d/dε r(g φ(ε)) = r'(g)` at `0`. -/
theorem hasDerivAt_stapledLinkAct_oneParam {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (φ : Multiplicative ℝ →* G) {r r' : G → ℝ}
    (h : ∀ g : G, HasDerivAt (fun ε : ℝ ↦ r (g * φ (Multiplicative.ofAdd ε))) (r' g) 0)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (b c t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ stapledLinkAct r a U ℓ (φ (Multiplicative.ofAdd (b + c * τ))))
      (c * stapledLinkAct r' a U ℓ (φ (Multiplicative.ofAdd (b + c * t)))) t := by
  simp only [stapledLinkAct_def]
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        r ((stapledPathHolonomy U ℓ η σ)⁻¹ * φ (Multiplicative.ofAdd (b + c * τ))))
      (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        c * r' ((stapledPathHolonomy U ℓ η σ)⁻¹ * φ (Multiplicative.ofAdd (b + c * t)))) t :=
    HasDerivAt.fun_sum fun η _ ↦ HasDerivAt.fun_sum fun σ _ ↦
      hasDerivAt_mul_oneParam φ h _ b c t
  refine (hsum.const_mul (a / 192)).congr_deriv ?_
  simp only [← Finset.mul_sum]
  ring

/-- **`HIS1` (`continuous_stapledLinkAct_fineField`).** The link action of a continuous
    function is continuous in the fine field. -/
theorem continuous_stapledLinkAct_fineField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} {r : G → ℝ} (hr : Continuous r) (a : ℝ)
    (ℓ : Link4D Nc) (v : G) :
    Continuous fun U : Link4D Nf → G ↦ stapledLinkAct r a U ℓ v := by
  simp only [stapledLinkAct_def]
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦
      hr.comp (((continuous_stapledPathHolonomy G ℓ η σ).inv).mul continuous_const))

/-- **`HIS1` (`abs_stapledLinkAct_le`).** The link action of a function bounded by `C` is at
    most `|a| C`. -/
theorem abs_stapledLinkAct_le {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} {r : G → ℝ} {C : ℝ}
    (hC : ∀ g : G, |r g| ≤ C) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    |stapledLinkAct r a U ℓ v| ≤ |a| * C := by
  rw [stapledLinkAct_def, abs_mul]
  have hinner : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      r ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)| ≤ 192 * C := by
    calc |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          r ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)|
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, |∑ σ : Equiv.Perm (Fin 4),
          r ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), C :=
          Finset.sum_le_sum fun η _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun σ _ ↦ hC _)
      _ = 192 * C := by
          simp only [Finset.sum_const, Finset.card_univ, card_faceOffsets4D, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num [Nat.factorial]
          ring
  have h192 : |a / 192| * (192 * C) = |a| * C := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
    ring
  exact (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)).trans_eq h192

/-- **`HIS1` (`exists_abs_le_of_continuous`).** A continuous function on a compact space is
    bounded. -/
theorem exists_abs_le_of_continuous {G : Type*} [TopologicalSpace G] [CompactSpace G]
    {r : G → ℝ} (hr : Continuous r) : ∃ C : ℝ, ∀ g : G, |r g| ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set G)).exists_bound_of_continuousOn
      hr.continuousOn
  exact ⟨C, fun g ↦ by simpa [Real.norm_eq_abs] using hC g (Set.mem_univ g)⟩

/-! ## Section 2 (`HIS2`). The block kernel as the unit kernel times an exponential -/

/-- **`HIS2` (`linkKerRatio_eq_exp_sub`).** The ratio of two values of a link kernel is the
    exponential of the difference of the two link actions. -/
theorem linkKerRatio_eq_exp_sub (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) (v g : G)
    (U : Link4D Nf → G) :
    linkKerRatio G s a ℓ v g U =
      Real.exp (stapledLinkAct s a U ℓ g - stapledLinkAct s a U ℓ v) := by
  have hn := (stapledLinkNorm_pos G hs a U ℓ).ne'
  unfold linkKerRatio stapledLinkKer
  rw [Real.exp_sub]
  field_simp

/-- **`HIS2` (`unitKerRatio_eq_exp_sum`).** The ratio of the block kernel at a coarse field to
    the block kernel at the unit field is the exponential of the summed differences of the
    link actions. -/
theorem unitKerRatio_eq_exp_sum (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (V' : Link4D Nc → G) (U : Link4D Nf → G) :
    unitKerRatio G s a V' U =
      Real.exp (∑ ℓ : Link4D Nc,
        (stapledLinkAct s a U ℓ (V' ℓ) - stapledLinkAct s a U ℓ 1)) := by
  unfold unitKerRatio
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun ℓ _ ↦ linkKerRatio_eq_exp_sub G hs a ℓ 1 (V' ℓ) U

/-- **`HIS2` (`stapledBlockKer_eq_unit_mul_exp_sum`).** The block kernel at a coarse field is
    the block kernel at the unit field times the exponential of the summed differences of
    the link actions. -/
theorem stapledBlockKer_eq_unit_mul_exp_sum (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V' : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        Real.exp (∑ ℓ : Link4D Nc,
          (stapledLinkAct s a U ℓ (V' ℓ) - stapledLinkAct s a U ℓ 1)) := by
  rw [← unitKerRatio_eq_exp_sum G hs a V' U]
  exact stapledBlockKer_eq_unit_mul_unitKerRatio G hs a U V'

/-! ## Section 3 (`HIS3`). The exponent and the forces along a ray of real link fields -/

/-- **`HIS3` (`rayExp`).** The exponent of the kernel along the ray `A + τ B` of real link
    fields, read through the subgroup `φ`: the summed differences of the link actions. -/
def rayExp {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ)
    (a : ℝ) (φ : Multiplicative ℝ →* G) (A B : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ : Link4D Nc,
    (stapledLinkAct s a U ℓ (φ (Multiplicative.ofAdd (A ℓ + B ℓ * τ))) -
      stapledLinkAct s a U ℓ 1)

/-- **`HIS3` (`weightedForce`).** The sum over the coarse links, with the weights `X`, of the
    link actions of a function `r` along the ray `A + τ B`. -/
def weightedForce {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (r : G → ℝ)
    (a : ℝ) (φ : Multiplicative ℝ →* G) (A B X : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ : Link4D Nc, X ℓ * stapledLinkAct r a U ℓ (φ (Multiplicative.ofAdd (A ℓ + B ℓ * τ)))

/-- **`HIS3` (`forceSum`).** The sum over the coarse links, with the weights `X`, of the link
    actions of a function `r` at the unit: for `r = s₁` the summed kernel forces. -/
def forceSum {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (r : G → ℝ)
    (a : ℝ) (X : Link4D Nc → ℝ) (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ : Link4D Nc, X ℓ * stapledLinkAct r a U ℓ 1

/-- **`HIS3` (`weightedForce_zero_zero`).** On the ray from the zero field, at `τ = 0`, the
    weighted force is the force sum at the unit. -/
theorem weightedForce_zero_zero {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (r : G → ℝ) (a : ℝ) (φ : Multiplicative ℝ →* G)
    (B X : Link4D Nc → ℝ) (U : Link4D Nf → G) :
    weightedForce r a φ (fun _ ↦ 0) B X 0 U = forceSum r a X U := by
  unfold weightedForce forceSum
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have h0 : φ (Multiplicative.ofAdd ((0 : ℝ) + B ℓ * 0)) = 1 := by
    rw [mul_zero, add_zero, ofAdd_zero, map_one]
  rw [h0]

/-- **`HIS3` (`rayExp_zero_zero`).** On the ray from the zero field, at `τ = 0`, the exponent
    is zero. -/
theorem rayExp_zero_zero {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (φ : Multiplicative ℝ →* G) (B : Link4D Nc → ℝ)
    (U : Link4D Nf → G) : rayExp s a φ (fun _ ↦ 0) B 0 U = 0 := by
  unfold rayExp
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have h0 : φ (Multiplicative.ofAdd ((0 : ℝ) + B ℓ * 0)) = 1 := by
    rw [mul_zero, add_zero, ofAdd_zero, map_one]
  rw [h0, sub_self]

/-- **`HIS3` (`hasDerivAt_rayExp`).** The exponent along the ray has the derivative the force
    of the first derivative function with the weights of the direction. -/
theorem hasDerivAt_rayExp {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Multiplicative ℝ →* G) {r r' : G → ℝ}
    (h : ∀ g : G, HasDerivAt (fun ε : ℝ ↦ r (g * φ (Multiplicative.ofAdd ε))) (r' g) 0)
    (a : ℝ) (A B : Link4D Nc → ℝ) (U : Link4D Nf → G) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ rayExp r a φ A B τ U) (weightedForce r' a φ A B B t U) t := by
  unfold rayExp weightedForce
  exact HasDerivAt.fun_sum fun ℓ _ ↦
    (hasDerivAt_stapledLinkAct_oneParam φ h a U ℓ (A ℓ) (B ℓ) t).sub_const _

/-- **`HIS3` (`hasDerivAt_weightedForce`).** The weighted force of `r` along the ray has the
    derivative the weighted force of the derivative function with the weights `X B`. -/
theorem hasDerivAt_weightedForce {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (φ : Multiplicative ℝ →* G) {r r' : G → ℝ}
    (h : ∀ g : G, HasDerivAt (fun ε : ℝ ↦ r (g * φ (Multiplicative.ofAdd ε))) (r' g) 0)
    (a : ℝ) (A B X : Link4D Nc → ℝ) (U : Link4D Nf → G) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ weightedForce r a φ A B X τ U)
      (weightedForce r' a φ A B (fun ℓ ↦ X ℓ * B ℓ) t U) t := by
  unfold weightedForce
  refine (HasDerivAt.fun_sum fun ℓ _ ↦
    (hasDerivAt_stapledLinkAct_oneParam φ h a U ℓ (A ℓ) (B ℓ) t).const_mul (X ℓ)).congr_deriv ?_
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- **`HIS3` (`continuous_rayExp`).** The exponent along the ray is continuous in the fine
    field. -/
theorem continuous_rayExp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (φ : Multiplicative ℝ →* G) (A B : Link4D Nc → ℝ) (τ : ℝ) :
    Continuous fun U : Link4D Nf → G ↦ rayExp s a φ A B τ U := by
  unfold rayExp
  exact continuous_finsetSum _ fun ℓ _ ↦
    (continuous_stapledLinkAct_fineField hs a ℓ _).sub
      (continuous_stapledLinkAct_fineField hs a ℓ 1)

/-- **`HIS3` (`continuous_weightedForce`).** The weighted force is continuous in the fine
    field. -/
theorem continuous_weightedForce {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : G → ℝ}
    (hr : Continuous r) (a : ℝ) (φ : Multiplicative ℝ →* G) (A B X : Link4D Nc → ℝ) (τ : ℝ) :
    Continuous fun U : Link4D Nf → G ↦ weightedForce r a φ A B X τ U := by
  unfold weightedForce
  exact continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul (continuous_stapledLinkAct_fineField hr a ℓ _)

/-- **`HIS3` (`continuous_forceSum`).** The force sum is continuous in the fine field. -/
theorem continuous_forceSum {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : G → ℝ} (hr : Continuous r) (a : ℝ)
    (X : Link4D Nc → ℝ) : Continuous fun U : Link4D Nf → G ↦ forceSum r a X U := by
  unfold forceSum
  exact continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul (continuous_stapledLinkAct_fineField hr a ℓ 1)

/-- **`HIS3` (`abs_rayExp_le`).** The exponent along the ray is bounded, uniformly in the
    parameter and in the fine field. -/
theorem abs_rayExp_le {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} {C : ℝ} (hC : ∀ g : G, |s g| ≤ C) (a : ℝ) (φ : Multiplicative ℝ →* G)
    (A B : Link4D Nc → ℝ) (τ : ℝ) (U : Link4D Nf → G) :
    |rayExp s a φ A B τ U| ≤ (Fintype.card (Link4D Nc) : ℝ) * (2 * (|a| * C)) := by
  unfold rayExp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Link4D Nc)),
      |stapledLinkAct s a U ℓ (φ (Multiplicative.ofAdd (A ℓ + B ℓ * τ))) -
        stapledLinkAct s a U ℓ 1| ≤ 2 * (|a| * C) := by
    intro ℓ _
    have h1 := abs_stapledLinkAct_le hC a U ℓ (φ (Multiplicative.ofAdd (A ℓ + B ℓ * τ)))
    have h2 := abs_stapledLinkAct_le hC a U ℓ (1 : G)
    exact (abs_sub _ _).trans (by linarith)
  have hle := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  exact hle

/-- **`HIS3` (`abs_weightedForce_le`).** The weighted force is bounded, uniformly in the
    parameter and in the fine field. -/
theorem abs_weightedForce_le {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {r : G → ℝ} {C : ℝ} (hC : ∀ g : G, |r g| ≤ C) (a : ℝ) (φ : Multiplicative ℝ →* G)
    (A B X : Link4D Nc → ℝ) (τ : ℝ) (U : Link4D Nf → G) :
    |weightedForce r a φ A B X τ U| ≤ (∑ ℓ : Link4D Nc, |X ℓ|) * (|a| * C) := by
  unfold weightedForce
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_stapledLinkAct_le hC a U ℓ _) (abs_nonneg _)

/-! ## Section 4 (`HIS4`). The Gauss law of the fibre at every field of the subgroup -/

/-- **`HIS4` (`stapledBlockKer_oneParamField_ray`).** The block kernel at the field of the ray
    `A + τ B` is the block kernel at the unit field times the exponential of the exponent of
    the ray. -/
theorem stapledBlockKer_oneParamField_ray (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (φ : Multiplicative ℝ →* G) (A B : Link4D Nc → ℝ) (τ : ℝ) (U : Link4D Nf → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (oneParamField φ (fun ℓ ↦ A ℓ + B ℓ * τ)) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        Real.exp (1 * rayExp s a φ A B τ U) := by
  rw [one_mul]
  exact stapledBlockKer_eq_unit_mul_exp_sum G hs a U _

/-- **`HIS4` (`ymExpect4D_stapledBlockKer_mul_gradientForce_eq_zero`).** THE GAUSS LAW OF THE
    FIBRE: at every real link field `A` and every real site field `lam`, Wilson's mean of
    the kernel at the field of `A`, times the sum over the coarse links of the lattice
    gradient of `lam` times the kernel force at that field, is zero. -/
theorem ymExpect4D_stapledBlockKer_mul_gradientForce_eq_zero (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (R : OneParamRegular G s) (A : Link4D Nc → ℝ) (lam : Site4D Nc → ℝ) :
    ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A) *
          ∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
            stapledLinkAct R.s₁ a U ℓ (R.φ (Multiplicative.ofAdd (A ℓ)))) = 0 := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  -- the direction of the ray: minus the lattice gradient of `lam`
  set B : Link4D Nc → ℝ := fun ℓ ↦ -(lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) with hB
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hD := hasDerivAt_fibreWeight (N := Nf) hs β 1 hκ
    (f := fun τ U ↦ rayExp s a R.φ A B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ A B B τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ A B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ A B B τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ A B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ A B B τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a A B U t) 0
  -- the function is constant: the Ward identity along the subgroup
  have hconst : (fun τ : ℝ ↦ ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ A B τ U))) =
      fun _ ↦ ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A)) := by
    funext τ
    have hfield : (fun ℓ : Link4D Nc ↦ A ℓ + B ℓ * τ) =
        fun e ↦ A e - ((fun x ↦ τ * lam x) (shiftSite4D e.1 e.2) -
          (fun x ↦ τ * lam x) e.1) := by
      funext ℓ
      simp only [hB]
      ring
    have hfun : (fun U : Link4D Nf → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
            Real.exp (1 * rayExp s a R.φ A B τ U)) =
        fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ A ℓ + B ℓ * τ)) :=
      funext fun U ↦ (stapledBlockKer_oneParamField_ray G hs a R.φ A B τ U).symm
    rw [hfun, hfield]
    exact ymExpect4D_stapledBlockKer_oneParamField_sub_gradient G hNf hs hs_conj a β R.φ
      (fun x ↦ τ * lam x) A
  rw [hconst] at hD
  have hzero := (hasDerivAt_const (0 : ℝ) (ymExpect4D G s β Nf (fun U ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A)))).unique hD
  -- read the derivative at `0`
  have hfun0 : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          (Real.exp (1 * rayExp s a R.φ A B 0 U) *
            (1 * weightedForce R.s₁ a R.φ A B B 0 U))) =
      fun U ↦ -(stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField R.φ A) *
        ∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
          stapledLinkAct R.s₁ a U ℓ (R.φ (Multiplicative.ofAdd (A ℓ)))) := by
    funext U
    have hk := stapledBlockKer_oneParamField_ray G hs a R.φ A B 0 U
    have hfield0 : (fun ℓ : Link4D Nc ↦ A ℓ + B ℓ * 0) = A := by
      funext ℓ
      rw [mul_zero, add_zero]
    rw [hfield0] at hk
    have hforce : weightedForce R.s₁ a R.φ A B B 0 U =
        -∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
          stapledLinkAct R.s₁ a U ℓ (R.φ (Multiplicative.ofAdd (A ℓ))) := by
      unfold weightedForce
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [mul_zero, add_zero]
      simp only [hB]
      ring
    rw [← mul_assoc, ← hk, one_mul, hforce]
    ring
  rw [hfun0, WilsonTimeSymmetries4D.ymExpect4D_neg] at hzero
  linarith

/-! ## Section 5 (`HIS5`). The Hessian form at the unit coarse field -/

/-- **`HIS5` (`hessForm`).** THE HESSIAN FORM of the integrated slice at the unit coarse field,
    along the subgroup: minus the fibre covariance of the kernel forces summed with the
    weights `X` and `Y`, minus the fibre mean of the second forces summed with the weights
    `X Y`. -/
def hessForm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a β : ℝ)
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (R : OneParamRegular G s)
    (X Y : Link4D Nc → ℝ) : ℝ :=
  -(softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (fun U ↦ forceSum R.s₁ a X U * forceSum R.s₁ a Y U) -
      softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (forceSum (Nf := Nf) R.s₁ a X) *
        softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (forceSum (Nf := Nf) R.s₁ a Y)) -
    softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
      (forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * Y ℓ))

/-- **`HIS5` (`unitWeight_ray_zero`).** At `τ = 0` on the ray from the zero field the weight
    of the fibre is the block kernel at the unit field. -/
theorem unitWeight_ray_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ) (φ : Multiplicative ℝ →* G)
    (B : Link4D Nc → ℝ) :
    (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a φ (fun _ ↦ 0) B 0 U)) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) := by
  funext U
  rw [rayExp_zero_zero, mul_zero, Real.exp_zero, mul_one]

/-- **`HIS5` (`hessForm_gradient_left`).** THE HESSIAN FORM IS GAUGE-NULL: against the lattice
    gradient of every real site field it vanishes, for every real link field in the other
    slot. -/
theorem hessForm_gradient_left (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (lam : Site4D Nc → ℝ) (B : Link4D Nc → ℝ) :
    hessForm G a β Nf R (fun ℓ ↦ lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) B = 0 := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  obtain ⟨C2, hC2⟩ := exists_abs_le_of_continuous R.cont_s₂
  set X : Link4D Nc → ℝ := fun ℓ ↦ lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1 with hX
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    fun U ↦ stapledBlockKer_pos G hs a U _
  have hM := hasDerivAt_softFibreMean_moving_observable (N := Nf) hs β 1 hκ hκpos
    (f := fun τ U ↦ rayExp s a R.φ (fun _ ↦ 0) B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (g := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U)
    (g1 := fun τ U ↦ weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ X ℓ * B ℓ) τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ _ B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B X τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₂ a R.φ _ B _ τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ _ B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B X τ U)
    (fun τ U ↦ abs_weightedForce_le hC2 a R.φ _ B _ τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a _ B U t)
    (fun t U ↦ hasDerivAt_weightedForce R.φ R.deriv₂ a _ B X U t) 0
  -- the fibre mean is zero at every `τ`: the Gauss law at the field of `τ B`
  have hgauss : (fun τ : ℝ ↦ softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U)) = fun _ ↦ (0 : ℝ) := by
    funext τ
    have hG := ymExpect4D_stapledBlockKer_mul_gradientForce_eq_zero G (Nf := Nf) hNf hs
      hs_conj a β R (fun ℓ ↦ (0 : ℝ) + B ℓ * τ) lam
    have hfun : (fun U : Link4D Nf → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
              Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U) *
            weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U) =
        fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
            (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ)) *
          ∑ ℓ : Link4D Nc, (lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) *
            stapledLinkAct R.s₁ a U ℓ
              (R.φ (Multiplicative.ofAdd ((0 : ℝ) + B ℓ * τ))) := by
      funext U
      rw [← stapledBlockKer_oneParamField_ray G hs a R.φ (fun _ ↦ 0) B τ U]
      rfl
    change ymExpect4D G s β Nf (fun U ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
              Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U) *
            weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X τ U) /
        ymExpect4D G s β Nf (fun U ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
            Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U)) = 0
    rw [hfun, hG, zero_div]
  rw [hgauss] at hM
  have hzero := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hM
  -- read the derivative at `0` in the words of the unit fibre
  rw [unitWeight_ray_zero G s a R.φ B] at hzero
  have hf1 : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      forceSum (Nf := Nf) R.s₁ a B :=
    funext fun U ↦ weightedForce_zero_zero R.s₁ a R.φ B B U
  have hg : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X 0 U) =
      forceSum (Nf := Nf) R.s₁ a X :=
    funext fun U ↦ weightedForce_zero_zero R.s₁ a R.φ B X U
  have hg1 : (fun U : Link4D Nf → G ↦
        weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ X ℓ * B ℓ) 0 U) =
      forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ X ℓ * B ℓ) :=
    funext fun U ↦ weightedForce_zero_zero R.s₂ a R.φ B _ U
  have hgf : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B X 0 U *
        weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      fun U ↦ forceSum R.s₁ a X U * forceSum R.s₁ a B U := by
    funext U
    rw [weightedForce_zero_zero, weightedForce_zero_zero]
  rw [hf1, hg, hg1, hgf] at hzero
  unfold hessForm
  linarith

/-- **`HIS5` (`hasDerivAt_neg_log_ymExpect4D_ray`).** THE FIRST DERIVATIVE OF THE INTEGRATED
    SLICE ALONG A RAY: `τ ↦ −log` of Wilson's mean of the kernel at the field of `τ B` has at
    every `t` the derivative minus the fibre mean, under the kernel at the field of `t B`, of
    the force along `B`. -/
theorem hasDerivAt_neg_log_ymExpect4D_ray (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (R : OneParamRegular G s)
    (B : Link4D Nc → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ)))))
      (-softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B t U)) t := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hD := hasDerivAt_fibreWeight (N := Nf) hs β 1 hκ
    (f := fun τ U ↦ rayExp s a R.φ (fun _ ↦ 0) B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ _ B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ _ B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a _ B U t) t
  have hfun : (fun τ : ℝ ↦ ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ)))) =
      fun τ ↦ ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U)) := by
    funext τ
    congr 1
    funext U
    exact stapledBlockKer_oneParamField_ray G hs a R.φ (fun _ ↦ 0) B τ U
  have hZpos : 0 < ymExpect4D G s β Nf (fun U ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U)) :=
    ymExpect4D_pos_of_pos hs β
      (hκ.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_rayExp hs a R.φ _ B t))))
      (fun U ↦ mul_pos (stapledBlockKer_pos G hs a U _) (Real.exp_pos _))
  have hlog := (hD.log hZpos.ne').neg
  have hfun2 : (fun τ : ℝ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + B ℓ * τ))))) =
      fun τ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U))) := by
    funext τ
    rw [congrFun hfun τ]
  rw [hfun2]
  refine hlog.congr_deriv ?_
  have hnum : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          (Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U) *
            (1 * weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B t U))) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B t U) *
        weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B t U := by
    funext U
    ring
  rw [hnum]
  rfl

/-- **`HIS5` (`hasDerivAt_ray_force_mean`).** THE SECOND DERIVATIVE OF THE INTEGRATED SLICE
    ALONG A RAY IS THE HESSIAN FORM: the first derivative of
    `hasDerivAt_neg_log_ymExpect4D_ray` has at `0` the derivative `H(B, B)`. -/
theorem hasDerivAt_ray_force_mean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (R : OneParamRegular G s)
    (B : Link4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          Real.exp (1 * rayExp s a R.φ (fun _ ↦ 0) B τ U))
        (fun U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U))
      (hessForm G a β Nf R B B) 0 := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous R.cont_s₁
  obtain ⟨C2, hC2⟩ := exists_abs_le_of_continuous R.cont_s₂
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    fun U ↦ stapledBlockKer_pos G hs a U _
  have hM := hasDerivAt_softFibreMean_moving_observable (N := Nf) hs β 1 hκ hκpos
    (f := fun τ U ↦ rayExp s a R.φ (fun _ ↦ 0) B τ U)
    (f1 := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (g := fun τ U ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B τ U)
    (g1 := fun τ U ↦ weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ B ℓ * B ℓ) τ U)
    (fun τ ↦ continuous_rayExp hs a R.φ _ B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₁ a R.φ _ B B τ)
    (fun τ ↦ continuous_weightedForce R.cont_s₂ a R.φ _ B _ τ)
    (fun τ U ↦ abs_rayExp_le hC a R.φ _ B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun τ U ↦ abs_weightedForce_le hC1 a R.φ _ B B τ U)
    (fun τ U ↦ abs_weightedForce_le hC2 a R.φ _ B _ τ U)
    (fun t U ↦ hasDerivAt_rayExp R.φ R.deriv₁ a _ B U t)
    (fun t U ↦ hasDerivAt_weightedForce R.φ R.deriv₂ a _ B B U t) 0
  refine hM.neg.congr_deriv ?_
  rw [unitWeight_ray_zero G s a R.φ B]
  have hf1 : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      forceSum (Nf := Nf) R.s₁ a B :=
    funext fun U ↦ weightedForce_zero_zero R.s₁ a R.φ B B U
  have hg1 : (fun U : Link4D Nf → G ↦
        weightedForce R.s₂ a R.φ (fun _ ↦ 0) B (fun ℓ ↦ B ℓ * B ℓ) 0 U) =
      forceSum (Nf := Nf) R.s₂ a (fun ℓ ↦ B ℓ * B ℓ) :=
    funext fun U ↦ weightedForce_zero_zero R.s₂ a R.φ B _ U
  have hgf : (fun U : Link4D Nf → G ↦ weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U *
        weightedForce R.s₁ a R.φ (fun _ ↦ 0) B B 0 U) =
      fun U ↦ forceSum R.s₁ a B U * forceSum R.s₁ a B U := by
    funext U
    rw [weightedForce_zero_zero]
  rw [hf1, hg1, hgf]
  unfold hessForm
  ring

/-! ## Section 6 (`HIS6`). The data on the matrix range of every simple group -/

/-- **`HIS6` (`simpleGroupOneParamRegular`).** THE DATA EXIST ON EVERY SIMPLE GROUP OF THE
    TARGET: on the matrix range of the carrier, with the plaquette function `matrixPlaq`,
    every vector `X` of the tangent space gives the one-parameter subgroup `oneParam L X`,
    along which the plaquette function has the derivative functions `Re tr (X V)` and
    `Re tr (X X V)`. -/
def simpleGroupOneParamRegular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    (X : rangeTangent L) : OneParamRegular (carrierRange L) (matrixPlaq L) where
  φ :=
    { toFun := fun x ↦ oneParam L X (Multiplicative.toAdd x)
      map_one' := oneParam_zero L X
      map_mul' := fun x y ↦
        oneParam_add L X (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  s₁ := trPair L (X.1 * 1)
  s₂ := trPair L (X.1 * (X.1 * 1))
  cont_s₁ := continuous_trPair L _
  cont_s₂ := continuous_trPair L _
  deriv₁ := fun g ↦ by
    have h := hasDerivAt_trPair L 1 g X 0
    rw [oneParam_zero] at h
    rw [show g * (1 : carrierRange L) = g from mul_one g] at h
    have hfun : (fun ε : ℝ ↦ matrixPlaq L (g * oneParam L X ε)) =
        fun ε ↦ trPair L 1 (g * oneParam L X ε) :=
      funext fun ε ↦ matrixPlaq_eq_trPair L _
    change HasDerivAt (fun ε : ℝ ↦ matrixPlaq L (g * oneParam L X ε))
      (trPair L (X.1 * 1) g) 0
    rw [hfun]
    exact h
  deriv₂ := fun g ↦ by
    have h := hasDerivAt_trPair L (X.1 * 1) g X 0
    rw [oneParam_zero] at h
    rw [show g * (1 : carrierRange L) = g from mul_one g] at h
    change HasDerivAt (fun ε : ℝ ↦ trPair L (X.1 * 1) (g * oneParam L X ε))
      (trPair L (X.1 * (X.1 * 1)) g) 0
    exact h

/-- **`HIS6` (`hessForm_gradient_left_simpleGroup`).** THE GAUGE-NULL LAW ON THE SIMPLE
    GROUPS: on the matrix range of every compact connected simple Lie group, for every
    vector `X` of the tangent space, the Hessian form of the integrated slice at the unit
    coarse field along the one-parameter subgroup of `X` vanishes against every lattice
    gradient. -/
theorem hessForm_gradient_left_simpleGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L)
    (lam : Site4D Nc → ℝ) (B : Link4D Nc → ℝ) :
    hessForm (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)
      (fun ℓ ↦ lam (shiftSite4D ℓ.1 ℓ.2) - lam ℓ.1) B = 0 :=
  hessForm_gradient_left (carrierRange L) hNf (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) a β
    (simpleGroupOneParamRegular L X) lam B

/-- **`HIS6` (`hasDerivAt_ray_force_mean_simpleGroup`).** THE SECOND DERIVATIVE ON THE SIMPLE
    GROUPS: along the ray of every real link field `B`, through the one-parameter subgroup
    of every vector `X` of the tangent space, the first derivative of the integrated slice
    has at `0` the derivative `H(B, B)`. -/
theorem hasDerivAt_ray_force_mean_simpleGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (X : rangeTangent L) (B : Link4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (fun _ ↦ 1) *
          Real.exp (1 * rayExp (matrixPlaq L) a (simpleGroupOneParamRegular L X).φ
            (fun _ ↦ 0) B τ U))
        (fun U ↦ weightedForce (simpleGroupOneParamRegular L X).s₁ a
          (simpleGroupOneParamRegular L X).φ (fun _ ↦ 0) B B τ U))
      (hessForm (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) B B) 0 :=
  hasDerivAt_ray_force_mean (carrierRange L) (continuous_matrixPlaq L) a β
    (simpleGroupOneParamRegular L X) B

end

end Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
