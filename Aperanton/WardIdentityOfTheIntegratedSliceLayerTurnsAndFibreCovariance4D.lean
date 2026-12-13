/-
  Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
  The integrated slice of one block step does not change under a gauge change of the coarse
  field. A gauge change that reads one coordinate only carries the unit coarse field to a
  field of layer turns whose product around the circle is the unit, so such a field has the
  integrated slice of the unit field. Two layers turned by `w⁻¹` and by `w` are of that form:
  the sum of the rises of the integrated slice at the two single layer turns is minus the
  logarithm of one minus the fibre covariance, at the unit coarse field, of the kernel ratios
  of the two layers.
-/
import Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D

set_option linter.style.header false

/-!
# The Ward identity of the integrated slice in finite form: layer turns and a fibre covariance

## What it binds

Wilson's expectation `ymExpect4D`, the stapled block kernel `stapledBlockKer` with its link
kernel `stapledLinkKer`, the ratio `linkKerRatio` of two values of a link kernel (root 1039),
the fibre mean `softFibreMean`, the gauge change `gaugeTransform4D` of a coarse field, and the
gauge invariance of the coarse weight of the stapled kernel
(`coarseBoltzmann4D_stapled_gauge_inv`).

## What it proves

* `WIS0` (`linkKerRatio_self`, `stapledBlockKer_eq_mul_prod_linkKerRatio`, `unitKerRatio`,
  `integratedSliceRise`, `softFibreMean_unitKerRatio`,
  `integratedSliceRise_eq_neg_log_softFibreMean`). THE KERNEL AT TWO COARSE FIELDS: the block
  kernel at `V'` is the block kernel at `V` times the product over ALL the coarse links of
  the ratios of the link kernels. With `unitKerRatio V'` that product at `V = 1` and
  `integratedSliceRise V'` the integrated slice at `V'` minus the integrated slice at the unit
  field: the rise is minus the logarithm of the fibre mean, at the unit field, of
  `unitKerRatio V'`.
* `WIS1` (`ymExpect4D_stapledBlockKer_gaugeTransform4D`,
  `softFibreMean_prod_linkKerRatio_gaugeTransform4D`,
  `integratedSliceRise_gaugeTransform4D_one`). THE WARD IDENTITY IN FINITE FORM, at every
  coarse field `V` and every gauge change `g` of the coarse sites: Wilson's mean of the kernel
  at `V^g` is its mean at `V`; the fibre mean at `V` of the product of the kernel ratios from
  `V` to `V^g` is `1`; the rise of a gauge image of the unit field is `0`.
* `WIS1` (`oneParamField`, `oneParamGauge`, `gaugeTransform4D_oneParamGauge_oneParamField`,
  `ymExpect4D_stapledBlockKer_oneParamField_sub_gradient`). ALONG A ONE-PARAMETER SUBGROUP
  `φ`: the fields `e ↦ φ (A e)` of a real link field `A` are carried by the gauges
  `x ↦ φ (lam x)` to the fields of `A` minus the lattice gradient of `lam`, so Wilson's mean
  of the kernel is a function of the real link field that does not change when a lattice
  gradient is subtracted: an exact invariance, at every size of the field.
* `WIS2` (`layerGauge`, `layerTurnField`, `gaugeTransform4D_layerGauge_one`,
  `integratedSliceRise_layerTurnField_of_gauge`). LAYER TURNS: the gauge change by a field
  `γ` of the coordinate `μ` alone carries the unit field to the field whose links of the
  direction `μ` in the layer `τ` are `γ τ (γ (τ + 1))⁻¹` and whose other links are the unit;
  that field has rise `0`.
* `WIS3` (`oneLayerTurn`, `twoLayerTurn`, `twoLayerGauge`, `twoLayerGauge_mul_inv_succ`,
  `integratedSliceRise_twoLayerTurn`). TWO LAYERS: for two layers `t₀`, `t₁` with
  `t₀.val < t₁.val` and every `w`, the field that turns the layer `t₀` by `w⁻¹` and the layer
  `t₁` by `w` is a gauge image of the unit field (the gauge is `w` on the layers between);
  its rise is `0`.
* `WIS4` (`unitKerRatio_twoLayerTurn_eq_mul`,
  `softFibreMean_twoLayer_unitKerRatio_mul_eq_one`,
  `layerTurns_rise_add_eq_neg_log_one_sub_fibreCov`,
  `abs_layerTurns_rise_add_le_of_abs_fibreCov_le`). THE LAW OF THE TWO RISES. With `R₀`, `R₁`
  the kernel ratios of the two single layer turns: `R₀ R₁` is the kernel ratio of the two
  layer field, its fibre mean at the unit field is `1`, and
  `rise(t₀, w⁻¹) + rise(t₁, w) = −log (1 − (E[R₀ R₁] − E[R₀] E[R₁]))`.
  FROM `|E[R₀ R₁] − E[R₀] E[R₁]| ≤ ε ≤ 1 / 2`: the sum of the two rises is at most `2 ε` in
  absolute value.
* `WIS5` (`prod_layerGauge_turn_eq_one`, `prod_oneLayerTurn`,
  `not_exists_gauge_oneLayerTurn`). THE OTHER SIDE: in a commutative group the turns of a
  gauge image multiply to the unit over the circle and the turns of ONE layer multiply to
  `w`, so one layer turned by `w ≠ 1` is not such an image. The law is a law of pairs.
* `WIS6` (`ymExpect4D_stapledBlockKer_shiftConfig`, `integratedSliceRise_shiftConfig`,
  `shiftConfig_layerTurnField`, `oneLayerTurn_sub`, `integratedSliceRise_oneLayerTurn_add`,
  `integratedSliceRise_oneLayerTurn_layer_eq`,
  `layerTurn_rise_inv_add_rise_eq_neg_log_one_sub_fibreCov`). THE TRANSLATIONS: the rise of
  the integrated slice does not change under a translation of the coarse field, so the rise
  of one layer turned by `w` does not read the layer. THE COST OF A TURN AND OF ITS INVERSE AT
  ONE LAYER: `rise(t, w⁻¹) + rise(t, w) = −log (1 − Cov)`, `Cov` the fibre covariance of the
  kernel ratios of ANY two layers `t₀.val < t₁.val` turned by `w⁻¹` and by `w`.

## How it meets the other roots

Root 1039 writes the mixed second difference of the integrated slice in two coarse links as a
normalised fibre covariance of the two links' kernel ratios, and root 1042 gives Dobrushin's
interdependence of the coarse weight FROM a bound of that covariance. The upper side of part
(d1) of the rung tool was read on 2026-12-10 at the constant coarse turn (wave number zero),
where the Maxwell form is zero: a bound of the second difference that keeps a term of the
order of the squared size of the turn there is a mass term. `WIS4` is the exact statement at
that mode, in the fibre's words and with no derivative: a layer turn is a constant turn of
the links of one direction in one layer, and the two rises of a pair of layer turns `w⁻¹`,
`w` are carried by ONE fibre covariance, of the kernel ratios of the two layers, at ANY
distance of the layers. A decay of that covariance in the distance, the statement the second
route to S2 asks, is therefore also what removes the mass term of part (d1) at the constant
mode: the two lines ask one statement on the correlations of the fibre. The count read from
root 961 stays seven.

## Its strength

`WIS0` to `WIS3` and the two identities of `WIS4` hold with no hypothesis beyond the
continuity of the plaquette function and its invariance under conjugation. The last statement
of `WIS4` is FROM a bound of the fibre covariance of the two layers' kernel ratios; no decay
of that covariance is proved here. `WIS5` is for commutative groups.

## The domain of the theorems

Every compact second countable Hausdorff group, every continuous class function as plaquette
function, every doubled pair of boxes, every sharpness and coupling, every direction, every
pair of layers with `t₀.val < t₁.val` and every turn `w`.
-/

set_option autoImplicit false

namespace Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.Peristrophe

noncomputable section

/-! ## Section 0 (`WIS0`). The block kernel at two coarse fields -/

/-- **`WIS0` (`linkKerRatio_self`).** The ratio of a link kernel to itself is one. -/
theorem linkKerRatio_self (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) (v : G) (U : Link4D Nf → G) :
    linkKerRatio G s a ℓ v v U = 1 := by
  unfold linkKerRatio
  exact div_self (stapledLinkKer_pos G hs a U ℓ v).ne'

/-- **`WIS0` (`stapledBlockKer_eq_mul_prod_linkKerRatio`).** THE KERNEL AT TWO COARSE FIELDS:
    the block kernel at `V'` is the block kernel at `V` times the product over all the coarse
    links of the ratios of the link kernels. -/
theorem stapledBlockKer_eq_mul_prod_linkKerRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V V' : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        ∏ ℓ : Link4D Nc, linkKerRatio G s a ℓ (V ℓ) (V' ℓ) U := by
  unfold stapledBlockKer linkKerRatio
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (stapledLinkKer_pos G hs a U ℓ (V ℓ)).ne']

/-- **`WIS0` (`unitKerRatio`).** The ratio of the block kernel at a coarse field to the block
    kernel at the unit field: the product over the coarse links of the ratios of the link
    kernels from the unit to the value of the field. -/
def unitKerRatio (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ) (V' : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  ∏ ℓ : Link4D Nc, linkKerRatio G s a ℓ 1 (V' ℓ) U

/-- **`WIS0` (`stapledBlockKer_eq_unit_mul_unitKerRatio`).** The block kernel at `V'` is the
    block kernel at the unit field times `unitKerRatio V'`. -/
theorem stapledBlockKer_eq_unit_mul_unitKerRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V' : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
        unitKerRatio G s a V' U :=
  stapledBlockKer_eq_mul_prod_linkKerRatio G hs a U (fun _ ↦ 1) V'

/-- **`WIS0` (`integratedSliceRise`).** The rise of the integrated slice from the unit coarse
    field: the integrated slice at `V'` minus the integrated slice at the unit field. -/
def integratedSliceRise (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a β : ℝ)
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (V' : Link4D Nc → G) : ℝ :=
  -Real.log (ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V')) -
    -Real.log (ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)))

/-- **`WIS0` (`softFibreMean_unitKerRatio`).** The fibre mean, at the unit coarse field, of
    `unitKerRatio V'` is Wilson's mean of the kernel at `V'` over its mean at the unit
    field. -/
theorem softFibreMean_unitKerRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (V' : Link4D Nc → G) :
    softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (unitKerRatio G (Nf := Nf) s a V') =
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V') /
        ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) := by
  have hfun : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          unitKerRatio G s a V' U) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' :=
    funext fun U ↦ (stapledBlockKer_eq_unit_mul_unitKerRatio G hs a U V').symm
  change ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) *
          unitKerRatio G s a V' U) /
      ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1)) = _
  rw [hfun]

/-- **`WIS0` (`integratedSliceRise_eq_neg_log_softFibreMean`).** THE RISE IN THE FIBRE'S
    WORDS: the rise of the integrated slice at `V'` is minus the logarithm of the fibre mean,
    at the unit coarse field, of `unitKerRatio V'`. -/
theorem integratedSliceRise_eq_neg_log_softFibreMean (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (V' : Link4D Nc → G) :
    integratedSliceRise G s a β Nf V' =
      -Real.log (softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (unitKerRatio G (Nf := Nf) s a V')) := by
  have hZ := ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β
    (fun _ : Link4D Nc ↦ (1 : G))
  have hZ' := ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β V'
  rw [softFibreMean_unitKerRatio G hs a β V', Real.log_div hZ'.ne' hZ.ne']
  unfold integratedSliceRise
  ring

/-! ## Section 1 (`WIS1`). The Ward identity in finite form -/

/-- **`WIS1` (`ymExpect4D_stapledBlockKer_gaugeTransform4D`).** THE WARD IDENTITY IN FINITE
    FORM: Wilson's mean of the stapled kernel at a gauge image of a coarse field is its mean
    at the field. -/
theorem ymExpect4D_stapledBlockKer_gaugeTransform4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (g_c : Site4D Nc → G)
    (V : Link4D Nc → G) :
    ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D g_c V)) =
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
  have h := (coarseBoltzmann4D_stapled_gauge_inv G hNf hs hs_conj a β 0 g_c V).1
  rw [coarseBoltzmann4D_eq_partition_mul hs β _ (gaugeTransform4D g_c V),
    coarseBoltzmann4D_eq_partition_mul hs β _ V] at h
  exact mul_left_cancel₀ (wilsonPartition4D_pos G hs β Nf).ne' h

/-- **`WIS1` (`softFibreMean_prod_linkKerRatio_gaugeTransform4D`).** THE WARD IDENTITY IN THE
    FIBRE'S WORDS: at every coarse field `V` and every gauge change `g_c`, the fibre mean at
    `V` of the product of the kernel ratios from `V` to its gauge image is one. -/
theorem softFibreMean_prod_linkKerRatio_gaugeTransform4D (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ ∏ ℓ : Link4D Nc,
          linkKerRatio G s a ℓ (V ℓ) (gaugeTransform4D g_c V ℓ) U) = 1 := by
  have hZ := ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β V
  have hfun : (fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        ∏ ℓ : Link4D Nc, linkKerRatio G s a ℓ (V ℓ) (gaugeTransform4D g_c V ℓ) U) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D g_c V) :=
    funext fun U ↦
      (stapledBlockKer_eq_mul_prod_linkKerRatio G hs a U V (gaugeTransform4D g_c V)).symm
  change ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        ∏ ℓ : Link4D Nc, linkKerRatio G s a ℓ (V ℓ) (gaugeTransform4D g_c V ℓ) U) /
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) = 1
  rw [hfun, ymExpect4D_stapledBlockKer_gaugeTransform4D G hNf hs hs_conj a β g_c V]
  exact div_self hZ.ne'

/-- **`WIS1` (`integratedSliceRise_gaugeTransform4D_one`).** The rise of the integrated slice
    at a gauge image of the unit coarse field is zero. -/
theorem integratedSliceRise_gaugeTransform4D_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (g_c : Site4D Nc → G) :
    integratedSliceRise G s a β Nf
        (gaugeTransform4D g_c (fun _ : Link4D Nc ↦ (1 : G))) = 0 := by
  unfold integratedSliceRise
  rw [ymExpect4D_stapledBlockKer_gaugeTransform4D G hNf hs hs_conj a β g_c
    (fun _ : Link4D Nc ↦ (1 : G))]
  ring

/-- **`WIS1` (`oneParamField`).** The coarse field with values in a one-parameter subgroup: the
    link `e` carries `φ (A e)`, `A` a real link field. -/
def oneParamField {G : Type*} [Group G] {N : Fin 4 → ℕ} (φ : Multiplicative ℝ →* G)
    (A : Link4D N → ℝ) : Link4D N → G :=
  fun e ↦ φ (Multiplicative.ofAdd (A e))

/-- **`WIS1` (`oneParamGauge`).** The gauge field with values in a one-parameter subgroup: the
    site `x` carries `φ (lam x)`, `lam` a real site field. -/
def oneParamGauge {G : Type*} [Group G] {N : Fin 4 → ℕ} (φ : Multiplicative ℝ →* G)
    (lam : Site4D N → ℝ) : Site4D N → G :=
  fun x ↦ φ (Multiplicative.ofAdd (lam x))

/-- **`WIS1` (`gaugeTransform4D_oneParamGauge_oneParamField`).** Inside a one-parameter
    subgroup the gauge change by `lam` subtracts the lattice gradient of `lam` from the real
    link field. -/
theorem gaugeTransform4D_oneParamGauge_oneParamField {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (φ : Multiplicative ℝ →* G) (lam : Site4D N → ℝ) (A : Link4D N → ℝ) :
    gaugeTransform4D (oneParamGauge φ lam) (oneParamField φ A) =
      oneParamField φ (fun e ↦ A e - (lam (shiftSite4D e.1 e.2) - lam e.1)) := by
  funext e
  have harith : lam e.1 + A e + -lam (shiftSite4D e.1 e.2) =
      A e - (lam (shiftSite4D e.1 e.2) - lam e.1) := by ring
  change φ (Multiplicative.ofAdd (lam e.1)) * φ (Multiplicative.ofAdd (A e)) *
      (φ (Multiplicative.ofAdd (lam (shiftSite4D e.1 e.2))))⁻¹ =
    φ (Multiplicative.ofAdd (A e - (lam (shiftSite4D e.1 e.2) - lam e.1)))
  rw [← map_mul, ← map_inv, ← map_mul, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add, harith]

/-- **`WIS1` (`ymExpect4D_stapledBlockKer_oneParamField_sub_gradient`).** THE WARD IDENTITY
    ALONG A ONE-PARAMETER SUBGROUP: read on the real link fields through a one-parameter
    subgroup, Wilson's mean of the stapled kernel does not change when the lattice gradient of
    a real site field is subtracted from the link field. -/
theorem ymExpect4D_stapledBlockKer_oneParamField_sub_gradient (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (φ : Multiplicative ℝ →* G) (lam : Site4D Nc → ℝ) (A : Link4D Nc → ℝ) :
    ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (oneParamField φ (fun e ↦ A e - (lam (shiftSite4D e.1 e.2) - lam e.1)))) =
      ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (oneParamField φ A)) := by
  rw [← gaugeTransform4D_oneParamGauge_oneParamField φ lam A]
  exact ymExpect4D_stapledBlockKer_gaugeTransform4D G hNf hs hs_conj a β
    (oneParamGauge φ lam) (oneParamField φ A)

/-! ## Section 2 (`WIS2`). Layer turns -/

/-- **`WIS2` (`layerGauge`).** The gauge field that reads the coordinate `μ` alone. -/
def layerGauge {G : Type*} {N : Fin 4 → ℕ} (μ : Fin 4) (γ : ZMod (N μ) → G) : Site4D N → G :=
  fun x ↦ γ (x μ)

/-- **`WIS2` (`layerTurnField`).** The coarse field of layer turns of the direction `μ`: the
    link `(x, μ)` carries the turn of the layer `x μ`, every other link the unit. -/
def layerTurnField {G : Type*} [One G] {N : Fin 4 → ℕ} (μ : Fin 4) (t : ZMod (N μ) → G) :
    Link4D N → G :=
  fun e ↦ if e.2 = μ then t (e.1 μ) else 1

/-- **`WIS2` (`gaugeTransform4D_layerGauge_one`).** The gauge change by a field of the
    coordinate `μ` alone carries the unit field to the field of the layer turns
    `γ τ (γ (τ + 1))⁻¹`. -/
theorem gaugeTransform4D_layerGauge_one {G : Type*} [Group G] {N : Fin 4 → ℕ} (μ : Fin 4)
    (γ : ZMod (N μ) → G) :
    gaugeTransform4D (layerGauge μ γ) (fun _ : Link4D N ↦ (1 : G)) =
      layerTurnField μ (fun τ ↦ γ τ * (γ (τ + 1))⁻¹) := by
  funext e
  obtain ⟨x, ν⟩ := e
  change γ (x μ) * 1 * (γ (shiftSite4D x ν μ))⁻¹ =
    if ν = μ then γ (x μ) * (γ (x μ + 1))⁻¹ else 1
  by_cases hν : ν = μ
  · have hsh : shiftSite4D x ν μ = x μ + 1 := by
      subst hν
      unfold shiftSite4D
      exact Function.update_self _ _ _
    rw [ite_eq_left hν, hsh, mul_one]
  · have hne : μ ≠ ν := fun h ↦ hν h.symm
    have hsh : shiftSite4D x ν μ = x μ := by
      unfold shiftSite4D
      exact Function.update_of_ne hne (x ν + 1) x
    rw [ite_eq_right hν, hsh]
    group

/-- **`WIS2` (`integratedSliceRise_layerTurnField_of_gauge`).** LAYER TURNS WHOSE PRODUCT
    AROUND THE CIRCLE IS THE UNIT COST NOTHING: the field of the layer turns
    `γ τ (γ (τ + 1))⁻¹` has the integrated slice of the unit field. -/
theorem integratedSliceRise_layerTurnField_of_gauge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (μ : Fin 4)
    (γ : ZMod (Nc μ) → G) :
    integratedSliceRise G s a β Nf
        (layerTurnField (N := Nc) μ (fun τ ↦ γ τ * (γ (τ + 1))⁻¹)) = 0 := by
  rw [← gaugeTransform4D_layerGauge_one μ γ]
  exact integratedSliceRise_gaugeTransform4D_one G hNf hs hs_conj a β (layerGauge μ γ)

/-! ## Section 3 (`WIS3`). Two layers -/

/-- **`WIS3` (`oneLayerTurn`).** The turns of one layer: `w` on the layer `t`, the unit on the
    others. -/
def oneLayerTurn {G : Type*} [One G] {n : ℕ} (t : ZMod n) (w : G) : ZMod n → G :=
  fun τ ↦ if τ.val = t.val then w else 1

/-- **`WIS3` (`twoLayerTurn`).** The turns of two layers: `w⁻¹` on the layer `t₀`, `w` on the
    layer `t₁`, the unit on the others. -/
def twoLayerTurn {G : Type*} [Group G] {n : ℕ} (t₀ t₁ : ZMod n) (w : G) : ZMod n → G :=
  fun τ ↦ if τ.val = t₀.val then w⁻¹ else if τ.val = t₁.val then w else 1

/-- **`WIS3` (`twoLayerGauge`).** The gauge of two layers: `w` on the layers after `t₀` up to
    `t₁`, the unit on the others. -/
def twoLayerGauge {G : Type*} [One G] {n : ℕ} (t₀ t₁ : ZMod n) (w : G) : ZMod n → G :=
  fun τ ↦ if t₀.val < τ.val ∧ τ.val ≤ t₁.val then w else 1

/-- **`WIS3` (`twoLayerGauge_mul_inv_succ`).** The layer turns of the gauge of two layers are
    the turns of two layers: `w⁻¹` on `t₀`, `w` on `t₁`. -/
theorem twoLayerGauge_mul_inv_succ {G : Type*} [Group G] {n : ℕ} [NeZero n] {t₀ t₁ : ZMod n}
    (h01 : t₀.val < t₁.val) (w : G) (τ : ZMod n) :
    twoLayerGauge t₀ t₁ w τ * (twoLayerGauge t₀ t₁ w (τ + 1))⁻¹ = twoLayerTurn t₀ t₁ w τ := by
  have hτ := ZMod.val_lt τ
  have h1 := ZMod.val_lt t₁
  have hval : (τ + 1).val = (τ.val + 1) % n := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  simp only [twoLayerGauge, twoLayerTurn]
  rw [hval]
  by_cases hw : τ.val + 1 < n
  · rw [Nat.mod_eq_of_lt hw]
    split_ifs <;> first | omega | simp
  · have hn : τ.val + 1 = n := by omega
    rw [hn, Nat.mod_self]
    split_ifs <;> first | omega | simp

/-- **`WIS3` (`integratedSliceRise_twoLayerTurn`).** TWO LAYERS TURNED BY `w⁻¹` AND BY `w`
    COST NOTHING: for `t₀.val < t₁.val` the field of the two layer turns has the integrated
    slice of the unit field. -/
theorem integratedSliceRise_twoLayerTurn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (μ : Fin 4)
    {t₀ t₁ : ZMod (Nc μ)} (h01 : t₀.val < t₁.val) (w : G) :
    integratedSliceRise G s a β Nf
        (layerTurnField (N := Nc) μ (twoLayerTurn t₀ t₁ w)) = 0 := by
  have hfun : (fun τ : ZMod (Nc μ) ↦
        twoLayerGauge t₀ t₁ w τ * (twoLayerGauge t₀ t₁ w (τ + 1))⁻¹) =
      twoLayerTurn t₀ t₁ w := funext (twoLayerGauge_mul_inv_succ h01 w)
  rw [← hfun]
  exact integratedSliceRise_layerTurnField_of_gauge G hNf hs hs_conj a β μ
    (twoLayerGauge t₀ t₁ w)

/-! ## Section 4 (`WIS4`). The law of the two rises -/

/-- **`WIS4` (`unitKerRatio_twoLayerTurn_eq_mul`).** The kernel ratio of the field of two
    layer turns is the product of the kernel ratios of the two single layer turns. -/
theorem unitKerRatio_twoLayerTurn_eq_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (μ : Fin 4) {t₀ t₁ : ZMod (Nc μ)} (hne : t₀.val ≠ t₁.val) (w : G) (U : Link4D Nf → G) :
    unitKerRatio G s a (layerTurnField (N := Nc) μ (twoLayerTurn t₀ t₁ w)) U =
      unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) U *
        unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) U := by
  unfold unitKerRatio
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have h11 := linkKerRatio_self G hs a ℓ 1 U
  simp only [layerTurnField, twoLayerTurn, oneLayerTurn]
  split_ifs <;> first | omega | simp only [h11, mul_one, one_mul]

/-- **`WIS4` (`softFibreMean_twoLayer_unitKerRatio_mul_eq_one`).** The fibre mean, at the unit
    coarse field, of the product of the kernel ratios of the two single layer turns is one. -/
theorem softFibreMean_twoLayer_unitKerRatio_mul_eq_one (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (μ : Fin 4) {t₀ t₁ : ZMod (Nc μ)} (h01 : t₀.val < t₁.val) (w : G) :
    softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (fun U ↦ unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) U *
          unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) U) = 1 := by
  have hfun : (fun U : Link4D Nf → G ↦
        unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) U *
          unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) U) =
      unitKerRatio G (Nf := Nf) s a (layerTurnField (N := Nc) μ (twoLayerTurn t₀ t₁ w)) :=
    funext fun U ↦
      (unitKerRatio_twoLayerTurn_eq_mul G hs a μ (Nat.ne_of_lt h01) w U).symm
  have hrise := integratedSliceRise_twoLayerTurn G (Nf := Nf) hNf hs hs_conj a β μ h01 w
  rw [integratedSliceRise_eq_neg_log_softFibreMean G hs a β] at hrise
  have hpos : 0 < softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
      (unitKerRatio G (Nf := Nf) s a
        (layerTurnField (N := Nc) μ (twoLayerTurn t₀ t₁ w))) := by
    rw [softFibreMean_unitKerRatio G hs a β]
    exact div_pos (ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β _)
      (ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β _)
  rw [hfun]
  have hlog : Real.log (softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
      (unitKerRatio G (Nf := Nf) s a
        (layerTurnField (N := Nc) μ (twoLayerTurn t₀ t₁ w)))) = 0 := by linarith
  exact Real.eq_one_of_pos_of_log_eq_zero hpos hlog

/-- **`WIS4` (`layerTurns_rise_add_eq_neg_log_one_sub_fibreCov`).** THE LAW OF THE TWO RISES:
    for two layers `t₀.val < t₁.val` and every `w`, the rise of the integrated slice at the
    layer `t₀` turned by `w⁻¹` plus the rise at the layer `t₁` turned by `w` is minus the
    logarithm of one minus the fibre covariance, at the unit coarse field, of the kernel
    ratios of the two layers. -/
theorem layerTurns_rise_add_eq_neg_log_one_sub_fibreCov (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (μ : Fin 4) {t₀ t₁ : ZMod (Nc μ)} (h01 : t₀.val < t₁.val) (w : G) :
    integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) +
        integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) =
      -Real.log (1 -
        (softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
            (fun U ↦
              unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) U *
                unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) U) -
          softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (unitKerRatio G (Nf := Nf) s a
                (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹))) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (unitKerRatio G (Nf := Nf) s a
                (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w))))) := by
  have hZ := ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β
    (fun _ : Link4D Nc ↦ (1 : G))
  have hm0 : 0 < softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
      (unitKerRatio G (Nf := Nf) s a
        (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹))) := by
    rw [softFibreMean_unitKerRatio G hs a β]
    exact div_pos (ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β _) hZ
  have hm1 : 0 < softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
      (unitKerRatio G (Nf := Nf) s a
        (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w))) := by
    rw [softFibreMean_unitKerRatio G hs a β]
    exact div_pos (ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β _) hZ
  rw [softFibreMean_twoLayer_unitKerRatio_mul_eq_one G hNf hs hs_conj a β μ h01 w,
    sub_sub_cancel, integratedSliceRise_eq_neg_log_softFibreMean G hs a β,
    integratedSliceRise_eq_neg_log_softFibreMean G hs a β, Real.log_mul hm0.ne' hm1.ne']
  ring

/-- **`WIS4` (`abs_layerTurns_rise_add_le_of_abs_fibreCov_le`).** FROM A BOUND OF THE FIBRE
    COVARIANCE of the kernel ratios of the two layers, `ε ≤ 1 / 2`: the sum of the two rises
    is at most `2 ε` in absolute value. -/
theorem abs_layerTurns_rise_add_le_of_abs_fibreCov_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (μ : Fin 4) {t₀ t₁ : ZMod (Nc μ)} (h01 : t₀.val < t₁.val) (w : G) {ε : ℝ}
    (hε : ε ≤ 1 / 2)
    (hcov : |softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
            (fun U ↦
              unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) U *
                unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) U) -
          softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (unitKerRatio G (Nf := Nf) s a
                (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹))) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (unitKerRatio G (Nf := Nf) s a
                (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)))| ≤ ε) :
    |integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) +
        integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w))| ≤
      2 * ε := by
  rw [layerTurns_rise_add_eq_neg_log_one_sub_fibreCov G hNf hs hs_conj a β μ h01 w]
  set c : ℝ := softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
        (fun U ↦
          unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) U *
            unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) U) -
      softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (unitKerRatio G (Nf := Nf) s a
            (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹))) *
        softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
          (unitKerRatio G (Nf := Nf) s a
            (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w))) with hc
  have hε0 : 0 ≤ ε := (abs_nonneg c).trans hcov
  obtain ⟨hlo, hhi⟩ := abs_le.mp hcov
  have h1c : 0 < 1 - c := by linarith
  have hlow : c ≤ -Real.log (1 - c) := by
    have := Real.log_le_sub_one_of_pos h1c
    linarith
  have hF : 0 < Real.exp (-(2 * ε)) := Real.exp_pos _
  have hFE : Real.exp (-(2 * ε)) * Real.exp (2 * ε) = 1 := by
    rw [← Real.exp_add]
    simp
  have hE := Real.add_one_le_exp (2 * ε)
  have h1 : Real.exp (-(2 * ε)) * (2 * ε + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hE hF.le).trans_eq hFE
  have h2 : 1 ≤ (1 - ε) * (2 * ε + 1) := by
    nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)]
  have hexp : Real.exp (-(2 * ε)) ≤ 1 - ε :=
    le_of_mul_le_mul_right (h1.trans h2) (by linarith)
  have hup : -(2 * ε) ≤ Real.log (1 - c) :=
    (Real.le_log_iff_exp_le h1c).mpr (hexp.trans (by linarith))
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 5 (`WIS5`). The other side: one layer is not a gauge image -/

/-- **`WIS5` (`prod_layerGauge_turn_eq_one`).** In a commutative group the layer turns of a
    gauge image multiply to the unit over the circle. -/
theorem prod_layerGauge_turn_eq_one {G : Type*} [CommGroup G] {n : ℕ} [NeZero n]
    (γ : ZMod n → G) : ∏ τ : ZMod n, γ τ * (γ (τ + 1))⁻¹ = 1 := by
  have hsh : ∏ τ : ZMod n, γ (τ + 1) = ∏ τ : ZMod n, γ τ :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) γ
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hsh]
  exact mul_inv_cancel _

/-- **`WIS5` (`prod_oneLayerTurn`).** The turns of one layer multiply to `w`. -/
theorem prod_oneLayerTurn {G : Type*} [CommGroup G] {n : ℕ} [NeZero n] (t : ZMod n) (w : G) :
    ∏ τ : ZMod n, oneLayerTurn t w τ = w := by
  rw [Finset.prod_eq_single t]
  · simp [oneLayerTurn]
  · intro b _ hb
    have hv : b.val ≠ t.val := fun h ↦ hb (ZMod.val_injective n h)
    simp [oneLayerTurn, hv]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- **`WIS5` (`not_exists_gauge_oneLayerTurn`).** THE OTHER SIDE: in a commutative group one
    layer turned by `w ≠ 1` is not the field of layer turns of any gauge. -/
theorem not_exists_gauge_oneLayerTurn {G : Type*} [CommGroup G] {n : ℕ} [NeZero n]
    (t : ZMod n) {w : G} (hw : w ≠ 1) :
    ¬ ∃ γ : ZMod n → G, ∀ τ, γ τ * (γ (τ + 1))⁻¹ = oneLayerTurn t w τ := by
  rintro ⟨γ, hγ⟩
  have h1 := prod_layerGauge_turn_eq_one γ
  rw [Finset.prod_congr rfl fun τ _ ↦ hγ τ, prod_oneLayerTurn t w] at h1
  exact hw h1

/-! ## Section 6 (`WIS6`). The translations: the rise of a layer turn does not read the layer -/

/-- **`WIS6` (`ymExpect4D_stapledBlockKer_shiftConfig`).** Wilson's mean of the stapled kernel
    at a translate of a coarse field is its mean at the field. -/
theorem ymExpect4D_stapledBlockKer_shiftConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a β : ℝ) (v : Site4D Nc) (V : Link4D Nc → G) :
    ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (shiftConfig v V)) =
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
  have h := (coarseBoltzmann4D_and_decoration_stapled_shift_inv G hNf s a β 0 v V).1
  rw [coarseBoltzmann4D_eq_partition_mul hs β _ (shiftConfig v V),
    coarseBoltzmann4D_eq_partition_mul hs β _ V] at h
  exact mul_left_cancel₀ (wilsonPartition4D_pos G hs β Nf).ne' h

/-- **`WIS6` (`integratedSliceRise_shiftConfig`).** The rise of the integrated slice at a
    translate of a coarse field is its rise at the field. -/
theorem integratedSliceRise_shiftConfig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a β : ℝ) (v : Site4D Nc) (V : Link4D Nc → G) :
    integratedSliceRise G s a β Nf (shiftConfig v V) = integratedSliceRise G s a β Nf V := by
  unfold integratedSliceRise
  rw [ymExpect4D_stapledBlockKer_shiftConfig G hNf hs a β v V]

/-- **`WIS6` (`shiftConfig_layerTurnField`).** The translate of a field of layer turns is the
    field of the translated layer turns. -/
theorem shiftConfig_layerTurnField {G : Type*} [MeasurableSpace G] [One G] {N : Fin 4 → ℕ}
    (v : Site4D N) (μ : Fin 4) (t : ZMod (N μ) → G) :
    shiftConfig v (layerTurnField μ t) = layerTurnField μ (fun τ ↦ t (τ - v μ)) := by
  funext e
  obtain ⟨y, ν⟩ := e
  have h := shiftConfig_apply v (layerTurnField μ t) (y - v) ν
  rw [sub_add_cancel] at h
  rw [h]
  rfl

/-- **`WIS6` (`oneLayerTurn_sub`).** The turns of one layer read at a translated point are the
    turns of the translated layer. -/
theorem oneLayerTurn_sub {G : Type*} [One G] {n : ℕ} [NeZero n] (t c : ZMod n) (w : G) :
    (fun τ : ZMod n ↦ oneLayerTurn t w (τ - c)) = oneLayerTurn (t + c) w := by
  funext τ
  have hiff : (τ - c).val = t.val ↔ τ.val = (t + c).val := by
    constructor
    · intro h
      have h1 : τ - c = t := ZMod.val_injective n h
      rw [← h1, sub_add_cancel]
    · intro h
      have h1 : τ = t + c := ZMod.val_injective n h
      rw [h1, add_sub_cancel_right]
  simp only [oneLayerTurn, hiff]

/-- **`WIS6` (`integratedSliceRise_oneLayerTurn_add`).** The rise of the integrated slice at one
    layer turned by `w` is the same at the layer `t + c` and at the layer `t`. -/
theorem integratedSliceRise_oneLayerTurn_add (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a β : ℝ) (μ : Fin 4) (t c : ZMod (Nc μ)) (w : G) :
    integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn (t + c) w)) =
      integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t w)) := by
  have hv : (Function.update (0 : Site4D Nc) μ c) μ = c := by
    rw [Function.update_self]
  have hsh := shiftConfig_layerTurnField (Function.update (0 : Site4D Nc) μ c) μ
    (oneLayerTurn t w)
  rw [hv] at hsh
  rw [← oneLayerTurn_sub t c w, ← hsh]
  exact integratedSliceRise_shiftConfig G hNf hs a β _ _

/-- **`WIS6` (`integratedSliceRise_oneLayerTurn_layer_eq`).** THE RISE OF A LAYER TURN DOES NOT
    READ THE LAYER: for any two layers `t`, `t'` of the direction `μ` and every `w`. -/
theorem integratedSliceRise_oneLayerTurn_layer_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (a β : ℝ) (μ : Fin 4) (t t' : ZMod (Nc μ)) (w : G) :
    integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t' w)) =
      integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t w)) := by
  have h := integratedSliceRise_oneLayerTurn_add G (Nf := Nf) hNf hs a β μ t (t' - t) w
  rwa [add_sub_cancel] at h

/-- **`WIS6` (`layerTurn_rise_inv_add_rise_eq_neg_log_one_sub_fibreCov`).** THE COST OF A LAYER
    TURN AND OF ITS INVERSE, AT ONE LAYER: for every layer `t`, every pair of layers
    `t₀.val < t₁.val` and every `w`, the rise at the layer `t` turned by `w⁻¹` plus the rise at
    the same layer turned by `w` is minus the logarithm of one minus the fibre covariance, at
    the unit coarse field, of the kernel ratios of the layer `t₀` turned by `w⁻¹` and of the
    layer `t₁` turned by `w`. -/
theorem layerTurn_rise_inv_add_rise_eq_neg_log_one_sub_fibreCov (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (μ : Fin 4) (t : ZMod (Nc μ)) {t₀ t₁ : ZMod (Nc μ)} (h01 : t₀.val < t₁.val) (w : G) :
    integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t w⁻¹)) +
        integratedSliceRise G s a β Nf (layerTurnField (N := Nc) μ (oneLayerTurn t w)) =
      -Real.log (1 -
        (softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
            (fun U ↦
              unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹)) U *
                unitKerRatio G s a (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w)) U) -
          softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (unitKerRatio G (Nf := Nf) s a
                (layerTurnField (N := Nc) μ (oneLayerTurn t₀ w⁻¹))) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1))
              (unitKerRatio G (Nf := Nf) s a
                (layerTurnField (N := Nc) μ (oneLayerTurn t₁ w))))) := by
  rw [← integratedSliceRise_oneLayerTurn_layer_eq G (Nf := Nf) hNf hs a β μ t t₀ w⁻¹,
    ← integratedSliceRise_oneLayerTurn_layer_eq G (Nf := Nf) hNf hs a β μ t t₁ w]
  exact layerTurns_rise_add_eq_neg_log_one_sub_fibreCov G hNf hs hs_conj a β μ h01 w

end

end Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
