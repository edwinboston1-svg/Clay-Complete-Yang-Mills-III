import Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D

/- KNOWN ANSWERS. -/

/-- The turns of two layers on the circle of five layers, in the group of the two signs: `w⁻¹`
    on the layer `1`, `w` on the layer `3`, the unit on the layer `0`. -/
theorem probe_twoLayerTurn_values :
    twoLayerTurn (1 : ZMod 5) 3 (-1 : ℤˣ) 1 = -1 ∧
      twoLayerTurn (1 : ZMod 5) 3 (-1 : ℤˣ) 3 = -1 ∧
      twoLayerTurn (1 : ZMod 5) 3 (-1 : ℤˣ) 0 = 1 := by decide

/-- The gauge of two layers is `w` on the layers `2` and `3`, the unit on the others. -/
theorem probe_twoLayerGauge_values :
    twoLayerGauge (1 : ZMod 5) 3 (-1 : ℤˣ) 1 = 1 ∧
      twoLayerGauge (1 : ZMod 5) 3 (-1 : ℤˣ) 2 = -1 ∧
      twoLayerGauge (1 : ZMod 5) 3 (-1 : ℤˣ) 3 = -1 ∧
      twoLayerGauge (1 : ZMod 5) 3 (-1 : ℤˣ) 4 = 1 := by decide

/-- The layer turns of that gauge are the turns of the two layers, on the whole circle. -/
theorem probe_gauge_identity_five (τ : ZMod 5) :
    twoLayerGauge (1 : ZMod 5) 3 (-1 : ℤˣ) τ * (twoLayerGauge (1 : ZMod 5) 3 (-1 : ℤˣ) (τ + 1))⁻¹ =
      twoLayerTurn (1 : ZMod 5) 3 (-1 : ℤˣ) τ :=
  twoLayerGauge_mul_inv_succ (by decide) (-1) τ

/-- THE OTHER SIDE: one layer turned by the sign `-1` on a circle of three layers is not the
    field of layer turns of any gauge. -/
theorem probe_one_layer_is_not_a_gauge_image :
    ¬ ∃ γ : ZMod 3 → ℤˣ, ∀ τ, γ τ * (γ (τ + 1))⁻¹ = oneLayerTurn (0 : ZMod 3) (-1 : ℤˣ) τ :=
  not_exists_gauge_oneLayerTurn 0 (by decide)

/-- A gauge that reads the first coordinate alone carries the unit field of the box of side
    two to a field of layer turns. -/
theorem probe_layer_gauge_on_the_box_of_side_two (N : Fin 4 → ℕ) (γ : ZMod (N 0) → ℤˣ) :
    gaugeTransform4D (layerGauge 0 γ) (fun _ : Link4D N ↦ (1 : ℤˣ)) =
      layerTurnField 0 (fun τ ↦ γ τ * (γ (τ + 1))⁻¹) :=
  gaugeTransform4D_layerGauge_one 0 γ

/-- Inside a one-parameter subgroup a gauge change subtracts a lattice gradient. -/
theorem probe_oneParam_gauge {G : Type*} [Group G] (φ : Multiplicative ℝ →* G)
    (lam : Site4D (fun _ ↦ 2) → ℝ) (A : Link4D (fun _ ↦ 2) → ℝ) :
    gaugeTransform4D (oneParamGauge φ lam) (oneParamField φ A) =
      oneParamField φ (fun e ↦ A e - (lam (shiftSite4D e.1 e.2) - lam e.1)) :=
  gaugeTransform4D_oneParamGauge_oneParamField φ lam A

#print axioms linkKerRatio_self
#print axioms stapledBlockKer_eq_mul_prod_linkKerRatio
#print axioms stapledBlockKer_eq_unit_mul_unitKerRatio
#print axioms softFibreMean_unitKerRatio
#print axioms integratedSliceRise_eq_neg_log_softFibreMean
#print axioms ymExpect4D_stapledBlockKer_gaugeTransform4D
#print axioms softFibreMean_prod_linkKerRatio_gaugeTransform4D
#print axioms integratedSliceRise_gaugeTransform4D_one
#print axioms gaugeTransform4D_oneParamGauge_oneParamField
#print axioms ymExpect4D_stapledBlockKer_oneParamField_sub_gradient
#print axioms gaugeTransform4D_layerGauge_one
#print axioms integratedSliceRise_layerTurnField_of_gauge
#print axioms twoLayerGauge_mul_inv_succ
#print axioms integratedSliceRise_twoLayerTurn
#print axioms unitKerRatio_twoLayerTurn_eq_mul
#print axioms softFibreMean_twoLayer_unitKerRatio_mul_eq_one
#print axioms layerTurns_rise_add_eq_neg_log_one_sub_fibreCov
#print axioms abs_layerTurns_rise_add_le_of_abs_fibreCov_le
#print axioms prod_layerGauge_turn_eq_one
#print axioms prod_oneLayerTurn
#print axioms not_exists_gauge_oneLayerTurn
#print axioms probe_twoLayerTurn_values
#print axioms probe_twoLayerGauge_values
#print axioms probe_gauge_identity_five
#print axioms probe_one_layer_is_not_a_gauge_image
#print axioms probe_layer_gauge_on_the_box_of_side_two
#print axioms probe_oneParam_gauge
