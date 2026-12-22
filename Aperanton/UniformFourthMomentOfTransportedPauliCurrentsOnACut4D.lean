/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
import Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D

/-!
# Fourth moments of transported Pauli currents on a cut

Allow an arbitrary finite list of distinct base links and a transport word
at each of them. At fixed order four the reflection estimate requires
only that β dominate 32 times the cube of the list size when each word
is no longer than the list. The squared norm of the weights is retained
exactly. Show also that a common extra rotation of all transported
loops preserves the sum of the three squared readings, pointwise.
-/

namespace Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D
open Aperanton.LayerReflectionConfig4D Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D Aperanton.CarrierSmallBallRate4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D

open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D
open Aperanton.ClayYangMillsDefs Aperanton

set_option autoImplicit false
noncomputable section


local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## The common rotation may depend on the whole configuration -/

theorem pauli_product (u v : G₂) :
    (∑ i, coordinate i u * coordinate i v) = χ u * χ v - 2 * χ (u * v) := by
  rw [su2_eq_su2OfPair u,su2_eq_su2OfPair v]
  let a := u.1.1 0 0
  let b := u.1.1 1 0
  let c := v.1.1 0 0
  let d := v.1.1 1 0
  have hu : Complex.normSq a + Complex.normSq b = 1 := su2_col0_normSq_sum u
  have hv : Complex.normSq c + Complex.normSq d = 1 := su2_col0_normSq_sum v
  obtain ⟨u₀,u₁,u₂⟩ := coordinate_pair a b hu
  obtain ⟨v₀,v₁,v₂⟩ := coordinate_pair c d hv
  let A := (su2OfPair a b hu).1.1
  let B := (su2OfPair c d hv).1.1
  change (∑ i, coordinate i (su2OfPair a b hu) * coordinate i (su2OfPair c d hv)) =
    (Matrix.trace A).re * (Matrix.trace B).re - 2 * (Matrix.trace (A * B)).re
  rw [Fin.sum_univ_three,u₀,u₁,u₂,v₀,v₁,v₂]
  simp [A,B,su2OfPair_val,Matrix.trace,Fin.sum_univ_two,Complex.mul_re]
  ring

theorem common_product (g h k u v : G₂) :
    (∑ i, reading (g * h) i u * reading (g * k) i v) =
      ∑ i, reading h i u * reading k i v := by
  simp only [reading_eq,pauli_product]
  rw [show g * h * u * (g * h)⁻¹ = g * (h * u * h⁻¹) * g⁻¹ by group,
    show g * k * v * (g * k)⁻¹ = g * (k * v * k⁻¹) * g⁻¹ by group,
    show g * (h * u * h⁻¹) * g⁻¹ * (g * (k * v * k⁻¹) * g⁻¹) =
      g * ((h * u * h⁻¹) * (k * v * k⁻¹)) * g⁻¹ by group]
  simp only [charPlaq_conj]

variable {ι : Type*}

def readSum (s : Finset ι) (w : ι → ℝ) (p H : ι → G₂) (i : Fin 3) :=
  ∑ t ∈ s, w t * reading (p t) i (H t)

theorem sum_power (s : Finset ι) (w : ι → ℝ) (p H : ι → G₂) :
    (∑ i, readSum s w p H i ^ 2) =
      ∑ x ∈ s, ∑ y ∈ s, w x * w y * ∑ i, reading (p x) i (H x) * reading (p y) i (H y) := by
  simp only [readSum,sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem common_sum (s : Finset ι) (w : ι → ℝ) (g : G₂) (p H : ι → G₂) :
    (∑ i, readSum s w (fun x ↦ g * p x) H i ^ 2) = ∑ i, readSum s w p H i ^ 2 := by
  rw [sum_power,sum_power]
  simp only [common_product]

theorem common_fourth (s : Finset ι) (w : ι → ℝ) (g : G₂) (p H : ι → G₂) (j : Fin 3) :
    readSum s w (fun x ↦ g * p x) H j ^ 4 ≤ 3 * ∑ i, readSum s w p H i ^ 4 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ ↦ (1 : ℝ)) (fun i ↦ readSum s w p H i ^ 2)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← pow_mul] at hh
  norm_num at hh
  have hj := Finset.single_le_sum (s := Finset.univ)
    (f := fun i ↦ readSum s w (fun x ↦ g * p x) H i ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [common_sum] at hj
  rw [show 4 = 2 * 2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hj 2).trans hh

/-! ## Finite families of parallel plaquettes with distinct base links -/

variable {Ms : Fin 3 → ℕ} [∀ i, NeZero (Ms i)] {m T : ℕ} {β Q : ℝ}
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "Ω" => (Link4D N → G₂)

def cutSum (m : ℕ) (e : Fin T → Link3D Ms) (w : Fin T → ℝ) (l : Fin T → Word Ms)
    (i : Fin 3) (U : Link4D (cons4 (2 * (m + 1)) Ms) → G₂) :=
  readSum Finset.univ w (fun t ↦ path (lo U) (l t))
    (fun t ↦ plaquetteHolonomy4D U (face m (e t))) i

def spread {A : Type*} (e : Fin T → Link3D Ms) (a : Fin T → A) (b : A) :=
  Function.extend e a (fun _ ↦ b)

omit [∀ i, NeZero (Ms i)] in
theorem spread_off {A : Type*} {e : Fin T → Link3D Ms} (a : Fin T → A) (b : A)
    {x : Link3D Ms} (hx : x ∉ Finset.univ.image e) : spread e a b x = b :=
  Function.extend_apply' _ _ _ (by simpa using hx)

set_option maxHeartbeats 480000 in
-- The cut and its reflected word are evaluated in both the slice and full link spaces.
theorem sum_spread {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (i : Fin 3) (U : Ω) :
    cutSum m e w l i U = measured χ (spread e w 0)
      (rotate (spread e l []) (fun _ ↦ axis i)) U := by
  let L := spread e l []
  let g := rotate L (fun _ ↦ axis i)
  let f (x : Link3D Ms) :=
    spread e w 0 x * current χ (g x (lo U)) (plaquetteHolonomy4D U (face m x))⁻¹
  have ht : (∑ x ∈ Finset.univ.image e, f x) = ∑ x, f x :=
    Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ by
      unfold f
      rw [spread_off w 0 hx,zero_mul])
  change _ = ∑ x, f x
  rw [← ht,Finset.sum_image he.injOn]
  simp only [f,g,L,rotate,spread,he.extend_apply]
  rfl

theorem cut_cont {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (i : Fin 3) :
    Continuous (cutSum m e w l i) := by
  rw [funext (sum_spread (m := m) he w l i)]
  exact continuous_measured su2FundRep _ _ _

theorem spread_sq {e : Fin T → Link3D Ms} (he : Function.Injective e) (w : Fin T → ℝ) :
    (∑ x, spread e w 0 x ^ 2) = ∑ t, w t ^ 2 := by
  have hh : (∑ x ∈ Finset.univ.image e, spread e w 0 x ^ 2) = ∑ x, spread e w 0 x ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) (fun x _ hx ↦ by rw [spread_off w 0 hx]; norm_num)
  rw [← hh,Finset.sum_image he.injOn]
  simp only [spread,he.extend_apply]

theorem spread_cost {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (hw : ∑ t, w t ^ 2 ≤ 1)
    (hL : ∀ t, (l t).length ≤ T) :
    budget (spread e w 0) (spread e l []) ^ 2 ≤ (T : ℝ) ^ 3 := by
  have hu := budget_sq (spread e w 0) (spread e l [])
  have hf : (fun x ↦ ((spread e l [] x).length : ℝ)) =
      spread e (fun t ↦ ((l t).length : ℝ)) 0 := by
    funext x
    by_cases hx : x ∈ Finset.univ.image e
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      simp only [spread,he.extend_apply]
    rw [spread_off _ _ hx,spread_off _ _ hx]
    simp
  simp_rw [spread_sq he,show ∀ x, ((spread e l [] x).length : ℝ) =
    spread e (fun t ↦ ((l t).length : ℝ)) 0 x from congrFun hf,spread_sq he] at hu
  have hh : (∑ t, ((l t).length : ℝ) ^ 2) ≤ (T : ℝ) ^ 3 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hL t) : ((l t).length : ℝ) ≤ T)
        2)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  exact hu.trans ((mul_le_of_le_one_left
    (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) hw).trans hh)

/-! ## Fourth moment at fixed order, including the normalization of the weights -/

def cutConstant := 2 * Real.exp 50 * (2 * Real.exp 2) ^ 2 * (Nat.factorial 2 : ℝ)

theorem cutConstant_pos : 0 < cutConstant := by
  unfold cutConstant
  have := Nat.factorial_pos 2
  positivity

theorem unit_cut (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k)
    (hb : 0 < β) {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (i : Fin 3)
    (hw : ∑ t, w t ^ 2 ≤ 1) (hL : ∀ t, (l t).length ≤ T) (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    ymExpect4D G₂ χ β N (fun U ↦ (β * cutSum m e w l i U ^ 2) ^ 2) ≤ cutConstant := by
  have hh := spread_cost he w l hw hL
  have ha : 16 * ((2 : ℕ) : ℝ) * budget (spread e w 0) (spread e l []) ^ 2 ≤ β := by
    push_cast
    linarith only [hh,ht]
  simp_rw [sum_spread he]
  exact su2_moderate hm hM hb _ _ _ (by rwa [spread_sq he]) 2 (by decide) ha

theorem cut_fourth (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k)
    (hb : 0 < β) {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (i : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hL : ∀ t, (l t).length ≤ T)
    (ht : 32 * (T : ℝ) ^ 3 ≤ β) :
    β ^ 2 * ymExpect4D G₂ χ β N (fun U ↦ cutSum m e w l i U ^ 4) ≤
      Q ^ 2 * cutConstant := by
  let v (t) := w t / Real.sqrt Q
  have hv : ∑ t, v t ^ 2 ≤ 1 := by
    simp only [v,div_pow,Real.sq_sqrt hq.le,← Finset.sum_div]
    exact (div_le_one hq).mpr hw
  have hh := unit_cut hm hM hb he v l i hv hL ht
  have heq (U : Ω) : cutSum m e w l i U = Real.sqrt Q * cutSum m e v l i U := by
    rw [cutSum,cutSum,readSum,readSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold v
    rw [← mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']
  have hf : (fun U ↦ β ^ 2 * cutSum m e w l i U ^ 4) =
      fun U ↦ Q ^ 2 * (β * cutSum m e v l i U ^ 2) ^ 2 := by
    funext U
    rw [heq,mul_pow,show (4 : ℕ) = 2 * 2 from rfl,pow_mul,Real.sq_sqrt hq.le]
    ring
  rw [← ymExpect4D_const_mul,hf,ymExpect4D_const_mul]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg Q)

end
end Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D
