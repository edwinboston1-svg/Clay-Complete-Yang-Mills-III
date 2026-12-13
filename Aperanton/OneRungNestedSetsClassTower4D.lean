/-
  Aperanton.OneRungNestedSetsClassTower4D
  The one-rung conditional means over an increasing family of sets of fine links, at a fixed
  coarse field, form a tower of conditional expectations on the bounded measurable functions:
  the instance of root 912's structure on the lattice.
-/
import Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
import Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/-!
# The one-rung conditional means over nested sets of fine links as a tower on a class

`stepSetCondExpect S f Vc U` (root 894) is the conditional mean of `f` over the links of a set
`S` of the fine lattice, given the coarse field `Vc` and the fine links off `S`.

WHAT THE MODULE PROVES.

* `NST0` (`patchLinks_patchLinks`, `stepSetIntegral_patchLinks_self`,
  `stepSetPartition_patchLinks_self`, `stepSetCondExpect_patchLinks_self`,
  `stepSetIntegral_congr_set`, `integrable_stepSet_of_measurable`, `stepSetIntegral_add`,
  `stepSetIntegral_const_mul`, `stepSetIntegral_of_indep`, `stepSetIntegral_const`,
  `stepSetIntegral_mono`, `measurable_stepSetIntegral_of_measurable`,
  `continuous_stepSetPartition`). The one-rung integral on bounded measurable functions: it
  does not read the links of its set; it is additive, homogeneous, monotone; the integral of a
  function that does not read the links of the set is the partition integral times it; it is
  measurable in the configuration.
* `NST1` (`stepSetCondExpect_const`, `stepSetCondExpect_add`, `stepSetCondExpect_const_mul`,
  `stepSetCondExpect_mono`, `abs_stepSetCondExpect_le`, `measurable_stepSetCondExpect`,
  `stepSetCondExpect_tower`). The conditional mean on bounded measurable functions, and THE
  TOWER RULE: for `S_a ⊆ S`,
  `stepSetCondExpect S (stepSetCondExpect S_a f Vc ·) Vc U = stepSetCondExpect S f Vc U`
  (Fubini over `S = S_a ∪ (S \ S_a)` for bounded measurable integrands, root 913).
* `NST2` (`nested_of_step`, `stepSetClassTower`, `stepSetClassTower_E`,
  `stepSetClassTower_globalE`, `stepSetClassTower_adm`). THE INSTANCE: for an increasing family
  `S m` of sets of fine links, a set `S_top` that holds them all and a reference configuration
  `U_ref`, the maps `E m f = stepSetCondExpect (S m) f Vc ·` and the functional
  `globalE f = stepSetCondExpect S_top f Vc U_ref` are a `ClassCondExpectTower` on the bounded
  measurable functions of the fine configuration.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, continuous `s`, every
`a`, `β`, every pair of lattices and coarse field, every decidable set of fine links; bounded
measurable functions of the fine configuration.
-/

set_option autoImplicit false

namespace Aperanton.OneRungNestedSetsClassTower4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

noncomputable section

/-! ## Section 0 (`NST0`). The one-rung integral on bounded measurable functions -/

/-- Patching twice on one set keeps the last patch. -/
theorem patchLinks_patchLinks {G : Type*} {N : Fin 4 → ℕ} (S : Link4D N → Prop)
    [DecidablePred S] (u' u : Subtype S → G) (U : Link4D N → G) :
    patchLinks S u' (patchLinks S u U) = patchLinks S u' U := by
  funext e
  by_cases he : S e
  · rw [patchLinks_of_pos S u' _ he, patchLinks_of_pos S u' U he]
  · rw [patchLinks_of_neg S u' _ he, patchLinks_of_neg S u' U he, patchLinks_of_neg S u U he]

/-- The one-rung integral over `S` does not read the links of `S`. -/
theorem stepSetIntegral_patchLinks_self (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (u : Subtype S → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h Vc (patchLinks S u U) =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h Vc U := by
  unfold stepSetIntegral
  refine integral_congr_ae (Eventually.of_forall fun u' ↦ ?_)
  change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' (patchLinks S u U)) Vc *
      wilsonBoltzmann4D s β (patchLinks S u' (patchLinks S u U)) *
      h (patchLinks S u' (patchLinks S u U)) = _
  rw [patchLinks_patchLinks S u' u U]

/-- The partition integral over `S` does not read the links of `S`. -/
theorem stepSetPartition_patchLinks_self (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (u : Subtype S → G) (U : Link4D Nf → G) :
    stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc (patchLinks S u U) =
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U := by
  rw [stepSetPartition_eq_stepSetIntegral, stepSetPartition_eq_stepSetIntegral,
    stepSetIntegral_patchLinks_self]

/-- The one-rung conditional mean over `S` does not read the links of `S`. -/
theorem stepSetCondExpect_patchLinks_self (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (u : Subtype S → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc (patchLinks S u U) =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U := by
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div, stepSetIntegral_patchLinks_self,
    stepSetPartition_patchLinks_self]

/-- Two sets of fine links with the same members have the same one-rung integral. -/
theorem stepSetIntegral_congr_set (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S S' : Link4D Nf → Prop)
    [i₁ : DecidablePred S] [i₂ : DecidablePred S'] (h : ∀ e : Link4D Nf, S e ↔ S' e)
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S F Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S' F Vc U := by
  have hS : S = S' := funext fun e ↦ propext (h e)
  subst hS
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

/-- For a bounded measurable `h` the integrand of the one-rung integral is integrable. -/
theorem integrable_stepSet_of_measurable (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h : (Link4D Nf → G) → ℝ} (hh_m : Measurable h) {Bh : ℝ} (hh_b : ∀ U, |h U| ≤ Bh)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    Integrable (fun u : Subtype S → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U) * h (patchLinks S u U))
      (Measure.pi fun _ : Subtype S ↦ probHaar G) := by
  have hfield : Continuous (fun u : Subtype S → G ↦ patchLinks S u U) :=
    (continuous_patchLinks_pair G S).comp ((continuous_const (y := U)).prodMk continuous_id)
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U') :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)
  have hwp : Continuous (fun u : Subtype S → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U)) := hw.comp hfield
  have hdom : Integrable (fun u : Subtype S → G ↦
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U)) * Bh)
      (Measure.pi fun _ : Subtype S ↦ probHaar G) :=
    (hwp.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmeas : Measurable (fun u : Subtype S → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U) * h (patchLinks S u U)) :=
    hwp.measurable.mul (hh_m.comp hfield.measurable)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  have hwpos : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
      wilsonBoltzmann4D s β (patchLinks S u U) :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hwpos]
  exact mul_le_mul_of_nonneg_left (hh_b _) hwpos.le

/-- The one-rung integral of a sum of bounded measurable functions. -/
theorem stepSetIntegral_add (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h₁ h₂ : (Link4D Nf → G) → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {B₁ B₂ : ℝ} (hb₁ : ∀ U, |h₁ U| ≤ B₁) (hb₂ : ∀ U, |h₂ U| ≤ B₂)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ h₁ U' + h₂ U') Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h₁ Vc U +
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h₂ Vc U := by
  have hi₁ := integrable_stepSet_of_measurable G hs a β S hh₁ hb₁ Vc U
  have hi₂ := integrable_stepSet_of_measurable G hs a β S hh₂ hb₂ Vc U
  unfold stepSetIntegral
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  change _ * _ * (h₁ (patchLinks S u U) + h₂ (patchLinks S u U)) =
    _ * _ * h₁ (patchLinks S u U) + _ * _ * h₂ (patchLinks S u U)
  ring

/-- The one-rung integral of a constant multiple. -/
theorem stepSetIntegral_const_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S] (c : ℝ)
    (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ c * h U') Vc U =
      c * stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h Vc U := by
  unfold stepSetIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  change _ * _ * (c * h (patchLinks S u U)) = c * (_ * _ * h (patchLinks S u U))
  ring

/-- The one-rung integral of a function that does not read the links of the set. -/
theorem stepSetIntegral_of_indep (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {g : (Link4D Nf → G) → ℝ} (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hg : ∀ u : Subtype S → G, g (patchLinks S u U) = g U) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U =
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U * g U := by
  unfold stepSetIntegral stepSetPartition
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  change _ * _ * g (patchLinks S u U) = _ * _ * g U
  rw [hg u]

/-- The one-rung integral of a constant. -/
theorem stepSetIntegral_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S] (c : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ c) Vc U =
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U * c :=
  stepSetIntegral_of_indep G s a β S (g := fun _ ↦ c) Vc U (fun _ ↦ rfl)

/-- The one-rung integral is monotone on bounded measurable functions. -/
theorem stepSetIntegral_mono (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h₁ h₂ : (Link4D Nf → G) → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {B₁ B₂ : ℝ} (hb₁ : ∀ U, |h₁ U| ≤ B₁) (hb₂ : ∀ U, |h₂ U| ≤ B₂)
    (hle : ∀ U, h₁ U ≤ h₂ U) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h₁ Vc U ≤
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h₂ Vc U := by
  have hi₁ := integrable_stepSet_of_measurable G hs a β S hh₁ hb₁ Vc U
  have hi₂ := integrable_stepSet_of_measurable G hs a β S hh₂ hb₂ Vc U
  unfold stepSetIntegral
  refine integral_mono hi₁ hi₂ fun u ↦ ?_
  have hwpos : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
      wilsonBoltzmann4D s β (patchLinks S u U) :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  exact mul_le_mul_of_nonneg_left (hle _) hwpos.le

/-- The one-rung integral of a bounded measurable function is measurable in the
    configuration. -/
theorem measurable_stepSetIntegral_of_measurable (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h : (Link4D Nf → G) → ℝ} (hh_m : Measurable h) (Vc : Link4D Nc → G) :
    Measurable (fun U : Link4D Nf → G ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h Vc U) := by
  have hpatch : Continuous (fun p : (Link4D Nf → G) × (Subtype S → G) ↦
      patchLinks S p.2 p.1) := continuous_patchLinks_pair G S
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U') :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)
  have hF : Measurable (fun p : (Link4D Nf → G) × (Subtype S → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S p.2 p.1) Vc *
        wilsonBoltzmann4D s β (patchLinks S p.2 p.1) * h (patchLinks S p.2 p.1)) :=
    (hw.comp hpatch).measurable.mul (hh_m.comp hpatch.measurable)
  have hsm := hF.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Subtype S ↦ probHaar G)
  exact hsm.measurable

/-- The partition integral is continuous in the configuration. -/
theorem continuous_stepSetPartition (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) :
    Continuous (fun U : Link4D Nf → G ↦
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U) := by
  have h := continuous_stepSetIntegral G (Nf := Nf) (Nc := Nc) hs a β S
    (h := fun _ ↦ (1 : ℝ)) continuous_const Vc
  have e : (fun U : Link4D Nf → G ↦ stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U) =
      fun U ↦ stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ (1 : ℝ)) Vc U :=
    funext fun U ↦ stepSetPartition_eq_stepSetIntegral G s a β S Vc U
  rw [e]
  exact h

/-! ## Section 1 (`NST1`). The one-rung conditional mean on bounded measurable functions -/

/-- The conditional mean of a constant is the constant. -/
theorem stepSetCondExpect_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (c : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ c) Vc U = c := by
  have hP0 := (stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S Vc U).ne'
  rw [stepSetCondExpect_eq_div, stepSetIntegral_const]
  field_simp

/-- The conditional mean of a sum. -/
theorem stepSetCondExpect_add (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h₁ h₂ : (Link4D Nf → G) → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {B₁ B₂ : ℝ} (hb₁ : ∀ U, |h₁ U| ≤ B₁) (hb₂ : ∀ U, |h₂ U| ≤ B₂)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ h₁ U' + h₂ U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h₁ Vc U +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h₂ Vc U := by
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div, stepSetCondExpect_eq_div,
    stepSetIntegral_add G hs a β S hh₁ hh₂ hb₁ hb₂ Vc U, add_div]

/-- The conditional mean of a constant multiple. -/
theorem stepSetCondExpect_const_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S] (c : ℝ)
    (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ c * h U') Vc U =
      c * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U := by
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div, stepSetIntegral_const_mul,
    mul_div_assoc]

/-- The conditional mean is monotone on bounded measurable functions. -/
theorem stepSetCondExpect_mono (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h₁ h₂ : (Link4D Nf → G) → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {B₁ B₂ : ℝ} (hb₁ : ∀ U, |h₁ U| ≤ B₁) (hb₂ : ∀ U, |h₂ U| ≤ B₂)
    (hle : ∀ U, h₁ U ≤ h₂ U) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h₁ Vc U ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h₂ Vc U := by
  have hP := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S Vc U
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div]
  exact div_le_div_of_nonneg_right
    (stepSetIntegral_mono G hs a β S hh₁ hh₂ hb₁ hb₂ hle Vc U) hP.le

/-- The conditional mean of a function bounded by `B` is bounded by `B`. -/
theorem abs_stepSetCondExpect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h : (Link4D Nf → G) → ℝ} (hh : Measurable h) {B : ℝ} (hb : ∀ U, |h U| ≤ B)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U| ≤ B := by
  have hcB : ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ B) U'| ≤ |B| :=
    fun _ ↦ le_rfl
  have hcnB : ∀ U' : Link4D Nf → G, |(fun _ : Link4D Nf → G ↦ -B) U'| ≤ |B| :=
    fun _ ↦ le_of_eq (abs_neg B)
  have h1 := stepSetCondExpect_mono G hs a β S hh measurable_const hb hcB
    (fun U' ↦ (abs_le.mp (hb U')).2) Vc U
  have h2 := stepSetCondExpect_mono G hs a β S measurable_const hh hcnB hb
    (fun U' ↦ (abs_le.mp (hb U')).1) Vc U
  rw [stepSetCondExpect_const G hs a β S B Vc U] at h1
  rw [stepSetCondExpect_const G hs a β S (-B) Vc U] at h2
  exact abs_le.mpr ⟨h2, h1⟩

/-- The conditional mean of a bounded measurable function is measurable in the
    configuration. -/
theorem measurable_stepSetCondExpect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h : (Link4D Nf → G) → ℝ} (hh : Measurable h) (Vc : Link4D Nc → G) :
    Measurable (fun U : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U) :=
  (measurable_stepSetIntegral_of_measurable G hs a β S hh Vc).div
    (continuous_stepSetPartition G hs a β S Vc).measurable

/-- **`NST1` (`stepSetCondExpect_tower`).** THE TOWER RULE OF THE ONE-RUNG CONDITIONAL MEANS
    OVER NESTED SETS OF FINE LINKS, FOR BOUNDED MEASURABLE FUNCTIONS. -/
theorem stepSetCondExpect_tower (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U, |f U| ≤ B)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U := by
  have hg_m := measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hf_m Vc
  have hg_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U'| ≤ B :=
    fun U' ↦ abs_stepSetCondExpect_le G hs a β S_a hf_m hf_b Vc U'
  -- the inner one-rung integral of the conditional mean is the one-rung integral
  have hkey : ∀ U' : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a
          (fun U'' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U'') Vc U' =
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U' := fun U' ↦ by
    have hP0 := (stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S_a Vc U').ne'
    rw [stepSetIntegral_of_indep G s a β S_a Vc U'
        (fun u ↦ stepSetCondExpect_patchLinks_self G s a β S_a f Vc u U'),
      stepSetCondExpect_eq_div]
    field_simp
  -- the complement of `S_a` in `S`
  have hdisj : ∀ e : Link4D Nf, S_a e → ¬ (S e ∧ ¬ S_a e) := fun _ ha hb ↦ hb.2 ha
  have hiff : ∀ e : Link4D Nf, (S_a e ∨ (S e ∧ ¬ S_a e)) ↔ S e := fun e ↦
    ⟨fun h ↦ h.elim (hsub e) And.left,
     fun hS ↦ if ha : S_a e then Or.inl ha else Or.inr ⟨hS, ha⟩⟩
  obtain ⟨_, hFg⟩ := stepSetIntegral_union_eq_of_measurable G (Nf := Nf) (Nc := Nc) hs a β
    S_a (fun e ↦ S e ∧ ¬ S_a e) hdisj hg_m hg_b Vc U
  obtain ⟨_, hFf⟩ := stepSetIntegral_union_eq_of_measurable G (Nf := Nf) (Nc := Nc) hs a β
    S_a (fun e ↦ S e ∧ ¬ S_a e) hdisj hf_m hf_b Vc U
  have hI : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U') Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U := by
    rw [← stepSetIntegral_congr_set G s a β _ S hiff _ Vc U,
      ← stepSetIntegral_congr_set G s a β _ S hiff f Vc U, hFg, hFf]
    exact integral_congr_ae (Eventually.of_forall fun u_b ↦ hkey _)
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div, hI]

/-! ## Section 2 (`NST2`). The instance -/

/-- A family of sets that grows by one step is monotone. -/
theorem nested_of_step {N : Fin 4 → ℕ} (S : ℕ → Link4D N → Prop)
    (hmono : ∀ (m : ℕ) (e : Link4D N), S m e → S (m + 1) e) {m M : ℕ} (hmM : m ≤ M)
    (e : Link4D N) (he : S m e) : S M e := by
  induction M, hmM using Nat.le_induction with
  | base => exact he
  | succ k _ ih => exact hmono k e ih

/-- **`NST2` (`stepSetClassTower`).** THE ONE-RUNG CONDITIONAL MEANS OVER AN INCREASING FAMILY
    OF SETS OF FINE LINKS, AT A FIXED COARSE FIELD, AS A TOWER ON THE BOUNDED MEASURABLE
    FUNCTIONS. -/
def stepSetClassTower (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) : ClassCondExpectTower (Link4D Nf → G) where
  Adm := fun f ↦ Measurable f ∧ ∃ B : ℝ, ∀ U, |f U| ≤ B
  E := fun m f U ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (S m) f Vc U
  globalE := fun f ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_top f Vc U_ref
  adm_const := fun c ↦ ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩
  adm_add := fun {f g} hf hg ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact ⟨hf.1.add hg.1, Bf + Bg,
      fun U ↦ (abs_add_le _ _).trans (add_le_add (hBf U) (hBg U))⟩
  adm_mul := fun {f g} hf hg ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    refine ⟨hf.1.mul hg.1, |Bf| * |Bg|, fun U ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hBf U).trans (le_abs_self Bf)) ((hBg U).trans (le_abs_self Bg))
      (abs_nonneg _) (abs_nonneg _)
  adm_E := fun m {f} hf ↦ by
    obtain ⟨B, hB⟩ := hf.2
    exact ⟨measurable_stepSetCondExpect G hs a β (S m) hf.1 Vc, B,
      fun U ↦ abs_stepSetCondExpect_le G hs a β (S m) hf.1 hB Vc U⟩
  E_const := fun m c U ↦ stepSetCondExpect_const G hs a β (S m) c Vc U
  globalE_const := fun c ↦ stepSetCondExpect_const G hs a β S_top c Vc U_ref
  E_add := fun m {f g} hf hg U ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpect_add G hs a β (S m) hf.1 hg.1 hBf hBg Vc U
  globalE_add := fun {f g} hf hg ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpect_add G hs a β S_top hf.1 hg.1 hBf hBg Vc U_ref
  E_smul := fun m c {f} _ U ↦ stepSetCondExpect_const_mul G s a β (S m) c f Vc U
  globalE_smul := fun c {f} _ ↦ stepSetCondExpect_const_mul G s a β S_top c f Vc U_ref
  E_mono := fun m {f g} hf hg hle U ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpect_mono G hs a β (S m) hf.1 hg.1 hBf hBg hle Vc U
  globalE_mono := fun {f g} hf hg hle ↦ by
    obtain ⟨Bf, hBf⟩ := hf.2
    obtain ⟨Bg, hBg⟩ := hg.2
    exact stepSetCondExpect_mono G hs a β S_top hf.1 hg.1 hBf hBg hle Vc U_ref
  E_tower := fun {m M} hmM {f} hf U ↦ by
    obtain ⟨B, hB⟩ := hf.2
    exact stepSetCondExpect_tower G hs a β (S m) (S M)
      (fun e he ↦ nested_of_step S hmono hmM e he) hf.1 hB Vc U
  globalE_tower := fun m {f} hf ↦ by
    obtain ⟨B, hB⟩ := hf.2
    exact stepSetCondExpect_tower G hs a β (S m) S_top (htop m) hf.1 hB Vc U_ref

/-- The conditional means of the instance. -/
theorem stepSetClassTower_E (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) (m : ℕ) (f : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G) :
    (stepSetClassTower G hs a β Vc S hmono S_top htop U_ref).E m f U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (S m) f Vc U :=
  rfl

/-- The mean of the instance. -/
theorem stepSetClassTower_globalE (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) (f : (Link4D Nf → G) → ℝ) :
    (stepSetClassTower G hs a β Vc S hmono S_top htop U_ref).globalE f =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_top f Vc U_ref :=
  rfl

/-- The admissible functions of the instance are the bounded measurable ones. -/
theorem stepSetClassTower_adm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G) (f : (Link4D Nf → G) → ℝ) :
    (stepSetClassTower G hs a β Vc S hmono S_top htop U_ref).Adm f ↔
      (Measurable f ∧ ∃ B : ℝ, ∀ U, |f U| ≤ B) :=
  Iff.rfl

end

end Aperanton.OneRungNestedSetsClassTower4D
