/-
  Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
  The density of one block step (the kernel to a fixed coarse field times Wilson's weight) at
  two fine fields, compared link by link and plaquette by plaquette; and the one-rung
  conditional weight of an event bounded by a density ratio over the Haar mass of a
  neighbourhood.
-/
import Aperanton.StapledLinkKernelPathDeficitTwoSided4D
import Aperanton.OneRungNestedSetsClassTower4D

/-!
# The density ratio of the block step at two fine fields, and a conditional weight from it

The density of one block step at a fixed coarse field `V` is
`w(U) = stapledBlockKer G s a U V * wilsonBoltzmann4D s β U`, `s = charPlaq G R`.

WHAT THE MODULE PROVES.

* `DRW1` (`blockStepDensity_le_of_two_fields`). THE DENSITY AT TWO FINE FIELDS. Let `U₁`, `U₂`
  be fine fields, `T_ℓ` a set of coarse links outside of which the link kernels at `V` agree,
  `T_p` a set of plaquettes outside of which the plaquette values agree. Then for `d ≥ 1`,
  `a ≥ 0` and any reference values `v₀`:

      w(U₁) ≤ C_K ^ |T_ℓ| *
        exp (a Σ_{ℓ ∈ T_ℓ} (Δ₂ ℓ (V ℓ) - (Δ₁ ℓ (V ℓ) - Δ₁ ℓ (v₀ ℓ)))
             + β Σ_{p ∈ T_p} ((d - s₂ p) - (d - s₁ p))) * w(U₂),

  `C_K = e (4 d³ (1 + a))^(2 d²)`, `Δ_i` the mean path deficit of root 918 in `U_i`, `s_i p`
  the plaquette value in `U_i`. Only the links of `T_ℓ` and the plaquettes of `T_p` enter.
* `DRW2` (`stepSetIntegral_indicator_mul_measure_le`,
  `stepSetCondExpect_indicator_mul_measure_le`). A CONDITIONAL WEIGHT FROM A DENSITY RATIO.
  For a set `S` of fine links, a configuration `U` and measurable events `A`, `N` of the fine
  field: if `w(U₁) ≤ θ w(U₂)` for every two patches `U₁ ∈ A`, `U₂ ∈ N` of `U` on `S`, then

      stepSetIntegral S 1_A * Haar {u' | patch u' U ∈ N} ≤ θ * stepSetPartition S,
      stepSetCondExpect S 1_A * Haar {u' | patch u' U ∈ N} ≤ θ.

* `DRW3` (`pi_ball_mass_ge`). THE MASS OF A PRODUCT OF SMALL BALLS: for centres `c i`, a
  natural `M ≥ 1` and `4 d² < ε M²`, the product Haar mass of
  `{u | ∀ i, d - s((c i)⁻¹ u i) < ε}` is at least `((M ^ (2 d²))⁻¹) ^ (number of factors)`.
* `DRW4` (`stepSetCondExpect_indicator_le_of_ball`). THE CONDITIONAL WEIGHT OF AN EVENT
  AGAINST A PRODUCT OF SMALL BALLS: if the density at every patch in `A` is at most `θ` times
  the density at every patch whose values on `S` lie within the deficit `ε` of the centres
  `c`, then `stepSetCondExpect S 1_A ≤ θ (M ^ (2 d²)) ^ |S|`.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure and every continuous
unitary representation of dimension `d` (`d ≥ 1`, `a ≥ 0` in `DRW1`); every pair of lattices,
fine fields, coarse field; in `DRW2` every continuous `s`, every decidable set of fine links,
measurable events `A`, `N` and `θ ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D

noncomputable section

/-! ## Section 1 (`DRW1`). The density at two fine fields -/

/-- **`DRW1` (`blockStepDensity_le_of_two_fields`).** THE DENSITY OF THE BLOCK STEP AT TWO FINE
    FIELDS, LINK BY LINK AND PLAQUETTE BY PLAQUETTE. -/
theorem blockStepDensity_le_of_two_fields (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (U₁ U₂ : Link4D Nf → G) (V : Link4D Nc → G)
    (T_ℓ : Finset (Link4D Nc)) (T_p : Finset (Plaquette4D Nf))
    (hℓ : ∀ ℓ ∉ T_ℓ, stapledLinkKer G (charPlaq G R) a U₁ ℓ (V ℓ) =
      stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ))
    (hp : ∀ p ∉ T_p, charPlaq G R (plaquetteHolonomy4D U₁ p) =
      charPlaq G R (plaquetteHolonomy4D U₂ p))
    (v₀ : Link4D Nc → G) :
    stapledBlockKer G (charPlaq G R) a U₁ V * wilsonBoltzmann4D (charPlaq G R) β U₁ ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ T_ℓ.card *
        Real.exp (a * ∑ ℓ ∈ T_ℓ, (stapledPathDeficit R U₂ ℓ (V ℓ) -
              (stapledPathDeficit R U₁ ℓ (V ℓ) - stapledPathDeficit R U₁ ℓ (v₀ ℓ))) +
            β * ∑ p ∈ T_p, (((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) -
              ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p)))) *
        (stapledBlockKer G (charPlaq G R) a U₂ V * wilsonBoltzmann4D (charPlaq G R) β U₂) := by
  classical
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  have hCK0 : 0 ≤ CK := by rw [hCK]; positivity
  obtain ⟨e, he⟩ : ∃ e : Link4D Nc → ℝ, e = fun ℓ ↦
      stapledPathDeficit R U₂ ℓ (V ℓ) -
        (stapledPathDeficit R U₁ ℓ (V ℓ) - stapledPathDeficit R U₁ ℓ (v₀ ℓ)) := ⟨_, rfl⟩
  -- one coarse link
  have hlink : ∀ ℓ : Link4D Nc, stapledLinkKer G (charPlaq G R) a U₁ ℓ (V ℓ) ≤
      CK * Real.exp (a * e ℓ) * stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := fun ℓ ↦ by
    have hup := stapledLinkKer_le_poly_mul_exp_deficit G R hd a U₁ ℓ (V ℓ) (v₀ ℓ)
    rw [abs_of_nonneg ha, ← hCK] at hup
    have hlo := exp_neg_mul_deficit_le_stapledLinkKer G R ha U₂ ℓ (V ℓ)
    have h1 : 1 ≤ Real.exp (a * stapledPathDeficit R U₂ ℓ (V ℓ)) *
        stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) :=
      calc (1 : ℝ) = Real.exp (a * stapledPathDeficit R U₂ ℓ (V ℓ)) *
            Real.exp (-a * stapledPathDeficit R U₂ ℓ (V ℓ)) := by
            rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp (a * stapledPathDeficit R U₂ ℓ (V ℓ)) *
            stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) :=
            mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
    have hexp : Real.exp (a * e ℓ) =
        Real.exp (-a * (stapledPathDeficit R U₁ ℓ (V ℓ) - stapledPathDeficit R U₁ ℓ (v₀ ℓ))) *
          Real.exp (a * stapledPathDeficit R U₂ ℓ (V ℓ)) := by
      rw [← Real.exp_add, he]
      congr 1
      ring
    calc stapledLinkKer G (charPlaq G R) a U₁ ℓ (V ℓ)
        ≤ CK * Real.exp (-a * (stapledPathDeficit R U₁ ℓ (V ℓ) -
            stapledPathDeficit R U₁ ℓ (v₀ ℓ))) := hup
      _ = CK * Real.exp (-a * (stapledPathDeficit R U₁ ℓ (V ℓ) -
            stapledPathDeficit R U₁ ℓ (v₀ ℓ))) * 1 := (mul_one _).symm
      _ ≤ CK * Real.exp (-a * (stapledPathDeficit R U₁ ℓ (V ℓ) -
            stapledPathDeficit R U₁ ℓ (v₀ ℓ))) *
          (Real.exp (a * stapledPathDeficit R U₂ ℓ (V ℓ)) *
            stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hCK0 (Real.exp_pos _).le)
      _ = CK * Real.exp (a * e ℓ) * stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := by
          rw [hexp]
          ring
  -- the links of `T_ℓ`
  have hprodT : ∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₁ ℓ (V ℓ) ≤
      ∏ ℓ ∈ T_ℓ, CK * Real.exp (a * e ℓ) * stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) :=
    Finset.prod_le_prod₀ (fun ℓ _ ↦ (stapledLinkKer_pos G hs a U₁ ℓ (V ℓ)).le)
      (fun ℓ _ ↦ hlink ℓ)
  have hprod_eq : ∏ ℓ ∈ T_ℓ,
      CK * Real.exp (a * e ℓ) * stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) =
      CK ^ T_ℓ.card * Real.exp (a * ∑ ℓ ∈ T_ℓ, e ℓ) *
        ∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum,
      Real.exp_sum]
  -- the two kernels
  have hK1 : stapledBlockKer G (charPlaq G R) a U₁ V =
      (∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₁ ℓ (V ℓ)) *
        ∏ ℓ ∈ T_ℓᶜ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := by
    unfold stapledBlockKer
    rw [← Finset.prod_mul_prod_compl T_ℓ]
    congr 1
    exact Finset.prod_congr rfl fun ℓ hℓ' ↦ hℓ ℓ (Finset.mem_compl.mp hℓ')
  have hK2 : stapledBlockKer G (charPlaq G R) a U₂ V =
      (∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ)) *
        ∏ ℓ ∈ T_ℓᶜ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := by
    unfold stapledBlockKer
    rw [← Finset.prod_mul_prod_compl T_ℓ]
  have hcompl0 : 0 ≤ ∏ ℓ ∈ T_ℓᶜ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) :=
    Finset.prod_nonneg fun ℓ _ ↦ (stapledLinkKer_pos G hs a U₂ ℓ (V ℓ)).le
  -- Wilson's weight
  have hcomplp : ∑ p ∈ T_pᶜ, charPlaq G R (plaquetteHolonomy4D U₁ p) =
      ∑ p ∈ T_pᶜ, charPlaq G R (plaquetteHolonomy4D U₂ p) :=
    Finset.sum_congr rfl fun p hp' ↦ hp p (Finset.mem_compl.mp hp')
  have h1 : ∑ p : Plaquette4D Nf, charPlaq G R (plaquetteHolonomy4D U₁ p) =
      ∑ p ∈ T_p, charPlaq G R (plaquetteHolonomy4D U₁ p) +
        ∑ p ∈ T_pᶜ, charPlaq G R (plaquetteHolonomy4D U₂ p) := by
    rw [← Finset.sum_add_sum_compl T_p, hcomplp]
  have h2 : ∑ p : Plaquette4D Nf, charPlaq G R (plaquetteHolonomy4D U₂ p) =
      ∑ p ∈ T_p, charPlaq G R (plaquetteHolonomy4D U₂ p) +
        ∑ p ∈ T_pᶜ, charPlaq G R (plaquetteHolonomy4D U₂ p) :=
    (Finset.sum_add_sum_compl T_p _).symm
  have h3 : ∑ p ∈ T_p, (((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) -
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p))) =
      ∑ p ∈ T_p, charPlaq G R (plaquetteHolonomy4D U₁ p) -
        ∑ p ∈ T_p, charPlaq G R (plaquetteHolonomy4D U₂ p) := by
    simp only [Finset.sum_sub_distrib]
    ring
  have hW : wilsonBoltzmann4D (charPlaq G R) β U₁ =
      Real.exp (β * ∑ p ∈ T_p, (((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) -
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p)))) *
        wilsonBoltzmann4D (charPlaq G R) β U₂ := by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [← Real.exp_add]
    congr 1
    rw [h1, h2, h3]
    ring
  have hW2pos : 0 < wilsonBoltzmann4D (charPlaq G R) β U₂ := wilsonBoltzmann4D_pos _ β _
  rw [hK1, hK2, hW, ← hCK, ← he, Real.exp_add]
  have hstep : (∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₁ ℓ (V ℓ)) ≤
      CK ^ T_ℓ.card * Real.exp (a * ∑ ℓ ∈ T_ℓ, e ℓ) *
        ∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := hprodT.trans_eq hprod_eq
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ, P₁ =
      ∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₁ ℓ (V ℓ) := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : ℝ, P₂ =
      ∏ ℓ ∈ T_ℓ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q =
      ∏ ℓ ∈ T_ℓᶜ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (V ℓ) := ⟨_, rfl⟩
  obtain ⟨Ew, hEw⟩ : ∃ Ew : ℝ, Ew =
      Real.exp (β * ∑ p ∈ T_p, (((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₂ p)) -
        ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U₁ p)))) := ⟨_, rfl⟩
  obtain ⟨W₂, hW₂⟩ : ∃ W₂ : ℝ, W₂ = wilsonBoltzmann4D (charPlaq G R) β U₂ := ⟨_, rfl⟩
  rw [← hP₁, ← hP₂] at hstep
  rw [← hQ] at hcompl0
  rw [← hW₂] at hW2pos
  rw [← hP₁, ← hP₂, ← hQ, ← hEw, ← hW₂]
  have hEw0 : 0 ≤ Ew := by rw [hEw]; exact (Real.exp_pos _).le
  calc P₁ * Q * (Ew * W₂) = P₁ * (Q * (Ew * W₂)) := by ring
    _ ≤ (CK ^ T_ℓ.card * Real.exp (a * ∑ ℓ ∈ T_ℓ, e ℓ) * P₂) * (Q * (Ew * W₂)) :=
        mul_le_mul_of_nonneg_right hstep
          (mul_nonneg hcompl0 (mul_nonneg hEw0 hW2pos.le))
    _ = CK ^ T_ℓ.card * (Real.exp (a * ∑ ℓ ∈ T_ℓ, e ℓ) * Ew) * (P₂ * Q * W₂) := by ring

/-! ## Section 2 (`DRW2`). A conditional weight from a density ratio -/

/-- **`DRW2` (`stepSetIntegral_indicator_mul_measure_le`).** If the density at every patch in
    `A` is at most `θ` times the density at every patch in `N`, then the one-rung integral of
    the indicator of `A` times the Haar mass of the patches in `N` is at most `θ` times the
    partition integral. -/
theorem stepSetIntegral_indicator_mul_measure_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {A N : Set (Link4D Nf → G)} (hA : MeasurableSet A) (hN : MeasurableSet N)
    {θ : ℝ} (hθ : 0 ≤ θ) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hcomp : ∀ u u' : Subtype S → G, patchLinks S u U ∈ A → patchLinks S u' U ∈ N →
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
          wilsonBoltzmann4D s β (patchLinks S u U) ≤
        θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' U) Vc *
          wilsonBoltzmann4D s β (patchLinks S u' U))) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (A.indicator fun _ ↦ (1 : ℝ)) Vc U *
        ((Measure.pi fun _ : Subtype S ↦ probHaar G)
          {u' : Subtype S → G | patchLinks S u' U ∈ N}).toReal ≤
      θ * stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U := by
  have hpatch_c : Continuous (fun u : Subtype S → G ↦ patchLinks S u U) :=
    (continuous_patchLinks_pair G S).comp ((continuous_const (y := U)).prodMk continuous_id)
  have hindA_m : Measurable (A.indicator fun _ : Link4D Nf → G ↦ (1 : ℝ)) :=
    measurable_const.indicator hA
  have hindN_m : Measurable (N.indicator fun _ : Link4D Nf → G ↦ (1 : ℝ)) :=
    measurable_const.indicator hN
  have hind_b : ∀ (B : Set (Link4D Nf → G)) (U' : Link4D Nf → G),
      |B.indicator (fun _ ↦ (1 : ℝ)) U'| ≤ 1 := fun B U' ↦ by
    by_cases h : U' ∈ B
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact zero_le_one
  have hintA := integrable_stepSet_of_measurable G hs a β S hindA_m (hind_b A) Vc U
  have hintN := integrable_stepSet_of_measurable G hs a β S hindN_m (hind_b N) Vc U
  have hwpos : ∀ u : Subtype S → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U) := fun u ↦
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  obtain ⟨I_A, hI_A⟩ : ∃ I_A : ℝ, I_A =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (A.indicator fun _ ↦ (1 : ℝ)) Vc U :=
    ⟨_, rfl⟩
  -- the integral over `A` is below `θ` times the density at any patch in `N`
  have hstepa : ∀ u' : Subtype S → G, patchLinks S u' U ∈ N →
      I_A ≤ θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u' U)) := fun u' hu' ↦ by
    rw [hI_A]
    unfold stepSetIntegral
    calc ∫ u : Subtype S → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
            wilsonBoltzmann4D s β (patchLinks S u U) *
            A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U)
          ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)
        ≤ ∫ _u : Subtype S → G,
            θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' U) Vc *
              wilsonBoltzmann4D s β (patchLinks S u' U))
            ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) :=
          integral_mono hintA (integrable_const _) fun u ↦ by
            by_cases hu : patchLinks S u U ∈ A
            · change _ * _ * A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U) ≤ _
              rw [Set.indicator_of_mem hu, mul_one]
              exact hcomp u u' hu hu'
            · change _ * _ * A.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u U) ≤ _
              rw [Set.indicator_of_notMem hu, mul_zero]
              exact mul_nonneg hθ (hwpos u').le
      _ = θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' U) Vc *
            wilsonBoltzmann4D s β (patchLinks S u' U)) := by simp
  -- the patches in `N`
  have hNu_m : MeasurableSet {u' : Subtype S → G | patchLinks S u' U ∈ N} :=
    hpatch_c.measurable hN
  have hLHS : ∫ u' : Subtype S → G,
      ({u' : Subtype S → G | patchLinks S u' U ∈ N}).indicator (fun _ ↦ I_A) u'
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) =
      I_A * ((Measure.pi fun _ : Subtype S ↦ probHaar G)
        {u' : Subtype S → G | patchLinks S u' U ∈ N}).toReal :=
    (integral_indicator_const I_A hNu_m).trans ((smul_eq_mul _ _).trans (mul_comm _ _))
  have hmid : ∫ u' : Subtype S → G,
      ({u' : Subtype S → G | patchLinks S u' U ∈ N}).indicator (fun _ ↦ I_A) u'
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) ≤
      ∫ u' : Subtype S → G,
        θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' U) Vc *
          wilsonBoltzmann4D s β (patchLinks S u' U) *
          N.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u' U))
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) :=
    integral_mono ((integrable_const I_A).indicator hNu_m) (hintN.const_mul θ) fun u' ↦ by
      by_cases hu' : patchLinks S u' U ∈ N
      · have hmem : u' ∈ {u' : Subtype S → G | patchLinks S u' U ∈ N} := hu'
        change ({u' : Subtype S → G | patchLinks S u' U ∈ N}).indicator (fun _ ↦ I_A) u' ≤
          θ * (_ * _ * N.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u' U))
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu', mul_one]
        exact hstepa u' hu'
      · have hnmem : u' ∉ {u' : Subtype S → G | patchLinks S u' U ∈ N} := hu'
        change ({u' : Subtype S → G | patchLinks S u' U ∈ N}).indicator (fun _ ↦ I_A) u' ≤
          θ * (_ * _ * N.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u' U))
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hu', mul_zero, mul_zero]
  have hRHS : ∫ u' : Subtype S → G,
        θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' U) Vc *
          wilsonBoltzmann4D s β (patchLinks S u' U) *
          N.indicator (fun _ ↦ (1 : ℝ)) (patchLinks S u' U))
        ∂(Measure.pi fun _ : Subtype S ↦ probHaar G) =
      θ * stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (N.indicator fun _ ↦ (1 : ℝ))
        Vc U := by
    unfold stepSetIntegral
    exact integral_const_mul θ _
  have hNle : stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (N.indicator fun _ ↦ (1 : ℝ))
      Vc U ≤ stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U := by
    rw [stepSetPartition_eq_stepSetIntegral]
    refine stepSetIntegral_mono G hs a β S hindN_m measurable_const (hind_b N)
      (B₂ := 1) (fun _ ↦ le_of_eq abs_one) (fun U' ↦ ?_) Vc U
    by_cases h : U' ∈ N
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le_one
  rw [← hI_A, ← hLHS]
  exact hmid.trans (hRHS.le.trans (mul_le_mul_of_nonneg_left hNle hθ))

/-- **`DRW2` (`stepSetCondExpect_indicator_mul_measure_le`).** A CONDITIONAL WEIGHT FROM A
    DENSITY RATIO: the one-rung conditional weight of `A` times the Haar mass of the patches in
    `N` is at most `θ`. -/
theorem stepSetCondExpect_indicator_mul_measure_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {A N : Set (Link4D Nf → G)} (hA : MeasurableSet A) (hN : MeasurableSet N)
    {θ : ℝ} (hθ : 0 ≤ θ) (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hcomp : ∀ u u' : Subtype S → G, patchLinks S u U ∈ A → patchLinks S u' U ∈ N →
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
          wilsonBoltzmann4D s β (patchLinks S u U) ≤
        θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u' U) Vc *
          wilsonBoltzmann4D s β (patchLinks S u' U))) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (A.indicator fun _ ↦ (1 : ℝ)) Vc U *
        ((Measure.pi fun _ : Subtype S ↦ probHaar G)
          {u' : Subtype S → G | patchLinks S u' U ∈ N}).toReal ≤ θ := by
  have hP := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) hs a β S Vc U
  have h := stepSetIntegral_indicator_mul_measure_le G hs a β S hA hN hθ Vc U hcomp
  rw [stepSetCondExpect_eq_div, div_mul_eq_mul_div, div_le_iff₀ hP]
  exact h

/-! ## Section 3 (`DRW3`). The mass of a product of small balls -/

/-- **`DRW3` (`pi_ball_mass_ge`).** THE MASS OF A PRODUCT OF SMALL BALLS OF THE CARRIER. -/
theorem pi_ball_mass_ge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {ι : Type*} [Fintype ι] (c : ι → G) :
    (((M : ℝ) ^ (d * (d * 2)))⁻¹) ^ Fintype.card ι ≤
      ((Measure.pi fun _ : ι ↦ probHaar G)
        {u : ι → G | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * u i) < ε}).toReal := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hB_meas : MeasurableSet {w : G | (d : ℝ) - charPlaq G R w < ε} :=
    measurableSet_lt (measurable_const.sub hs.measurable) measurable_const
  have hball := carrier_ball_mass_ge R hM hMε
  -- each factor has the mass of the ball at the identity
  have hfac : ∀ i : ι, (probHaar G) {w : G | (d : ℝ) - charPlaq G R ((c i)⁻¹ * w) < ε} =
      (probHaar G) {w : G | (d : ℝ) - charPlaq G R w < ε} := fun i ↦ by
    have hmp := measurePreserving_bilateral_mul G (c i)⁻¹ 1
    have hpre : {w : G | (d : ℝ) - charPlaq G R ((c i)⁻¹ * w) < ε} =
        (fun w : G ↦ (c i)⁻¹ * w * 1) ⁻¹' {w : G | (d : ℝ) - charPlaq G R w < ε} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, mul_one]
    rw [hpre]
    exact hmp.measure_preimage hB_meas.nullMeasurableSet
  have hset : {u : ι → G | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * u i) < ε} =
      Set.pi Set.univ fun i ↦ {w : G | (d : ℝ) - charPlaq G R ((c i)⁻¹ * w) < ε} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  rw [hset, Measure.pi_pi]
  simp only [hfac, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg M) _)) hball _

/-! ## Section 4 (`DRW4`). The conditional weight of an event against a product of balls -/

/-- **`DRW4` (`stepSetCondExpect_indicator_le_of_ball`).** THE CONDITIONAL WEIGHT OF AN EVENT
    AGAINST A PRODUCT OF SMALL BALLS: a density ratio `θ` against every patch within the
    deficit `ε` of the centres `c` gives the one-rung conditional weight at most
    `θ (M ^ (2 d²)) ^ |S|`. -/
theorem stepSetCondExpect_indicator_le_of_ball (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A) {θ : ℝ} (hθ : 0 ≤ θ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) (c : Subtype S → G)
    (hcomp : ∀ u u' : Subtype S → G, patchLinks S u U ∈ A →
      (∀ i : Subtype S, (d : ℝ) - charPlaq G R ((c i)⁻¹ * u' i) < ε) →
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) ≤
        θ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u' U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u' U))) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      θ * ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  -- the event of the fine fields within `ε` of the centres on `S`
  obtain ⟨N, hNdef⟩ : ∃ N : Set (Link4D Nf → G), N =
      {U' : Link4D Nf → G | ∀ i : Subtype S,
        (d : ℝ) - charPlaq G R ((c i)⁻¹ * U' i.1) < ε} := ⟨_, rfl⟩
  have hN_m : MeasurableSet N := by
    have hiInter : N = ⋂ i : Subtype S,
        {U' : Link4D Nf → G | (d : ℝ) - charPlaq G R ((c i)⁻¹ * U' i.1) < ε} := by
      rw [hNdef]
      ext U'
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hiInter]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_const.sub
        (hs.comp (continuous_const.mul (continuous_apply i.1))).measurable) measurable_const
  have hmemN : ∀ u' : Subtype S → G, patchLinks S u' U ∈ N ↔
      ∀ i : Subtype S, (d : ℝ) - charPlaq G R ((c i)⁻¹ * u' i) < ε := fun u' ↦ by
    simp only [hNdef, Set.mem_ofPred_eq]
    constructor
    · intro h i
      have hi := h i
      rwa [patchLinks_of_pos S u' U i.2] at hi
    · intro h i
      rw [patchLinks_of_pos S u' U i.2]
      exact h i
  have hNu : {u' : Subtype S → G | patchLinks S u' U ∈ N} =
      {u' : Subtype S → G | ∀ i : Subtype S,
        (d : ℝ) - charPlaq G R ((c i)⁻¹ * u' i) < ε} := by
    ext u'
    simp only [Set.mem_ofPred_eq]
    exact hmemN u'
  have hmain := stepSetCondExpect_indicator_mul_measure_le G hs a β S hA hN_m hθ Vc U
    (fun u u' hu hu' ↦ hcomp u u' hu ((hmemN u').mp hu'))
  rw [hNu] at hmain
  have hmass := pi_ball_mass_ge G R hM hMε c
  -- the conditional weight is nonnegative
  have hindA_m : Measurable (A.indicator fun _ : Link4D Nf → G ↦ (1 : ℝ)) :=
    measurable_const.indicator hA
  have hindA_b : ∀ U' : Link4D Nf → G, |A.indicator (fun _ ↦ (1 : ℝ)) U'| ≤ 1 := fun U' ↦ by
    by_cases h : U' ∈ A
    · rw [Set.indicator_of_mem h, abs_one]
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact zero_le_one
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
      (A.indicator fun _ ↦ (1 : ℝ)) Vc U := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    have h := stepSetCondExpect_mono G hs a β S (h₁ := fun _ ↦ (0 : ℝ))
      (h₂ := A.indicator fun _ ↦ (1 : ℝ)) measurable_const hindA_m
      (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hindA_b
      (fun U' ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U') Vc U
    rw [stepSetCondExpect_const G hs a β S 0 Vc U] at h
    rw [hE]
    exact h
  have hMD_pos : (0 : ℝ) < (M : ℝ) ^ (d * (d * 2)) := pow_pos (Nat.cast_pos.mpr hM) _
  rw [← hE] at hmain ⊢
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((Measure.pi fun _ : Subtype S ↦ probHaar G)
      {u' : Subtype S → G | ∀ i : Subtype S,
        (d : ℝ) - charPlaq G R ((c i)⁻¹ * u' i) < ε}).toReal := ⟨_, rfl⟩
  rw [← hm] at hmain hmass
  calc E = E * ((((M : ℝ) ^ (d * (d * 2)))⁻¹) ^ Fintype.card (Subtype S) *
          ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S)) := by
        rw [← mul_pow, inv_mul_cancel₀ hMD_pos.ne', one_pow, mul_one]
    _ = E * (((M : ℝ) ^ (d * (d * 2)))⁻¹) ^ Fintype.card (Subtype S) *
          ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S) := by ring
    _ ≤ E * m * ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hE0)
          (pow_nonneg hMD_pos.le _)
    _ ≤ θ * ((M : ℝ) ^ (d * (d * 2))) ^ Fintype.card (Subtype S) :=
        mul_le_mul_of_nonneg_right hmain (pow_nonneg hMD_pos.le _)

end

end Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
