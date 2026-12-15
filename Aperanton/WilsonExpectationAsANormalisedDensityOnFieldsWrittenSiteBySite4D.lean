/-
  Aperanton.WilsonExpectationAsANormalisedDensityOnFieldsWrittenSiteBySite4D
  Wilson's expectation at the coupling β b is the integral against the normalised density
  exp (−β Σ_p (a − b s(U_p))) on the fields written site by site, with the product over the
  sites of the product over the four directions of the Haar probability.
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# Wilson's expectation as a normalised density on fields written site by site

## What it binds
The library's link configurations `Link4D N → G`, its product Haar measure `linkHaar4D`, its
Boltzmann weight `wilsonBoltzmann4D`, its partition function and its expectation `ymExpect4D`;
the fields written site by site `Site4D N → Fin 4 → G` with the measure
`Measure.pi fun _ ↦ Measure.pi fun _ ↦ probHaar G`.

## What it proves
* `WSD1` (`siteHaar4D_eq_map`): the measure on the fields written site by site is the image of
  `linkHaar4D` under currying.
* `WSD2` (`affineWeight_eq`): `exp (−β Σ_p (a − b s(U_p)))` is a positive constant times
  `wilsonBoltzmann4D s (β b)`.
* `WSD3` (`integral_withDensity_affineWeight_eq_ymExpect4D`): for EVERY function `F` of the
  field, the integral of `F` against the normalised density of that weight is
  `ymExpect4D G s (β b) N` of `F` read on the curried configuration. No integrability is asked.
  With `a = 1` and `b = 1/2` the weight is `exp (−β Σ_p (1 − s(U_p)/2))`: the expectation in
  the convention of the normalised trace is the library's at half the coupling.

## From which hypotheses
The continuity of the plaquette function. No hypothesis on the coupling, the box or `F`.

## The domain
Every compact second countable Hausdorff group, every box whose sides are not zero.
-/

namespace Aperanton.WilsonSiteDensity4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A field written site by site, read as a link configuration. -/
def uncurryField {N : Fin 4 → ℕ} (U : Site4D N → Fin 4 → G) : Link4D N → G :=
  fun e ↦ U e.1 e.2

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_uncurryField {N : Fin 4 → ℕ} :
    Continuous (uncurryField G : (Site4D N → Fin 4 → G) → (Link4D N → G)) :=
  continuous_pi fun e ↦ (continuous_apply e.2).comp (continuous_apply e.1)

/-- The product over the sites of the product over the four directions of the Haar
probability. -/
noncomputable def siteHaar4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Measure (Site4D N → Fin 4 → G) :=
  Measure.pi fun _ : Site4D N ↦ Measure.pi fun _ : Fin 4 ↦ probHaar G

omit [T2Space G] [SecondCountableTopology G] in
/-- **`WSD1`.** The measure on the fields written site by site is the image of the library's
product Haar measure under currying. -/
theorem siteHaar4D_eq_map (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    siteHaar4D G N =
      (linkHaar4D G N).map (MeasurableEquiv.curry (Site4D N) (Fin 4) G) := by
  have h := Measure.infinitePi_map_curry (fun (_ : Site4D N) (_ : Fin 4) ↦ probHaar G)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h.symm

/-- The weight `exp (−β Σ_p (a − b s(U_p)))` on a field written site by site. -/
noncomputable def affineWeight (s : G → ℝ) (a b β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Site4D N → Fin 4 → G) : ℝ :=
  Real.exp (-β * ∑ p : Plaquette4D N, (a - b * s (plaquetteHolonomy4D (uncurryField G U) p)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`WSD2`.** The weight is a positive constant times the library's Boltzmann weight at the
coupling `β b`. -/
theorem affineWeight_eq (s : G → ℝ) (a b β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Site4D N → Fin 4 → G) :
    affineWeight G s a b β U =
      Real.exp (-β * (a * (Fintype.card (Plaquette4D N) : ℝ))) *
        wilsonBoltzmann4D s (β * b) (uncurryField G U) := by
  unfold affineWeight wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **`WSD3`.** WILSON'S EXPECTATION AS A NORMALISED DENSITY ON THE FIELDS WRITTEN SITE BY
SITE: for every function `F`, with no integrability asked. -/
theorem integral_withDensity_affineWeight_eq_ymExpect4D {s : G → ℝ} (hs : Continuous s)
    (a b β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : (Site4D N → Fin 4 → G) → ℝ) :
    ∫ U, F U ∂((siteHaar4D G N).withDensity (fun U ↦ ENNReal.ofReal
        (affineWeight G s a b β U / ∫ V, affineWeight G s a b β V ∂(siteHaar4D G N)))) =
      ymExpect4D G s (β * b) N (fun W ↦ F (fun x μ ↦ W (x, μ))) := by
  set c : ℝ := Real.exp (-β * (a * (Fintype.card (Plaquette4D N) : ℝ))) with hc
  have hcpos : 0 < c := Real.exp_pos _
  have hw : ∀ W : Link4D N → G,
      affineWeight G s a b β (MeasurableEquiv.curry (Site4D N) (Fin 4) G W) =
        c * wilsonBoltzmann4D s (β * b) W := by
    intro W
    rw [affineWeight_eq]
    rfl
  have hZpos : 0 < wilsonPartition4D G s (β * b) N := wilsonPartition4D_pos G hs (β * b) N
  have hZ : ∫ V, affineWeight G s a b β V ∂(siteHaar4D G N) =
      c * wilsonPartition4D G s (β * b) N := by
    rw [siteHaar4D_eq_map, integral_map_equiv]
    simp only [hw]
    rw [integral_const_mul]
    rfl
  have hcont : Continuous (fun U : Site4D N → Fin 4 → G ↦ affineWeight G s a b β U) := by
    have h1 : (fun U : Site4D N → Fin 4 → G ↦ affineWeight G s a b β U) =
        fun U ↦ c * wilsonBoltzmann4D s (β * b) (uncurryField G U) := by
      funext U
      exact affineWeight_eq G s a b β U
    rw [h1]
    exact continuous_const.mul
      ((continuous_wilsonBoltzmann4D G hs (β * b)).comp (continuous_uncurryField G))
  rw [hZ]
  have hmeas : Measurable (fun U : Site4D N → Fin 4 → G ↦ ENNReal.ofReal
      (affineWeight G s a b β U / (c * wilsonPartition4D G s (β * b) N))) :=
    ENNReal.measurable_ofReal.comp (hcont.measurable.div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [siteHaar4D_eq_map, integral_map_equiv]
  have hpt : ∀ W : Link4D N → G,
      (ENNReal.ofReal (affineWeight G s a b β (MeasurableEquiv.curry (Site4D N) (Fin 4) G W) /
          (c * wilsonPartition4D G s (β * b) N))).toReal •
        F (MeasurableEquiv.curry (Site4D N) (Fin 4) G W) =
      (wilsonBoltzmann4D s (β * b) W * F (fun x μ ↦ W (x, μ))) *
        (wilsonPartition4D G s (β * b) N)⁻¹ := by
    intro W
    have hnn : 0 ≤ c * wilsonBoltzmann4D s (β * b) W / (c * wilsonPartition4D G s (β * b) N) :=
      div_nonneg (mul_nonneg hcpos.le (wilsonBoltzmann4D_pos s (β * b) W).le)
        (mul_pos hcpos hZpos).le
    rw [hw, ENNReal.toReal_ofReal hnn, smul_eq_mul]
    have hF : F (MeasurableEquiv.curry (Site4D N) (Fin 4) G W) = F (fun x μ ↦ W (x, μ)) := rfl
    rw [hF]
    field_simp
  simp only [hpt]
  rw [integral_mul_const]
  unfold ymExpect4D
  rw [div_eq_mul_inv]

end Aperanton.WilsonSiteDensity4D

