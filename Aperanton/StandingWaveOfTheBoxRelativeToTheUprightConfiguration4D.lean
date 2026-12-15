/-
  Aperanton.StandingWaveOfTheBoxRelativeToTheUprightConfiguration4D
  The standing wave of a box divided by its value at the configuration with every ball upright
  is the exponential of minus the coupling times the sum of the deficits of the squares; for
  Wilson's plaquette function the deficit of a square is half the squared distance of its
  holonomy from the identity; and no reading of the box depends on the constant by which the
  plaquette function is normalised.
-/
import Aperanton.WilsonSeamAndBulkInvariance4D
import Aperanton.CarrierSmallBallRate4D

set_option linter.style.header false

/-!
# The standing wave relative to the upright configuration

## What it binds

`plaquetteHolonomy4D`, `wilsonAction4D`, `wilsonBoltzmann4D`, `wilsonPartition4D`, `ymExpect4D`
and `charPlaq` (`LatticeGaugeModel4D`); the shift of the plaquette function by a constant,
`wilsonAction4D_add_const_eq` and `wilsonPartition4D_add_const_eq`
(`WilsonSeamAndBulkInvariance4D`); the deficit as half a squared distance, `two_deficit_eq`, and
the value of the character at the identity, `charPlaq_one_dim` (`CarrierSmallBallRate4D`).

## What the module proves

* `SWU1` (`plaquetteHolonomy4D_upright`). In the configuration whose every coupler is the
  identity, the holonomy of every square is the identity.
* `SWU2` (`wilsonBoltzmann4D_upright`). The weight of that configuration is
  `exp (β * s 1 * (number of squares))`.
* `SWU3` (`wilsonBoltzmann4D_div_upright`). THE WAVE RELATIVE TO THE UPRIGHT CONFIGURATION. For
  every plaquette function `s`, every coupling `β` and every configuration `U`:
  `wilsonBoltzmann4D s β U / wilsonBoltzmann4D s β 1 = exp (-(β * ∑ p, (s 1 - s (U_p))))`.
* `SWU4` (`deficit_eq_half_sum_normSq`). For a unitary representation `R` of dimension `d` and
  every `u`: `d - charPlaq G R u = (1/2) ∑ i, ∑ j, ‖R.ρ u i j - 1 i j‖²`.
* `SWU5` (`deficit_nonneg_and_le`). `0 ≤ d - charPlaq G R u ≤ 2 d`.
* `SWU6` (`charBoltzmann_div_upright_eq`). For Wilson's plaquette function the wave relative to
  the upright configuration is
  `exp (-(β / 2 * ∑ p, ∑ i, ∑ j, ‖R.ρ (U_p) i j - 1 i j‖²))`.
* `SWU7` (`ymExpect4D_add_const_eq`). NO READING DEPENDS ON THE NORMALISATION. For every plaquette
  function `s`, every constant `c₀`, every coupling, every box and every observable `F`:
  `ymExpect4D G (fun g ↦ s g + c₀) β N F = ymExpect4D G s β N F`.

## How it reads on the box of the four knobs

The arrangement in which every 4-click square returns the ball upright carries the full wave
intensity, and an arrangement with mismatched squares carries the fraction `SWU3` of it: each
square damps the arrangement by the exponential of minus the notch of the Damping Dial times its
deficit. For Full 3D Turns read through a carrier the deficit of a square is half the squared
distance of the returned ball from upright (`SWU4`), so that half the tilt gives a quarter of the
resistance; it is never negative and never more than twice the dimension of the carrier (`SWU5`).
A pickup reads the quotient of two totals of the wave, and the factor by which the wave is
normalised stands in both: the pickup's reading is the same whether the upright arrangement is
counted as `1` or as `exp (β * d * (number of squares))` (`SWU7`).

## From which hypotheses

No statement of this module takes a hypothesis on the weight: each is an identity of the
definitions, for every group, every plaquette function named in it, every real coupling and
every box.
-/

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonSeamAndBulkInvariance4D Aperanton.CarrierSmallBallRate4D

namespace Aperanton.StandingWaveUpright

noncomputable section

/-! ### The upright configuration -/

/-- `SWU1` (`plaquetteHolonomy4D_upright`). In the configuration whose every coupler is the
identity, the holonomy of every square is the identity. -/
theorem plaquetteHolonomy4D_upright {N : Fin 4 → ℕ} {G : Type*} [Group G] (p : Plaquette4D N) :
    plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
  simp [plaquetteHolonomy4D]

/-- `SWU2` (`wilsonBoltzmann4D_upright`). The weight of the upright configuration. -/
theorem wilsonBoltzmann4D_upright {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) :
    wilsonBoltzmann4D s β (fun _ : Link4D N ↦ (1 : G)) =
      Real.exp (β * s 1 * (Fintype.card (Plaquette4D N) : ℝ)) := by
  unfold wilsonBoltzmann4D wilsonAction4D
  simp only [plaquetteHolonomy4D_upright, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring

/-- `SWU3` (`wilsonBoltzmann4D_div_upright`). THE WAVE RELATIVE TO THE UPRIGHT CONFIGURATION:
the weight of a configuration divided by the weight of the upright configuration is the
exponential of minus the coupling times the sum over the squares of `s 1 - s (U_p)`. -/
theorem wilsonBoltzmann4D_div_upright {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β U / wilsonBoltzmann4D s β (fun _ : Link4D N ↦ (1 : G)) =
      Real.exp (-(β * ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p)))) := by
  rw [wilsonBoltzmann4D_upright]
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_sub]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### The deficit of Wilson's plaquette function -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- `SWU4` (`deficit_eq_half_sum_normSq`). The deficit of the character at `u` is half the sum
of the squared moduli of the entries of `R.ρ u - 1`. -/
theorem deficit_eq_half_sum_normSq (R : ContUnitaryRep G d) (u : G) :
    (d : ℝ) - charPlaq G R u =
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq (R.ρ u i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j) := by
  have h := two_deficit_eq R 1 u
  rw [inv_one, one_mul, R.ρ_one] at h
  linarith

/-- `SWU5` (`deficit_nonneg_and_le`). The deficit of the character lies between `0` and twice
the dimension. -/
theorem deficit_nonneg_and_le (R : ContUnitaryRep G d) (u : G) :
    0 ≤ (d : ℝ) - charPlaq G R u ∧ (d : ℝ) - charPlaq G R u ≤ 2 * (d : ℝ) := by
  have h := abs_le.mp (abs_charPlaq_le_dim G R u)
  constructor <;> linarith [h.1, h.2]

/-- `SWU6` (`charBoltzmann_div_upright_eq`). For Wilson's plaquette function the weight of a
configuration divided by the weight of the upright configuration is the exponential of minus
half the coupling times the sum over the squares of the squared distance of the holonomy from
the identity. -/
theorem charBoltzmann_div_upright_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (R : ContUnitaryRep G d) (β : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D (charPlaq G R) β U /
        wilsonBoltzmann4D (charPlaq G R) β (fun _ : Link4D N ↦ (1 : G)) =
      Real.exp (-(β / 2 * ∑ p : Plaquette4D N, ∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq
          (R.ρ (plaquetteHolonomy4D U p) i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j))) := by
  rw [wilsonBoltzmann4D_div_upright]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [charPlaq_one_dim, deficit_eq_half_sum_normSq R (plaquetteHolonomy4D U p)]
  ring

end Carrier

/-! ### No reading depends on the normalisation -/

/-- `SWU7` (`ymExpect4D_add_const_eq`). NO READING DEPENDS ON THE NORMALISATION: adding a
constant to the plaquette function changes the expectation of no observable. -/
theorem ymExpect4D_add_const_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (c₀ β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G (fun g ↦ s g + c₀) β N F = ymExpect4D G s β N F := by
  unfold ymExpect4D
  rw [wilsonPartition4D_add_const_eq G s c₀ β N]
  have h1 : ∀ U : Link4D N → G, wilsonBoltzmann4D (fun g ↦ s g + c₀) β U * F U =
      Real.exp (β * c₀ * (Fintype.card (Plaquette4D N) : ℝ)) *
        (wilsonBoltzmann4D s β U * F U) := by
    intro U
    simp only [wilsonBoltzmann4D]
    rw [wilsonAction4D_add_const_eq, Real.exp_add]
    ring
  have hnum : (∫ U : Link4D N → G,
        wilsonBoltzmann4D (fun g ↦ s g + c₀) β U * F U ∂(linkHaar4D G N)) =
      Real.exp (β * c₀ * (Fintype.card (Plaquette4D N) : ℝ)) *
        ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N) := by
    simp only [h1]
    exact MeasureTheory.integral_const_mul _ _
  rw [hnum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end

end Aperanton.StandingWaveUpright
