/-
  Aperanton.WilsonMeasureOfAProductOfTwoGaugeGroupsFactorises4D
  The Wilson lattice measure of a product `G × H` of two compact gauge groups, with the action
  `s₁ ⊕ s₂`, is the product of the two Wilson measures: the partition sum is the product of the
  two partition sums, the expectation of a product of one observable of each kind is the product
  of the two expectations, an observable of one kind is read as in its own box, and the swap
  defect is the sum of the two swap defects. The same for three groups, and for the circle,
  `SU(2)` and `SU(3)` together. The link measure of a box is the only probability measure on its
  configurations that no left turn of the couplers changes.
-/
import Aperanton.QuotientCoverAndUVEquiv4D

set_option linter.style.header false

/-!
# The Wilson measure of a product of two gauge groups is the product of the two Wilson measures

## What it binds

`probHaar` (`CompactHaarPeterWeyl`); `linkHaar4D`, `wilsonAction4D`, `wilsonBoltzmann4D`,
`wilsonPartition4D`, `ymExpect4D` and `swapDefect4D` (`LatticeGaugeModel4D`), on the product
`G × H` of two compact groups with the single-plaquette action
`sumAction s₁ s₂ (g, h) = s₁ g + s₂ h`; the holonomy of a configuration pushed along a
homomorphism, `plaquetteHolonomy4D_map_hom` (`QuotientCoverAndUVEquiv4D`).

## What the module proves

* `PG1` (`probHaar_prod`). THE HAAR MEASURE OF A PRODUCT IS THE PRODUCT OF THE HAAR MEASURES:
  `probHaar (G × H) = (probHaar G).prod (probHaar H)`. The product measure is a left-invariant
  probability measure on `G × H`, and a compact group carries only one
  (`eq_probHaar_of_isMulLeftInvariant_prob`).
* `PG2` (`plaquetteHolonomy4D_fstConf`, `plaquetteHolonomy4D_sndConf`, `wilsonAction4D_sumAction`,
  `wilsonBoltzmann4D_sumAction`). The holonomy of a configuration of pairs is the pair of the two
  holonomies; its action is the sum of the two actions; its weight is the product of the two
  weights.
* `PG3` (`measurePreserving_unpairConf`, `integral_linkHaar4D_prod_mul`). The split of a
  configuration of pairs into its two configurations carries `linkHaar4D (G × H) N` to the product
  of `linkHaar4D G N` and `linkHaar4D H N`, and the integral of a product of a function of each
  configuration is the product of the two integrals.
* `PG4` (`wilsonPartition4D_prod`). THE PARTITION SUM OF THE PAIR IS THE PRODUCT OF THE TWO
  PARTITION SUMS, at every coupling, on every box, for every pair of actions.
* `PG5` (`ymExpect4D_prod`, `ymExpect4D_prod_fst`, `ymExpect4D_prod_snd`,
  `ymExpect4D_prod_connected_eq_zero`). THE EXPECTATION OF A PRODUCT OF ONE OBSERVABLE OF EACH
  KIND IS THE PRODUCT OF THE TWO EXPECTATIONS; an observable of the first couplers alone has the
  expectation it has in the box of the first group, whatever the second action is; and the
  connected expectation of an observable of one kind with an observable of the other is zero.
* `PG6` (`log_wilsonPartition4D_prod`, `swapDefect4D_prod`). THE SWAP DEFECT OF THE PAIR IS THE SUM
  OF THE TWO SWAP DEFECTS.
* `PG7` (`wilsonPartition4D_prod₃`, `ymExpect4D_prod₃`, `circle_su2_su3_partition`,
  `circle_su2_su3_expect`). The same for three groups, and for `Circle × SU2Group × SU3Group`.
* `PG8` (`wilsonAction4D_diagConf`, `wilsonBoltzmann4D_diagConf_two_dials`). THE DIAGONAL COUPLER.
  A configuration of a third group `K`, drawn into `G × H` through two homomorphisms, has the
  action of the two pulled-back actions added; when both pull back to multiples `c₁`, `c₂` of one
  action of `K`, the weight of the pair at the couplings `a`, `b` is the weight of `K` at the
  coupling `a c₁ + b c₂`.
* `PG9` (`linkHaar4D_eq_probHaar`, `eq_linkHaar4D_of_isMulLeftInvariant_prob`). THE LINK MEASURE
  IS THE ONLY INVARIANT ONE. The link measure of a box is the normalised Haar measure of the
  compact group of its configurations, and a probability measure on the configurations that no
  left turn of the couplers changes is the link measure: the turns of the couplers act on the
  configurations with exactly one invariant probability measure (the action is uniquely ergodic).

## How it reads on the box of the four knobs

A step whose coupler turns two painted balls at once, a ball of one kind of turn and a ball of
another, each with its own Damping Dial: the standing wave of that box is the product of the two
standing waves (`PG2`, `PG3`), the Total Wave-Intensity Meter reads the product of the two meters
(`PG4`), a pickup that reads the first balls alone reads what it reads in the box of the first
balls, and no pickup of one kind carries anything of the other (`PG5`). The proof of `PG1` is the
uniqueness of the wave that no turn of the couplers changes, and `PG9` says the same of the whole
box with its Damping Dial at zero: that wave is the only one.

The gauge group of the electroweak pair and the strong force is the product
`Circle × SU2Group × SU3Group` or its quotient by a subgroup of a central cyclic group of order
six; the known fields do not tell which. `PG7` puts the three factors in one box: the Flat-Pin
Spins, the Full 3D Turns and the turns of `SU(3)` each keep their own law there. With the slope
zero the hierarchical run of a coupling stays above every cold coupling below its start, and with
a positive slope it falls below it (`hierarchical_nonabelian_vs_abelian_crossover`,
`ConstructiveCrossoverAndTreeRG4D`); in the box of the pair each factor is read by its own
pickups as it is alone.

`PG8` is the electromagnetic coupling inside the electroweak pair in this language: the coupler
that turns both balls together feels the two dampings added, `1/e² = 1/g² + 1/g′²` when the two
pulled-back actions agree.

## Its strength

`PG1` to `PG4` and the first statement of `PG5` hold for all actions `s₁`, `s₂` and all
observables, with no hypothesis of measurability or of integrability. A marginal asks the
continuity of the action of the factor that is integrated out, which makes its partition sum
positive (`wilsonPartition4D_pos`); the vanishing connected expectation and `PG6` ask the
continuity of both actions. The module is
about gauge fields alone and about an action that is a sum over the factors: a matter field
charged under both factors joins them, and so does a single-plaquette action that is not a sum
(the trace of a representation in which one factor multiplies another); no statement here covers
either.
-/

set_option autoImplicit false

namespace Aperanton.WilsonMeasureOfAProductOfTwoGaugeGroupsFactorises4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ### Configurations of pairs of couplers -/

section Pairs

variable {G H : Type*} {N : Fin 4 → ℕ}

/-- The first couplers of a configuration of pairs. -/
def fstConf (W : Link4D N → G × H) : Link4D N → G := fun e ↦ (W e).1

/-- The second couplers of a configuration of pairs. -/
def sndConf (W : Link4D N → G × H) : Link4D N → H := fun e ↦ (W e).2

/-- The action of a pair of couplers: the sum of the two actions. -/
def sumAction (s₁ : G → ℝ) (s₂ : H → ℝ) : G × H → ℝ := fun w ↦ s₁ w.1 + s₂ w.2

end Pairs

section PairsOfGroups

variable {G H : Type*} [Group G] [Group H] {N : Fin 4 → ℕ}

/-- `PG2` (`plaquetteHolonomy4D_fstConf`). The holonomy of the first couplers is the first
component of the holonomy of the pairs. -/
theorem plaquetteHolonomy4D_fstConf (W : Link4D N → G × H) (p : Plaquette4D N) :
    plaquetteHolonomy4D (fstConf W) p = (plaquetteHolonomy4D W p).1 :=
  plaquetteHolonomy4D_map_hom (MonoidHom.fst G H) W p

/-- `PG2` (`plaquetteHolonomy4D_sndConf`). The holonomy of the second couplers is the second
component of the holonomy of the pairs. -/
theorem plaquetteHolonomy4D_sndConf (W : Link4D N → G × H) (p : Plaquette4D N) :
    plaquetteHolonomy4D (sndConf W) p = (plaquetteHolonomy4D W p).2 :=
  plaquetteHolonomy4D_map_hom (MonoidHom.snd G H) W p

/-- `PG2` (`wilsonAction4D_sumAction`). The action of a configuration of pairs is the sum of the
actions of its two configurations. -/
theorem wilsonAction4D_sumAction [∀ μ, NeZero (N μ)] (s₁ : G → ℝ) (s₂ : H → ℝ) (β : ℝ)
    (W : Link4D N → G × H) :
    wilsonAction4D (sumAction s₁ s₂) β W
      = wilsonAction4D s₁ β (fstConf W) + wilsonAction4D s₂ β (sndConf W) := by
  unfold wilsonAction4D sumAction
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [plaquetteHolonomy4D_fstConf, plaquetteHolonomy4D_sndConf]

/-- `PG2` (`wilsonBoltzmann4D_sumAction`). The weight of a configuration of pairs is the product
of the weights of its two configurations. -/
theorem wilsonBoltzmann4D_sumAction [∀ μ, NeZero (N μ)] (s₁ : G → ℝ) (s₂ : H → ℝ) (β : ℝ)
    (W : Link4D N → G × H) :
    wilsonBoltzmann4D (sumAction s₁ s₂) β W
      = wilsonBoltzmann4D s₁ β (fstConf W) * wilsonBoltzmann4D s₂ β (sndConf W) := by
  unfold wilsonBoltzmann4D
  rw [wilsonAction4D_sumAction, Real.exp_add]

/-- The configuration of pairs that a configuration of a third group draws through two
homomorphisms. -/
def diagConf {K : Type*} [Group K] (φ₁ : K →* G) (φ₂ : K →* H) (U : Link4D N → K) :
    Link4D N → G × H := fun e ↦ (φ₁ (U e), φ₂ (U e))

/-- `PG8` (`wilsonAction4D_diagConf`). The action of the pair on a configuration drawn through
two homomorphisms is the action of the two pulled-back actions added. -/
theorem wilsonAction4D_diagConf {K : Type*} [Group K] [∀ μ, NeZero (N μ)] (φ₁ : K →* G)
    (φ₂ : K →* H) (s₁ : G → ℝ) (s₂ : H → ℝ) (β : ℝ) (U : Link4D N → K) :
    wilsonAction4D (sumAction s₁ s₂) β (diagConf φ₁ φ₂ U)
      = wilsonAction4D (fun k ↦ s₁ (φ₁ k) + s₂ (φ₂ k)) β U := by
  have h1 : ∀ p : Plaquette4D N,
      plaquetteHolonomy4D (fstConf (diagConf φ₁ φ₂ U)) p = φ₁ (plaquetteHolonomy4D U p) :=
    fun p ↦ plaquetteHolonomy4D_map_hom φ₁ U p
  have h2 : ∀ p : Plaquette4D N,
      plaquetteHolonomy4D (sndConf (diagConf φ₁ φ₂ U)) p = φ₂ (plaquetteHolonomy4D U p) :=
    fun p ↦ plaquetteHolonomy4D_map_hom φ₂ U p
  rw [wilsonAction4D_sumAction]
  unfold wilsonAction4D
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [h1, h2]

/-- `PG8` (`wilsonBoltzmann4D_diagConf_two_dials`). THE DIAL OF THE DIAGONAL COUPLER IS THE SUM OF
THE TWO DIALS: when the two actions pull back to the multiples `c₁`, `c₂` of one action `s₀` of
the third group, the weight of the pair at the couplings `a`, `b` on a drawn configuration is the
weight of `s₀` at the coupling `a c₁ + b c₂`. -/
theorem wilsonBoltzmann4D_diagConf_two_dials {K : Type*} [Group K] [∀ μ, NeZero (N μ)]
    (φ₁ : K →* G) (φ₂ : K →* H) (s₁ : G → ℝ) (s₂ : H → ℝ) (s₀ : K → ℝ) (c₁ c₂ : ℝ)
    (h₁ : ∀ k, s₁ (φ₁ k) = c₁ * s₀ k) (h₂ : ∀ k, s₂ (φ₂ k) = c₂ * s₀ k) (a b : ℝ)
    (U : Link4D N → K) :
    wilsonBoltzmann4D (sumAction (fun g ↦ a * s₁ g) (fun h ↦ b * s₂ h)) 1 (diagConf φ₁ φ₂ U)
      = wilsonBoltzmann4D s₀ (a * c₁ + b * c₂) U := by
  unfold wilsonBoltzmann4D
  rw [wilsonAction4D_diagConf]
  unfold wilsonAction4D
  simp only [h₁, h₂]
  rw [one_mul, Finset.mul_sum]
  refine congrArg Real.exp (Finset.sum_congr rfl fun p _ ↦ ?_)
  ring

end PairsOfGroups

/-! ### The split of a configuration of pairs -/

section Split

variable (G H : Type*) [MeasurableSpace G] [MeasurableSpace H]

/-- The split of a configuration of pairs into its two configurations, as a measurable
equivalence. -/
def unpairConf (N : Fin 4 → ℕ) : (Link4D N → G × H) ≃ᵐ (Link4D N → G) × (Link4D N → H) :=
  MeasurableEquiv.arrowProdEquivProdArrow G H (Link4D N)

theorem unpairConf_apply (N : Fin 4 → ℕ) (W : Link4D N → G × H) :
    unpairConf G H N W = (fstConf W, sndConf W) := rfl

end Split

/-! ### The Haar measure of a product -/

section HaarOfAPair

variable (G H : Type*)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- `PG1` (`probHaar_prod`). THE HAAR MEASURE OF A PRODUCT IS THE PRODUCT OF THE HAAR MEASURES: the
product measure is a left-invariant probability measure, and there is only one. -/
theorem probHaar_prod : probHaar (G × H) = (probHaar G).prod (probHaar H) :=
  (eq_probHaar_of_isMulLeftInvariant_prob (G × H) ((probHaar G).prod (probHaar H))).symm

end HaarOfAPair

/-! ### The box of the pair -/

section Box

variable (G H : Type*)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- `PG3` (`measurePreserving_unpairConf`). The split carries the link measure of the pair to the
product of the two link measures. -/
theorem measurePreserving_unpairConf (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    MeasurePreserving (unpairConf G H N) (linkHaar4D (G × H) N)
      ((linkHaar4D G N).prod (linkHaar4D H N)) := by
  unfold linkHaar4D
  rw [probHaar_prod G H]
  exact measurePreserving_arrowProdEquivProdArrow G H (Link4D N) (fun _ ↦ probHaar G)
    (fun _ ↦ probHaar H)

/-- `PG3` (`integral_linkHaar4D_prod_mul`). The integral over the pairs of a function of the
first couplers times a function of the second is the product of the two integrals. -/
theorem integral_linkHaar4D_prod_mul (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (f : (Link4D N → G) → ℝ) (g : (Link4D N → H) → ℝ) :
    ∫ W : Link4D N → G × H, f (fstConf W) * g (sndConf W) ∂(linkHaar4D (G × H) N)
      = (∫ U : Link4D N → G, f U ∂(linkHaar4D G N))
        * ∫ V : Link4D N → H, g V ∂(linkHaar4D H N) := by
  have h := (measurePreserving_unpairConf G H N).integral_comp'
    (fun z : (Link4D N → G) × (Link4D N → H) ↦ f z.1 * g z.2)
  simp only [unpairConf_apply] at h
  rw [h]
  exact integral_prod_mul f g

/-- `PG4` (`wilsonPartition4D_prod`). THE PARTITION SUM OF THE PAIR IS THE PRODUCT OF THE TWO
PARTITION SUMS. -/
theorem wilsonPartition4D_prod (s₁ : G → ℝ) (s₂ : H → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    wilsonPartition4D (G × H) (sumAction s₁ s₂) β N
      = wilsonPartition4D G s₁ β N * wilsonPartition4D H s₂ β N := by
  unfold wilsonPartition4D
  simp only [wilsonBoltzmann4D_sumAction]
  exact integral_linkHaar4D_prod_mul G H N (fun U ↦ wilsonBoltzmann4D s₁ β U)
    (fun V ↦ wilsonBoltzmann4D s₂ β V)

/-- `PG5` (`ymExpect4D_prod`). THE EXPECTATION OF A PRODUCT OF ONE OBSERVABLE OF EACH KIND IS THE
PRODUCT OF THE TWO EXPECTATIONS. -/
theorem ymExpect4D_prod (s₁ : G → ℝ) (s₂ : H → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F₁ : (Link4D N → G) → ℝ) (F₂ : (Link4D N → H) → ℝ) :
    ymExpect4D (G × H) (sumAction s₁ s₂) β N (fun W ↦ F₁ (fstConf W) * F₂ (sndConf W))
      = ymExpect4D G s₁ β N F₁ * ymExpect4D H s₂ β N F₂ := by
  have hpt : ∀ W : Link4D N → G × H,
      wilsonBoltzmann4D (sumAction s₁ s₂) β W * (F₁ (fstConf W) * F₂ (sndConf W))
        = wilsonBoltzmann4D s₁ β (fstConf W) * F₁ (fstConf W)
          * (wilsonBoltzmann4D s₂ β (sndConf W) * F₂ (sndConf W)) := fun W ↦ by
    rw [wilsonBoltzmann4D_sumAction]
    ring
  have key := integral_linkHaar4D_prod_mul G H N (fun U ↦ wilsonBoltzmann4D s₁ β U * F₁ U)
    (fun V ↦ wilsonBoltzmann4D s₂ β V * F₂ V)
  unfold ymExpect4D
  rw [wilsonPartition4D_prod]
  simp only [hpt]
  rw [key, mul_div_mul_comm]

end Box

/-! ### The marginals and the connected expectation -/

section FirstMarginal

variable (G H : Type*)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- `PG5` (`ymExpect4D_prod_fst`). An observable of the first couplers alone has, in the box of the
pair, the expectation it has in the box of the first group, whatever the second action is. -/
theorem ymExpect4D_prod_fst (s₁ : G → ℝ) {s₂ : H → ℝ} (hs₂ : Continuous s₂) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F₁ : (Link4D N → G) → ℝ) :
    ymExpect4D (G × H) (sumAction s₁ s₂) β N (fun W ↦ F₁ (fstConf W))
      = ymExpect4D G s₁ β N F₁ := by
  have h := ymExpect4D_prod G H s₁ s₂ β N F₁ (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, ymExpect4D_one H hs₂ β N, mul_one]

end FirstMarginal

section SecondMarginal

variable (G H : Type*)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- `PG5` (`ymExpect4D_prod_snd`). An observable of the second couplers alone has, in the box of
the pair, the expectation it has in the box of the second group. -/
theorem ymExpect4D_prod_snd {s₁ : G → ℝ} (hs₁ : Continuous s₁) (s₂ : H → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F₂ : (Link4D N → H) → ℝ) :
    ymExpect4D (G × H) (sumAction s₁ s₂) β N (fun W ↦ F₂ (sndConf W))
      = ymExpect4D H s₂ β N F₂ := by
  have h := ymExpect4D_prod G H s₁ s₂ β N (fun _ ↦ 1) F₂
  simp only [one_mul] at h
  rw [h, ymExpect4D_one G hs₁ β N, one_mul]

end SecondMarginal

section BothContinuous

variable (G H : Type*)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- `PG5` (`ymExpect4D_prod_connected_eq_zero`). NO PICKUP OF ONE KIND CARRIES ANYTHING OF THE
OTHER: the connected expectation of an observable of the first couplers with an observable of the
second is zero. -/
theorem ymExpect4D_prod_connected_eq_zero {s₁ : G → ℝ} (hs₁ : Continuous s₁) {s₂ : H → ℝ}
    (hs₂ : Continuous s₂) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F₁ : (Link4D N → G) → ℝ) (F₂ : (Link4D N → H) → ℝ) :
    ymExpect4D (G × H) (sumAction s₁ s₂) β N (fun W ↦ F₁ (fstConf W) * F₂ (sndConf W))
      - ymExpect4D (G × H) (sumAction s₁ s₂) β N (fun W ↦ F₁ (fstConf W))
        * ymExpect4D (G × H) (sumAction s₁ s₂) β N (fun W ↦ F₂ (sndConf W)) = 0 := by
  rw [ymExpect4D_prod G H s₁ s₂ β N F₁ F₂, ymExpect4D_prod_fst G H s₁ hs₂ β N F₁,
    ymExpect4D_prod_snd G H hs₁ s₂ β N F₂, sub_self]

/-- `PG6` (`log_wilsonPartition4D_prod`). The logarithm of the partition sum of the pair is the sum
of the two logarithms. -/
theorem log_wilsonPartition4D_prod {s₁ : G → ℝ} (hs₁ : Continuous s₁) {s₂ : H → ℝ}
    (hs₂ : Continuous s₂) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Real.log (wilsonPartition4D (G × H) (sumAction s₁ s₂) β N)
      = Real.log (wilsonPartition4D G s₁ β N) + Real.log (wilsonPartition4D H s₂ β N) := by
  rw [wilsonPartition4D_prod,
    Real.log_mul (wilsonPartition4D_pos G hs₁ β N).ne' (wilsonPartition4D_pos H hs₂ β N).ne']

/-- `PG6` (`swapDefect4D_prod`). THE SWAP DEFECT OF THE PAIR IS THE SUM OF THE TWO SWAP DEFECTS. -/
theorem swapDefect4D_prod {s₁ : G → ℝ} (hs₁ : Continuous s₁) {s₂ : H → ℝ} (hs₂ : Continuous s₂)
    (β : ℝ) (L : ℕ) :
    swapDefect4D (G × H) (sumAction s₁ s₂) β L
      = swapDefect4D G s₁ β L + swapDefect4D H s₂ β L := by
  unfold swapDefect4D
  split_ifs with hL
  · rw [log_wilsonPartition4D_prod G H hs₁ hs₂, log_wilsonPartition4D_prod G H hs₁ hs₂]
    ring
  · exact (add_zero 0).symm

end BothContinuous

/-! ### Three groups, and the circle with `SU(2)` and `SU(3)` -/

section Three

variable (G H K : Type*)
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- `PG7` (`wilsonPartition4D_prod₃`). The partition sum of three groups together is the product
of the three partition sums. -/
theorem wilsonPartition4D_prod₃ (s₁ : G → ℝ) (s₂ : H → ℝ) (s₃ : K → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D (G × H × K) (sumAction s₁ (sumAction s₂ s₃)) β N
      = wilsonPartition4D G s₁ β N
        * (wilsonPartition4D H s₂ β N * wilsonPartition4D K s₃ β N) := by
  rw [wilsonPartition4D_prod G (H × K), wilsonPartition4D_prod H K]

/-- `PG7` (`ymExpect4D_prod₃`). The expectation of a product of one observable of each of three
kinds is the product of the three expectations. -/
theorem ymExpect4D_prod₃ (s₁ : G → ℝ) (s₂ : H → ℝ) (s₃ : K → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (F₁ : (Link4D N → G) → ℝ) (F₂ : (Link4D N → H) → ℝ)
    (F₃ : (Link4D N → K) → ℝ) :
    ymExpect4D (G × H × K) (sumAction s₁ (sumAction s₂ s₃)) β N
        (fun W ↦ F₁ (fstConf W) * (F₂ (fstConf (sndConf W)) * F₃ (sndConf (sndConf W))))
      = ymExpect4D G s₁ β N F₁ * (ymExpect4D H s₂ β N F₂ * ymExpect4D K s₃ β N F₃) := by
  rw [ymExpect4D_prod G (H × K) s₁ (sumAction s₂ s₃) β N F₁
      (fun V ↦ F₂ (fstConf V) * F₃ (sndConf V)),
    ymExpect4D_prod H K s₂ s₃ β N F₂ F₃]

end Three

/-- `PG7` (`circle_su2_su3_partition`). THE BOX OF THE CIRCLE, `SU(2)` AND `SU(3)` TOGETHER: its
partition sum is the product of the three partition sums, for every three actions. -/
theorem circle_su2_su3_partition (s₁ : Circle → ℝ) (s₂ : SU2Group → ℝ) (s₃ : SU3Group → ℝ)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D (Circle × SU2Group × SU3Group) (sumAction s₁ (sumAction s₂ s₃)) β N
      = wilsonPartition4D Circle s₁ β N
        * (wilsonPartition4D SU2Group s₂ β N * wilsonPartition4D SU3Group s₃ β N) :=
  wilsonPartition4D_prod₃ Circle SU2Group SU3Group s₁ s₂ s₃ β N

/-- `PG7` (`circle_su2_su3_expect`). In the box of the circle, `SU(2)` and `SU(3)` together the
expectation of a product of one observable of each is the product of the three expectations. -/
theorem circle_su2_su3_expect (s₁ : Circle → ℝ) (s₂ : SU2Group → ℝ) (s₃ : SU3Group → ℝ)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F₁ : (Link4D N → Circle) → ℝ)
    (F₂ : (Link4D N → SU2Group) → ℝ) (F₃ : (Link4D N → SU3Group) → ℝ) :
    ymExpect4D (Circle × SU2Group × SU3Group) (sumAction s₁ (sumAction s₂ s₃)) β N
        (fun W ↦ F₁ (fstConf W) * (F₂ (fstConf (sndConf W)) * F₃ (sndConf (sndConf W))))
      = ymExpect4D Circle s₁ β N F₁
        * (ymExpect4D SU2Group s₂ β N F₂ * ymExpect4D SU3Group s₃ β N F₃) :=
  ymExpect4D_prod₃ Circle SU2Group SU3Group s₁ s₂ s₃ β N F₁ F₂ F₃

/-! ### The link measure is the only invariant probability measure of the box -/

section WholeBox

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- `PG9` (`linkHaar4D_eq_probHaar`). The link measure of a box is the normalised Haar measure of
the compact group of its configurations. -/
theorem linkHaar4D_eq_probHaar (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    linkHaar4D G N = probHaar (Link4D N → G) := by
  unfold linkHaar4D
  exact eq_probHaar_of_isMulLeftInvariant_prob (Link4D N → G) (Measure.pi fun _ ↦ probHaar G)

/-- `PG9` (`eq_linkHaar4D_of_isMulLeftInvariant_prob`). THE LINK MEASURE IS THE ONLY INVARIANT
ONE: a probability measure on the configurations of a box that no left turn of the couplers
changes is the link measure. -/
theorem eq_linkHaar4D_of_isMulLeftInvariant_prob (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ν : Measure (Link4D N → G)) [Measure.IsMulLeftInvariant ν] [IsProbabilityMeasure ν] :
    ν = linkHaar4D G N := by
  rw [linkHaar4D_eq_probHaar G N]
  exact eq_probHaar_of_isMulLeftInvariant_prob (Link4D N → G) ν

end WholeBox

end

end Aperanton.WilsonMeasureOfAProductOfTwoGaugeGroupsFactorises4D
