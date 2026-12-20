/-
  Aperanton.HaarIdentityOfTheCentredStapledKernel4D
  The Haar identity of the centred stapled kernel: when the coarse field of root 469's stapled
  kernel is transformed by a coarse gauge function `H U` that depends on the fine field `U`
  continuously and obeys the block conjugation law, the integral against every continuous
  gauge-invariant fine weight is the stapled step of that weight; for the group SU(2) with its
  block centre, with no hypothesis on the map.
-/
import Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

set_option linter.style.header false

/-!
# The Haar identity of the centred stapled kernel

## What it binds
Root 469's stapled kernel `stapledBlockKer` with its covariance `stapledBlockKer_gauge_covariant`
under every gauge change of the fine field, and the lift `fineLiftGauge` of a coarse gauge
function. Root 491's stapled step `stepStapledWeight` of a fine weight, with its statement
`stepStapledWeight_gauge_inv`: the stapled step of a gauge-invariant fine weight is a
gauge-invariant function of the coarse field. Root 849's Haar measure `siteHaar4D` of the
coarse gauge functions, its invariance under left translations, and the joint continuity of
the gauge change. The block centre of the module `BlockCentreOfSU2FromTheTransportsOfACell4D`.

## The statement it supplies
The first calculation of the order of work of 2026-12-19 on the stapled Wilson step: a choice
of coarse gauge that depends on the fine field, local to each cell, leaves the integrated
weight of the block step unchanged. The kernel `K(U, V)` of a stapled step may be replaced by
the centred kernel `K(U, H U · V)`, whose reading of the fine field is the reading of the
stapled map with the readings of the two block centres taken off, and the weight the step
hands to the coarse field is the same function `stepStapledWeight`.

## What it proves
* `HI1` (`integral_gaugeTransform4D`). A gauge change of the fine field does not change an
  integral against the Haar measure of the links.
* `HI2` (`integral_centred_shift`). The integral of the centred kernel against a
  gauge-invariant weight does not change when `H U` is multiplied on the right by a coarse
  gauge function `k'`.
* `HI3` (`integral_centred_stapledBlockKer`). THE HAAR IDENTITY. For `H` continuous with the
  block conjugation law, every continuous gauge-invariant fine weight `W` and every coarse
  field `V`:
  `∫ K(U, H U · V) W(U) dU = stepStapledWeight W V`.
* `HI4` (`integral_centred_stapledBlockKer_su2`). The same for the group SU(2) with `H` the
  block centre, with no hypothesis on the map.

## The argument
The change of variables `U ↦` (the lift of `k'⁻¹`) `· U` with the covariance of the kernel and
the conjugation law of `H` gives `HI2`. The integral is then its own mean over `k'` under the
Haar measure of the coarse gauge functions; the two integrals are exchanged (the integrand is
continuous on a compact space); the left translation by `H U` is taken off by the invariance
of that Haar measure; the integrals are exchanged back, and root 491's
`stepStapledWeight_gauge_inv` removes the gauge change of the coarse field.

## From which hypotheses
The fine sides are twice the coarse sides; the class function `s` of the kernel is continuous
and invariant under conjugation; `W` is continuous and invariant under every gauge change of
the fine field; `H` is continuous and obeys
`H (gaugeTransform4D (fineLiftGauge k) U) = fun y ↦ k y * H U y * (k y)⁻¹`. `HI4`: the first
three.

## How it meets the other roots
Root 849 averages the kernel over the gauge changes of the fine field at a fixed coarse
field; here the coarse field is moved by a gauge function that the fine field determines. The
identity holds for the unnormalised numerator of every continuous gauge-invariant insertion,
since such an insertion times `W` is again a continuous gauge-invariant weight. Root 1519
holds the reading of the stapled map on the one-loop instrument, to which the readings of the
block centres are to be joined.

## The domain of the theorems
`HI1` to `HI3`: every compact group with its Haar probability, every pair of boxes with
`Nf μ = 2 * Nc μ`, every real sharpness `a`. `HI4`: the group SU(2).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

namespace Aperanton.HaarIdentityOfTheCentredStapledKernel4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- `HI1` (`integral_gaugeTransform4D`). A gauge change of the fine field does not change an
integral against the Haar measure of the links. -/
theorem integral_gaugeTransform4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (g : Site4D N → G)
    (f : (Link4D N → G) → ℝ) :
    ∫ U, f (gaugeTransform4D g U) ∂(linkHaar4D G N) = ∫ U, f U ∂(linkHaar4D G N) := by
  set me := (gaugeHomeomorph4D G (N := N) g).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
    measurePreserving_gaugeTransform4D G (N := N) g
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  rfl

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [T2Space G] in
/-- `HI2` (`integral_centred_shift`). The integral of the centred kernel does not change when
the block centre is multiplied on the right by a coarse gauge function. -/
theorem integral_centred_shift (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ}
    (hWg : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (H : (Link4D Nf → G) → Site4D Nc → G)
    (hcov : ∀ (k : Site4D Nc → G) (U : Link4D Nf → G),
      H (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) = fun y ↦ k y * H U y * (k y)⁻¹)
    (V : Link4D Nc → G) (k' : Site4D Nc → G) :
    ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U) V) * W U
        ∂(linkHaar4D G Nf)
      = ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U * k') V) * W U
        ∂(linkHaar4D G Nf) := by
  rw [← integral_gaugeTransform4D G (fineLiftGauge (Nf := Nf) k'⁻¹)
    (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U) V) * W U)]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only
  have e : (fun y ↦ k'⁻¹ y * H U y * (k'⁻¹ y)⁻¹) = k'⁻¹ * (H U * k') := by
    funext y
    simp [mul_assoc]
  have hk : coarseGaugeOf (Nc := Nc) (fineLiftGauge (Nf := Nf) k'⁻¹) = k'⁻¹ :=
    coarseGaugeOf_fineLiftGauge hNf k'⁻¹
  have hc := stapledBlockKer_gauge_covariant G hNf hs hs_conj a
    (fineLiftGauge (Nf := Nf) k'⁻¹) U (gaugeTransform4D (H U * k') V)
  rw [hk] at hc
  rw [hcov k'⁻¹ U, hWg, e, gaugeTransform4D_mul, hc]

/-- `HI3` (`integral_centred_stapledBlockKer`). THE HAAR IDENTITY OF THE CENTRED KERNEL. Let
`H` send a fine field to a coarse gauge function, continuously, with the block conjugation
law: under a coarse gauge transformation `k` lifted constantly to each cell, `H` at `y` is
conjugated by `k y`. Then for every continuous gauge-invariant fine weight `W` and every
coarse field `V`, the integral of the stapled kernel at the coarse field `V` transformed by
`H U`, against `W`, is the stapled step of `W` at `V`. -/
theorem integral_centred_stapledBlockKer (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W)
    (hWg : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (H : (Link4D Nf → G) → Site4D Nc → G) (hH : Continuous H)
    (hcov : ∀ (k : Site4D Nc → G) (U : Link4D Nf → G),
      H (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) = fun y ↦ k y * H U y * (k y)⁻¹)
    (V : Link4D Nc → G) :
    ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U) V) * W U
        ∂(linkHaar4D G Nf)
      = stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  have hK := continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a
  have hshift : ∀ k : Site4D Nc → G,
      ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U * k) V) * W U
          ∂(linkHaar4D G Nf)
        = ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U) V) * W U
          ∂(linkHaar4D G Nf) :=
    fun k ↦ (integral_centred_shift G hNf hs hs_conj a hWg H hcov V k).symm
  have h1 : ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U) V) * W U
        ∂(linkHaar4D G Nf)
      = ∫ k, (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (gaugeTransform4D (H U * k) V) * W U ∂(linkHaar4D G Nf)) ∂(siteHaar4D G Nc) := by
    simp_rw [hshift]
    rw [integral_const, probReal_univ, one_smul]
  have hjoint : Continuous fun p : (Site4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 (gaugeTransform4D (H p.2 * p.1) V)
        * W p.2 :=
    (hK.comp (continuous_snd.prodMk ((continuous_gaugeTransform4D_pair G (N := Nc)).comp
      (((hH.comp continuous_snd).mul continuous_fst).prodMk continuous_const)))).mul
      (hW.comp continuous_snd)
  have : IsProbabilityMeasure ((siteHaar4D G Nc).prod (linkHaar4D G Nf)) := by infer_instance
  have hint : Integrable (fun p : (Site4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 (gaugeTransform4D (H p.2 * p.1) V)
        * W p.2) ((siteHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hleft : ∀ U : Link4D Nf → G,
      ∫ k, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D (H U * k) V) * W U
          ∂(siteHaar4D G Nc)
        = ∫ k, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D k V) * W U
          ∂(siteHaar4D G Nc) :=
    fun U ↦ siteHaar4D_left_invariant G Nc (H U)
      (fun k ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D k V) * W U)
  have hjoint2 : Continuous fun p : (Link4D Nf → G) × (Site4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.1 (gaugeTransform4D p.2 V) * W p.1 :=
    (hK.comp (continuous_fst.prodMk ((continuous_gaugeTransform4D_pair G (N := Nc)).comp
      (continuous_snd.prodMk continuous_const)))).mul (hW.comp continuous_fst)
  have : IsProbabilityMeasure ((linkHaar4D G Nf).prod (siteHaar4D G Nc)) := by infer_instance
  have hint2 : Integrable (fun p : (Link4D Nf → G) × (Site4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.1 (gaugeTransform4D p.2 V) * W p.1)
      ((linkHaar4D G Nf).prod (siteHaar4D G Nc)) :=
    hjoint2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hstep : ∀ k : Site4D Nc → G,
      ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (gaugeTransform4D k V) * W U
          ∂(linkHaar4D G Nf)
        = stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V :=
    fun k ↦ stepStapledWeight_gauge_inv G hNf hs hs_conj a hWg k V
  rw [h1, MeasureTheory.integral_integral_swap hint]
  simp_rw [hleft]
  rw [MeasureTheory.integral_integral_swap hint2]
  simp_rw [hstep]
  rw [integral_const, probReal_univ, one_smul]


/-! ### The group SU(2) with its block centre -/

section SU2

open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- `HI4` (`integral_centred_stapledBlockKer_su2`). THE CENTRED STAPLED KERNEL OF SU(2) HAS
THE INTEGRATED WEIGHT OF THE STAPLED STEP: with the coarse field transformed by the block
centre of the fine field, the integral of the stapled kernel against every continuous
gauge-invariant fine weight is the stapled step of that weight. -/
theorem integral_centred_stapledBlockKer_su2 (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : SU2Group → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : SU2Group, s (h * u * h⁻¹) = s u)
    (a : ℝ) {W : (Link4D Nf → SU2Group) → ℝ} (hW : Continuous W)
    (hWg : ∀ (g : Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group),
      W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → SU2Group) :
    ∫ U, stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) s a U
        (gaugeTransform4D (fun y ↦ blockCentre U y) V) * W U ∂(linkHaar4D SU2Group Nf)
      = stepStapledWeight SU2Group (Nf := Nf) (Nc := Nc) s a W V :=
  integral_centred_stapledBlockKer SU2Group hNf hs hs_conj a hW hWg
    (fun U y ↦ blockCentre U y) continuous_blockCentre
    (fun k U ↦ funext fun y ↦ blockCentre_blockLift hNf k U y) V

end SU2

end Aperanton.HaarIdentityOfTheCentredStapledKernel4D
