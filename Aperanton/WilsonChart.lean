import Aperanton.BoxFluctuation

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-!
# The Wilson weight of a box in exponential coordinates around a background, with the product of the Haar densities

Namespace `Aperanton.BoxFluctuation`. The module imports `Aperanton.BoxFluctuation`. `L` is the
carrier of a compact connected simple Lie group; `Tangent L` is the tangent space of its range,
`Background L N` the fields of unitary matrices on the links of the box `N`, and `Fields L N`
the fields of tangent vectors on the links.

* `squareSum L X = ∑_e ‖X e‖²`.
* `delta L U X`: the sum over the plaquettes of the deficit at the field `U e * exp (X e)` minus
  the deficit at the background `U`.
* `taylor L U X`: the sum over the plaquettes of the first-order term and of one half of the
  three second-order terms (curl, cosine, paramagnetic) of the deficit at the background `U`.
* `weight L U β X = exp (-β * delta L U X) * ∏_e haarExpJacobian (X e)`: the Wilson weight at the
  coupling `β`, divided by its value at the background, times the density of the product Haar
  measure in the exponential coordinates.
* `approxLog L U β X = -β * taylor L U X - (killingRatio L / 24) * squareSum L X`.
* `radiusError L β r C = β * (16 √(repDim) r) + C r²`.
* `density_sandwich`: there is `C > 0` such that for every box, every background `U`, every
  `β ≥ 0`, every `0 ≤ r ≤ 1 / 10` and every `X` whose norms are all at most `r`,
  `exp (approxLog L U β X - radiusError L β r C * squareSum L X) ≤ weight L U β X` and
  `weight L U β X ≤ exp (approxLog L U β X + radiusError L β r C * squareSum L X)`.
  The constant does not depend on the periods of the box.
* `chart_integral_sandwich`: with the same `C`, for every measure `μ` on the fields and every
  function `w` with values in `[0, ∞]`, on the open product ball
  `B = {X | ∀ e, ‖X e‖ < r}`:
  `∫⁻_B w * exp (approxLog - radiusError * squareSum) dμ ≤ ∫⁻_B w * weight dμ` and
  `∫⁻_B w * weight dμ ≤ ∫⁻_B w * exp (approxLog + radiusError * squareSum) dμ`.
  The function `w` may hold the weight of a block average and the indicator of a region.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix BigOperators
open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SquareDeficitThirdOrderAndFrames4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ParamagneticWholeField
namespace Aperanton.BoxFluctuation
noncomputable section
variable {N : Fin 4 → ℕ} {d : ℕ}


open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]


variable (L : IsCompactConnectedSimpleLieGroup G)

abbrev Tangent := ↥(lieTangent (carrierRange L) (isClosed_carrierRange L))
abbrev Background (N : Fin 4 → ℕ) := Link4D N → Matrix.unitaryGroup (Fin L.repDim) ℂ
abbrev Fields (N : Fin 4 → ℕ) := Link4D N → Tangent L
variable [∀ μ, NeZero (N μ)]

def squareSum (X : Fields L N) := ∑ e, frobNorm (X e).1^2

def delta (U : Background L N) (X : Fields L N) : ℝ :=
  ∑ p, (wilsonPlaqDeficitCurve U (fun e ↦ (X e).1) (fun e ↦ lieTangent_skew (X e).2) p 1 -
    wilsonPlaqDeficitCurve U (fun e ↦ (X e).1) (fun e ↦ lieTangent_skew (X e).2) p 0)

def taylor (U : Background L N) (X : Fields L N) : ℝ :=
  let Y := fun e ↦ (X e).1
  ∑ p, (frobInner (plaqCovCurlExact U Y p) (unitarySinPart (plaquetteHolonomy4D U p).1) +
    (1/2:ℝ) * (wilsonPlaqQuadCurl U Y p + wilsonPlaqQuadCos U Y p + wilsonPlaqQuadPara U Y p))

def weight (U : Background L N) (β : ℝ) (X : Fields L N) :=
  Real.exp (-β * delta L U X) * ∏ e, haarExpJacobian (X e)

def approxLog (U : Background L N) (β : ℝ) (X : Fields L N) :=
  -β * taylor L U X - killingRatio L / 24 * squareSum L X

def radiusError (β r C : ℝ) := β * (16 * Real.sqrt L.repDim * r) + C * r^2

theorem density_sandwich :
    ∃ C > 0, ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Background L N)
      {β r : ℝ}, 0 ≤ β → 0 ≤ r → r ≤ 1/10 → ∀ X : Fields L N,
      (∀ e, frobNorm (X e).1 ≤ r) →
      Real.exp (approxLog L U β X - radiusError L β r C * squareSum L X) ≤ weight L U β X ∧
      weight L U β X ≤ Real.exp (approxLog L U β X + radiusError L β r C * squareSum L X) := by
  obtain ⟨C,hC,hj⟩ := box_haar L
  refine ⟨C,hC,?_⟩
  intro N inst U β r hβ hr ht X hX
  obtain ⟨hp,ha⟩ := hj X ht hX
  have hb := box_cubic U (fun e ↦ (X e).1) (fun e ↦ lieTangent_skew (X e).2) hr hX
  have hrw : delta L U X - taylor L U X =
      ∑ p, cubicRest U (fun e ↦ (X e).1) (fun e ↦ lieTangent_skew (X e).2) p := by
    unfold delta taylor
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold cubicRest
    ring
  rw [← hrw] at hb
  have hb' := abs_le.mp hb
  have ha' := abs_le.mp ha
  unfold weight
  rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  unfold approxLog radiusError squareSum
  constructor <;> linarith only [ha'.1, ha'.2, mul_le_mul_of_nonneg_left hb'.1 hβ,
    mul_le_mul_of_nonneg_left hb'.2 hβ]

/-- Both bounds hold with the same weight, including restrictions and block penalties.
The integral is the nonnegative extended integral in exponential coordinates. -/
theorem chart_integral_sandwich :
    ∃ C > 0, ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Background L N)
      {β r : ℝ}, 0 ≤ β → 0 ≤ r → r ≤ 1/10 →
      ∀ (μ : Measure (Fields L N)) (w : Fields L N → ℝ≥0∞),
      let B := {X : Fields L N | ∀ e, frobNorm (X e).1 < r}
      let Q := fun (s : ℝ) (X : Fields L N) ↦
        w X * ENNReal.ofReal (Real.exp (approxLog L U β X + s * squareSum L X))
      let Z := ∫⁻ X in B, w X * ENNReal.ofReal (weight L U β X) ∂μ
      (∫⁻ X in B, Q (-(radiusError L β r C)) X ∂μ) ≤ Z ∧
      Z ≤ ∫⁻ X in B, Q (radiusError L β r C) X ∂μ := by
  obtain ⟨C,hC,h⟩ := density_sandwich L
  refine ⟨C,hC,?_⟩
  intro N inst U β r hβ hr ht μ w B Q Z
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_forall]
    refine MeasurableSet.iInter fun e ↦ ?_
    exact (measurableSet_lieBall (carrierRange L) (isClosed_carrierRange L) r).preimage
      (measurable_pi_apply e)
  constructor
  · apply setLIntegral_mono' hB
    intro X hx
    have hX : ∀ e, frobNorm (X e).1 ≤ r := fun e ↦ (hx e).le
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w X from bot_le)
    apply ENNReal.ofReal_le_ofReal
    rw [neg_mul, ← sub_eq_add_neg]
    exact (h U hβ hr ht X hX).1
  · apply setLIntegral_mono' hB
    intro X hx
    have hX : ∀ e, frobNorm (X e).1 ≤ r := fun e ↦ (hx e).le
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (h U hβ hr ht X hX).2) (show 0 ≤ w X from bot_le)

end
end Aperanton.BoxFluctuation
