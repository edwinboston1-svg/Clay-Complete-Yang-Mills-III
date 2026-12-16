import Aperanton.SquareDeficitThirdOrderAndFrames4D
import Aperanton.LieExpHaarJacobian4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

/-!
# The cubic remainder of the Wilson deficit and the Haar density of the exponential chart, summed over a box

Namespace `Aperanton.BoxFluctuation`. The module imports `SquareDeficitThirdOrderAndFrames4D`
and `LieExpHaarJacobian4D`. `U` is a field of unitary matrices on the links of a periodic box
`N`, and `X` a field of skew-Hermitian matrices on the links.

* `same_link`: the `k`-th link of a plaquette is the same link in the two enumerations
  `plaqFourLinks4D` and `plaqLink`.
* `cubic_four`: for four numbers `a i ≤ r` with `r ≥ 0`, `(∑ a i)³ ≤ 16 r ∑ (a i)²`.
* `multiplicity`: for `w ≥ 0` on the links, the sum over the plaquettes of the sum of `w` over
  the four links of the plaquette is at most `6 ∑_e w e`.
* `cubicRest U X hX p`: the deficit of the plaquette `p` at the field `U e * exp (X e)` minus
  its deficit at `U`, minus the first-order term (the inner product of the covariant curl of `X`
  with the sine part of the holonomy), minus one half of the three second-order terms
  `wilsonPlaqQuadCurl`, `wilsonPlaqQuadCos` and `wilsonPlaqQuadPara`.
* `box_cubic`: if every `X e` has Frobenius norm at most `r`, then
  `|∑_p cubicRest U X hX p| ≤ 16 √d r ∑_e ‖X e‖²`. The constant does not depend on the periods
  of the box.
* `box_haar`: for the carrier `L` of a compact connected simple Lie group there is `C > 0` such
  that for every finite family `X` of tangent vectors with norms at most `r ≤ 1 / 10` the product
  of the densities `haarExpJacobian (X e)` is positive and
  `|log (∏_e haarExpJacobian (X e)) + (killingRatio L / 24) ∑_e ‖X e‖²| ≤ C r² ∑_e ‖X e‖²`.
  The constant does not depend on the family.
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

lemma same_link (p : Plaquette4D N) (k : Fin 4) : plaqFourLinks4D p k = plaqLink p k := by
  obtain ⟨x,⟨⟨μ,ν⟩,h⟩⟩ := p
  fin_cases k
  · exact (plaqLink_zero x μ ν h).symm
  · exact (plaqLink_one x μ ν h).symm
  · exact (plaqLink_two x μ ν h).symm
  · exact (plaqLink_three x μ ν h).symm

lemma cubic_four (a : Fin 4 → ℝ) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, a i ≤ r) :
    (∑ i, a i)^3 ≤ (16*r) * ∑ i, (a i)^2 := by
  have ht : ∑ i, a i ≤ 4*r := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  have hs : (∑ i, a i)^2 ≤ 4 * ∑ i, (a i)^2 := by
    simp only [Fin.sum_univ_four]
    nlinarith only [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3),
      sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 2 - a 3)]
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4*r)).trans (le_of_eq (by ring))

variable [∀ μ, NeZero (N μ)]

lemma multiplicity (w : Link4D N → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∑ p : Plaquette4D N, ∑ k, w (plaqFourLinks4D p k) ≤ 6 * ∑ e, w e := by
  classical
  let s := (Finset.univ : Finset (Plaquette4D N × Fin 4))
  let f (q : Plaquette4D N × Fin 4) := plaqLink q.1 q.2
  have hs : ∑ p : Plaquette4D N, ∑ k, w (plaqFourLinks4D p k) = ∑ q ∈ s, w (f q) := by
    simp only [s, Fintype.sum_prod_type, same_link, f]
  rw [hs, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := f)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have he : ∑ q ∈ s.filter (fun q ↦ f q = e), w (f q) =
      ∑ _q ∈ s.filter (fun q ↦ f q = e), w e :=
    Finset.sum_congr rfl fun q hq ↦ congrArg w (Finset.mem_filter.mp hq).2
  rw [he, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw e)
  exact_mod_cast card_plaqLink_fibre_le e

def cubicRest (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) : ℝ :=
  wilsonPlaqDeficitCurve U X hX p 1 - wilsonPlaqDeficitCurve U X hX p 0 -
    frobInner (plaqCovCurlExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1) -
    (1/2:ℝ) * (wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p + wilsonPlaqQuadPara U X p)

theorem box_cubic (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e)
    {r : ℝ} (hr : 0 ≤ r) (hball : ∀ e, frobNorm (X e) ≤ r) :
    |∑ p, cubicRest U X hX p| ≤ 16 * Real.sqrt d * r * ∑ e, frobNorm (X e)^2 := by
  let w (e : Link4D N) := frobNorm (X e)^2
  let C := Real.sqrt d / 6 * (16*r)
  have hp (p : Plaquette4D N) : |cubicRest U X hX p| ≤ C * ∑ k, w (plaqFourLinks4D p k) := by
    refine (wilsonPlaqDeficit_cubic_remainder_le U X hX p).trans ?_
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cubic_four _ hr (fun k ↦ hball (plaqFourLinks4D p k)))
      (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun p _ ↦ hp p)).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (multiplicity w (fun _ ↦ sq_nonneg _))
    (by unfold C; positivity : 0 ≤ C)).trans ?_
  unfold C w
  exact le_of_eq (by ring)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem box_haar (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C > 0, ∀ {ι : Type} [Fintype ι] (X : ι → lieTangent (carrierRange L) (isClosed_carrierRange L))
      {r : ℝ}, r ≤ 1/10 → (∀ e, frobNorm (X e).1 ≤ r) →
      0 < ∏ e, haarExpJacobian (X e) ∧
      |Real.log (∏ e, haarExpJacobian (X e)) + killingRatio L / 24 * ∑ e, frobNorm (X e).1^2| ≤
        C * r^2 * ∑ e, frobNorm (X e).1^2 := by
  obtain ⟨C,hC,h⟩ := log_haarExpJacobian_expansion L
  refine ⟨C,hC,?_⟩
  intro ι inst X r hr hX
  have hp (e : ι) : 0 < haarExpJacobian (X e) := haarExpJacobian_pos ((hX e).trans hr)
  refine ⟨Finset.prod_pos (fun e _ ↦ hp e), ?_⟩
  rw [Real.log_prod (fun e _ ↦ (hp e).ne'), Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  refine (h (X e) ((hX e).trans hr)).trans ?_
  rw [show frobNorm (X e).1^4 = frobNorm (X e).1^2 * frobNorm (X e).1^2 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg _) (hX e) 2) hC.le) (sq_nonneg _)

end
end Aperanton.BoxFluctuation
