/-
  Aperanton.PlaneMaxwellRelationOfTheIntegratedSliceInClosedForm4D
  The Maxwell relation in a coordinate plane for the integrated slice of one block step, with
  its remainder in closed form: the layers at half the side of the torus are farther from the
  origin than the range of the decay of the Hessian kernel once the side is large enough, so
  the transverse stiffness plus twice the mixed entry of the cross kernel is exponentially
  small in the radius of the shield.
-/
import Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D

set_option linter.style.header false

/-!
# The Maxwell relation in a coordinate plane, in closed form

## What it binds
The Hessian kernel `hessKernel` of the integrated slice of one block step at the unit coarse
field, its bound at every distance beyond one ball `hessKernel_abs_le_of_far_oneBall`, the
far absolute sums `farAbs` and the relation `abs_hessKernel_transverse_add_two_mixed_le` in a
coordinate plane.

## What it proves
* `PMR0` (`farAbs_le_of_bound`). A kernel that is at most `b` on the far layers of the
  coordinate `α` has a far absolute sum of at most the number of sites times `b`.
* `PMR1` (`far_layer_dist`, `far_layer_shift_dist`). On a torus whose side along `α` is at
  least `2 (r + 3)`, a site of a far layer of `α` lies farther than `r + 1` from the origin,
  and so does every one of its unit shifts farther than `r`.
* `PMR2` (`abs_hessKernel_transverse_add_two_mixed_le_closedForm`). THE MAXWELL RELATION IN A
  COORDINATE PLANE WITH ITS REMAINDER IN CLOSED FORM: there are `D_sh, c_sw, β_sh, C_sh, θ_sh`
  (`θ_sh < 1`, free of the coupling and of the torus) such that on every doubled torus whose
  sides along `α ≠ γ` are at least `2 (ρ + D_sh + 3)`, for every radius `1 ≤ ρ ≤ c_sw β` and
  every `β ≥ β_sh`, along every tangent vector of every compact connected simple Lie group,
  `|κ_⊥ + 2 T_mixed| ≤ ½ P(n_α, n_γ) V (a_ker β)² E (F + E) C_sh θ_sh^ρ`,
  with `P` the polynomial of the two sides of the relation and `V` the number of sites.

## How it meets the other roots
The relation in a coordinate plane leaves three sums over the layers at half the side of the
torus. The Hessian kernel is bounded at every distance beyond one ball with the rate
`θ_sh^ρ`, `ρ ≤ c_sw β`. A layer at half the side lies beyond that ball as soon as the side
exceeds twice the radius of the ball, and the three sums are then at most the number of sites
times that bound.

## Its strength
No named hypothesis: `0 < a_ker ≤ 1 / (10¹⁷ d²)`, `β ≥ β_sh`, `1 ≤ ρ ≤ c_sw β`, sides at least
`2 (ρ + D_sh + 3)` along the two coordinates. The factor `V` counts every site of the torus
and the constant is of the order `(a_ker β)²`. The entries that involve a third coordinate
and the value of the transverse stiffness are not treated. The count read from the finish
line of the named statements stays seven.

## The domain of the theorems
`PMR0`, `PMR1`: every torus. `PMR2`: every compact connected simple Lie group, every doubled
torus with the two sides as stated.
-/

set_option autoImplicit false

namespace Aperanton.PlaneMaxwellRelationOfTheIntegratedSliceInClosedForm4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D

noncomputable section

/-! ## Section 0 (`PMR0`). The far absolute sum of a kernel bounded on the far layers -/

/-- **`PMR0` (`farAbs_le_of_bound`).** A kernel whose entries on the far layers of the
    coordinate `α` are at most `b ≥ 0` has a far absolute sum of at most the number of sites
    times `b`. -/
theorem farAbs_le_of_bound {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (α : Fin 4) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ z : Site4D N, (N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)| → |k z| ≤ b) :
    farAbs k α ≤ (Fintype.card (Site4D N) : ℝ) * b := by
  unfold farAbs
  have hterm : ∀ z ∈ (Finset.univ : Finset (Site4D N)),
      (if (N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)| then |k z| else 0) ≤ b := fun z _ ↦ by
    by_cases h : (N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)|
    · rw [ite_eq_left h]
      exact hb z h
    · rw [ite_eq_right h]
      exact hb0
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum

/-! ## Section 1 (`PMR1`). A far layer lies far from the origin -/

/-- **`PMR1` (`far_layer_dist`).** On a torus whose side along `α` is at least `2 (r + 3)`, a
    site whose centred coordinate `α` is at least `n / 2 − 1` in absolute value lies farther
    than `r + 1` from the origin. -/
theorem far_layer_dist {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (α : Fin 4) {r : ℕ}
    (hside : 2 * (r + 3) ≤ N α) (z : Site4D N)
    (hz : (N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)|) :
    r + 1 < siteInfDist (0 : Site4D N) z := by
  have h1 := abs_centredCoord_le_siteInfDist z α
  have h2 : ((2 * (r + 3) : ℕ) : ℝ) ≤ (N α : ℝ) := by exact_mod_cast hside
  push_cast at h2
  have h3 : ((r + 1 : ℕ) : ℝ) < (siteInfDist (0 : Site4D N) z : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h3

/-- **`PMR1` (`far_layer_shift_dist`).** Under the same hypotheses every unit shift of the
    site lies farther than `r` from the origin. -/
theorem far_layer_shift_dist {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (α : Fin 4) {r : ℕ}
    (hside : 2 * (r + 3) ≤ N α) (z : Site4D N)
    (hz : (N α : ℝ) / 2 - 1 ≤ |centredCoord (z α)|) (μ : Fin 4) :
    r < siteInfDist (0 : Site4D N) (shiftSite4D z μ) := by
  have h1 := far_layer_dist α hside z hz
  have h2 := siteInfDist_triangle (0 : Site4D N) (shiftSite4D z μ) z
  have h3 := siteInfDist_shiftSite4D_le_one z μ
  rw [siteInfDist_symm (shiftSite4D z μ) z] at h2
  omega

/-! ## Section 2 (`PMR2`). The relation in closed form on Wilson's measure -/

/-- **`PMR2` (`abs_hessKernel_transverse_add_two_mixed_le_closedForm`).** THE MAXWELL RELATION
    IN A COORDINATE PLANE FOR THE INTEGRATED SLICE AT THE FIRST RUNG, WITH ITS REMAINDER IN
    CLOSED FORM: on every doubled torus whose sides along `α ≠ γ` are at least
    `2 (ρ + D_sh + 3)`, the transverse stiffness of the direction `γ` along `α` plus twice the
    mixed entry of the cross kernel of the row `γ` and the direction `α` is at most half a
    polynomial in the two sides times the number of sites times
    `(a_ker β)² E (F + E) C_sh θ_sh^ρ`. -/
theorem abs_hessKernel_transverse_add_two_mixed_le_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {α γ : Fin 4} (_hαγ : α ≠ γ) {ρ : ℕ}
        (_hρ : 1 ≤ ρ) {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (X : rangeTangent L)
        (_hsα : 2 * (ρ + D_sh + 3) ≤ Nc α) (_hsγ : 2 * (ρ + D_sh + 3) ≤ Nc γ),
        |stiffnessCoeff (N := Nc)
              (hessKernel (carrierRange L) (a_ker * β) β Nf
                (simpleGroupOneParamRegular L X)) γ α +
            2 * stiffTensor (N := Nc)
              (crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
                (simpleGroupOneParamRegular L X)) γ α) α γ| ≤
          1 / 2 * (((Nc α : ℝ) / 2 +
              (((Nc α : ℝ) / 2) ^ 2 + (Nc α : ℝ) / 2) * ((Nc γ : ℝ) + 1) +
              ((Nc α : ℝ) + 1) * (2 * (Nc α : ℝ) + 2) * ((Nc γ : ℝ) / 2)) *
            ((Fintype.card (Site4D Nc) : ℝ) *
              ((a_ker * β) ^ 2 *
                (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
                (C_sh * θ_sh ^ ρ)))) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hball⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf α γ hαγ ρ hρ β hβ hρ_sw X hsα hsγ
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hb0 : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
      (C_sh * θ_sh ^ ρ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn)))
      (mul_nonneg hC.le (pow_nonneg hθ0.le ρ))
  have hn2 : 2 ≤ Nc α := by omega
  have hm2 : 2 ≤ Nc γ := by omega
  have hrel := abs_hessKernel_transverse_add_two_mixed_le (carrierRange L) hNf
    (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) (a_ker * β) β
    (simpleGroupOneParamRegular L X) hαγ hn2 hm2
  -- the three far sums
  have hfar : ∀ (δ ν : Fin 4), 2 * (ρ + D_sh + 3) ≤ Nc δ →
      farAbs (N := Nc) (crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
        (simpleGroupOneParamRegular L X)) γ ν) δ ≤
      (Fintype.card (Site4D Nc) : ℝ) *
        ((a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
          (C_sh * θ_sh ^ ρ)) := by
    intro δ ν hsδ
    refine farAbs_le_of_bound _ δ hb0 fun z hz ↦ ?_
    have h1 : ρ + D_sh < siteInfDist (0 : Site4D Nc) z :=
      lt_trans (Nat.lt_succ_self _) (far_layer_dist δ hsδ z hz)
    have h2 : ρ + D_sh < siteInfDist (0 : Site4D Nc) (shiftSite4D z ν) :=
      far_layer_shift_dist δ hsδ z hz ν
    exact hball hNf (0 : Site4D Nc) γ hρ hβ hρ_sw X ((z, ν) : Link4D Nc) h1 h2
  have hA := hfar α γ hsα
  have hB := hfar γ γ hsγ
  have hCc := hfar α α hsα
  have hn0 : (0 : ℝ) ≤ (Nc α : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (Nc γ : ℝ) := Nat.cast_nonneg _
  have hA' := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (Nc α : ℝ) / 2)
  have hB' := mul_le_mul_of_nonneg_left hB
    (by positivity : (0 : ℝ) ≤ (((Nc α : ℝ) / 2) ^ 2 + (Nc α : ℝ) / 2) * ((Nc γ : ℝ) + 1))
  have hC' := mul_le_mul_of_nonneg_left hCc
    (by positivity : (0 : ℝ) ≤ ((Nc α : ℝ) + 1) * (2 * (Nc α : ℝ) + 2) * ((Nc γ : ℝ) / 2))
  refine hrel.trans ?_
  have hK : ∀ z : Site4D Nc, crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
      (simpleGroupOneParamRegular L X)) γ γ z =
      dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
        (simpleGroupOneParamRegular L X)) γ z := fun z ↦ rfl
  have hfun : crossKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
      (simpleGroupOneParamRegular L X)) γ γ =
      dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
        (simpleGroupOneParamRegular L X)) γ := funext hK
  rw [hfun] at hA' hB'
  linarith

end

end Aperanton.PlaneMaxwellRelationOfTheIntegratedSliceInClosedForm4D
