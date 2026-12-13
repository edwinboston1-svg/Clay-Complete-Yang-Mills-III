/-
  Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D
  The Ward identity (F2) of the link measure exp(a charPlaq v) dv on a compact group: for the
  generator K of a one-parameter subgroup in the carrier, a times the integral of (Re tr K v)
  squared equals minus the integral of Re tr K K v, both against the weight, and the same for the
  normalised means; a tool of item N2 on the route to S1 (Task B1), proving no statement of the
  seven.
-/
import Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D

set_option linter.style.header false

/-
  Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D
  The Ward identity of the link measure exp (a charPlaq v) dv on the group, along a
  one-parameter subgroup of the carrier. FROM the right invariance of the Haar measure,
  differentiated once under the integral; no hypothesis on Wilson's weight.
-/

/-!
The Ward identity of the link measure.

WHAT IT BINDS. `charPlaq G R`, the Haar probability measure `probHaar G`, a continuous unitary
representation `R : ContUnitaryRep G d`, and a one-parameter subgroup `φ` of the group whose
matrices are `exp (ε K)`, in the form the calculus of root 1211 takes it (`pJet_oneParam`).

WHAT IT PROVES. `WI1`: `w ↦ Re tr (C ρ w)` is continuous. `WI2`: along the orbit,
`Re tr (C ρ (v φ t)) = Re tr (exp (t K) (C ρ v))`. `WI3`: its derivative in `t` is
`Re tr (K C ρ (v φ t))`. `WI4`: a function on the group whose derivative along every orbit
`t ↦ v φ t` is a continuous function `H'` of the point has `∫ H' = 0`. `WI5`: THE WARD IDENTITY,
`a ∫ (Re tr K ρ v)² exp (a charPlaq v) dv = −∫ Re tr (K K ρ v) exp (a charPlaq v) dv`.
`WI6`: the same for the means under the link measure `exp (a charPlaq v) dv / Z`.

ITS STRENGTH. Every compact group, every continuous unitary representation, every real `a`,
every generator `K` of a one-parameter subgroup; no irreducibility and no faithfulness. It is a
tool on the route to the first marked statement (Task B1, item N2) and proves no statement of
the seven.

THE DOMAIN. A compact Hausdorff second countable group with its Borel sets and its Haar
probability measure.
-/

namespace Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D

/-- **`WI1` (`continuous_re_trace_mul_rho`).** The real trace of a fixed matrix times the matrix
    of the representation is a continuous function on the group. -/
theorem continuous_re_trace_mul_rho {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (C : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun w : G ↦ (Matrix.trace (C * R.ρ w)).re) := by
  refine continuous_re_trace_entry (M := fun w : G ↦ C * R.ρ w) fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (R.ρ_cont k j)

/-- **`WI2` (`re_trace_mul_rho_mul_oneParam`).** Along the orbit of a one-parameter subgroup with
    the generator `K`: `Re tr (C ρ (v φ t)) = Re tr (exp (t K) (C ρ v))`. -/
theorem re_trace_mul_rho_mul_oneParam {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (K C : Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • K)) (v : G) (t : ℝ) :
    (Matrix.trace (C * R.ρ (v * φ t))).re =
      (Matrix.trace (NormedSpace.exp (t • K) * (C * R.ρ v))).re := by
  rw [R.ρ_mul, hφ t, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- **`WI3` (`hasDerivAt_re_trace_mul_rho_oneParam`).** THE DERIVATIVE ALONG THE ORBIT: the
    function `t ↦ Re tr (C ρ (v φ t))` has the derivative `Re tr (K C ρ (v φ t))`. -/
theorem hasDerivAt_re_trace_mul_rho_oneParam {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (K C : Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • K)) (v : G) (t : ℝ) :
    HasDerivAt (fun e : ℝ ↦ (Matrix.trace (C * R.ρ (v * φ e))).re)
      ((Matrix.trace (K * C * R.ρ (v * φ t))).re) t := by
  have h : HasDerivAt
      (fun e : ℝ ↦ (Matrix.trace (NormedSpace.exp (e • K) * (C * R.ρ v))).re)
      ((Matrix.trace (NormedSpace.exp (t • K) * (K * (C * R.ρ v)))).re) t :=
    hasDerivAt_re_trace_entry (M := fun e : ℝ ↦ NormedSpace.exp (e • K) * (C * R.ρ v))
      fun i j ↦ hasDerivAt_exp_mul_entry K (C * R.ρ v) t i j
  have hf : (fun e : ℝ ↦ (Matrix.trace (C * R.ρ (v * φ e))).re) =
      fun e ↦ (Matrix.trace (NormedSpace.exp (e • K) * (C * R.ρ v))).re :=
    funext fun e ↦ re_trace_mul_rho_mul_oneParam R K C φ hφ v e
  rw [hf, re_trace_mul_rho_mul_oneParam R K (K * C) φ hφ v t, Matrix.mul_assoc]
  exact h

/-- **`WI4` (`integral_orbit_derivative_eq_zero`).** THE RIGHT INVARIANCE OF THE HAAR MEASURE,
    DIFFERENTIATED: if `t ↦ H (v φ t)` has the derivative `H' (v φ t)` at every `t`, for every
    `v`, with `H` and `H'` continuous, then the Haar integral of `H'` is zero. -/
theorem integral_orbit_derivative_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (φ : ℝ → G) {H H' : G → ℝ}
    (hH : Continuous H) (hH' : Continuous H')
    (hd : ∀ (v : G) (e : ℝ), HasDerivAt (fun x : ℝ ↦ H (v * φ x)) (H' (v * φ e)) e) :
    ∫ v, H' v ∂probHaar G = 0 := by
  have cm : ∀ g : G, Continuous (fun b : G ↦ b * g) := fun _ ↦
    continuous_id.mul continuous_const
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set G)).exists_bound_of_continuousOn
    hH'.continuousOn
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := probHaar G)
    (F := fun (e : ℝ) (v : G) ↦ H (v * φ e)) (F' := fun (e : ℝ) (v : G) ↦ H' (v * φ e))
    (x₀ := (0 : ℝ)) (bound := fun _ ↦ C) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun e ↦ (hH.comp (cm (φ e))).aestronglyMeasurable)
    ((hH.comp (cm (φ 0))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hH'.comp (cm (φ 0))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v e _ ↦ hC (v * φ e) (Set.mem_univ _))
    (integrable_const _)
    (Filter.Eventually.of_forall fun v e _ ↦ hd v e)).2
  have hconst : (fun e : ℝ ↦ ∫ v, H (v * φ e) ∂probHaar G) =
      fun _ ↦ ∫ v, H v ∂probHaar G :=
    funext fun e ↦ integral_mul_right_eq_self (μ := probHaar G) H (φ e)
  have hc : HasDerivAt (fun e : ℝ ↦ ∫ v, H (v * φ e) ∂probHaar G) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const _ _
  exact (integral_mul_right_eq_self (μ := probHaar G) H' (φ 0)).symm.trans (key.unique hc)

/-- **`WI5` (`ward_identity_integral`).** THE WARD IDENTITY OF THE LINK MEASURE. For the generator
    `K` of a one-parameter subgroup of the group in the representation and every real `a`:
    `a ∫ (Re tr K ρ v)² exp (a charPlaq v) dv = −∫ Re tr (K K ρ v) exp (a charPlaq v) dv`. -/
theorem ward_identity_integral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (a : ℝ)
    (K : Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • K)) :
    a * ∫ v, (Matrix.trace (K * R.ρ v)).re ^ 2 * Real.exp (a * charPlaq G R v) ∂probHaar G =
      -∫ v, (Matrix.trace (K * K * R.ρ v)).re * Real.exp (a * charPlaq G R v) ∂probHaar G := by
  have cs : Continuous (fun w : G ↦ charPlaq G R w) := by
    have h := continuous_re_trace_mul_rho R (1 : Matrix (Fin d) (Fin d) ℂ)
    simp only [Matrix.one_mul] at h
    exact h
  have cp := continuous_re_trace_mul_rho R K
  have cq := continuous_re_trace_mul_rho R (K * K)
  have cE : Continuous (fun w : G ↦ Real.exp (a * charPlaq G R w)) :=
    Real.continuous_exp.comp (continuous_const.mul cs)
  have d0 : ∀ (v : G) (e : ℝ), HasDerivAt (fun x : ℝ ↦ charPlaq G R (v * φ x))
      ((Matrix.trace (K * R.ρ (v * φ e))).re) e := by
    intro v e
    have h := hasDerivAt_re_trace_mul_rho_oneParam R K 1 φ hφ v e
    simp only [Matrix.one_mul, Matrix.mul_one] at h
    exact h
  have hz := integral_orbit_derivative_eq_zero φ
    (H := fun w : G ↦ (Matrix.trace (K * R.ρ w)).re * Real.exp (a * charPlaq G R w))
    (H' := fun w : G ↦ (Matrix.trace (K * K * R.ρ w)).re * Real.exp (a * charPlaq G R w) +
      (Matrix.trace (K * R.ρ w)).re *
        (Real.exp (a * charPlaq G R w) * (a * (Matrix.trace (K * R.ρ w)).re)))
    (cp.mul cE) ((cq.mul cE).add (cp.mul (cE.mul (continuous_const.mul cp))))
    fun v e ↦ (hasDerivAt_re_trace_mul_rho_oneParam R K K φ hφ v e).mul
      ((d0 v e).const_mul a).exp
  have i1 : Integrable (fun v : G ↦ (Matrix.trace (K * K * R.ρ v)).re *
      Real.exp (a * charPlaq G R v)) (probHaar G) :=
    (cq.mul cE).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun v : G ↦ (Matrix.trace (K * R.ρ v)).re ^ 2 *
      Real.exp (a * charPlaq G R v)) (probHaar G) :=
    ((cp.pow 2).mul cE).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ v : G, (Matrix.trace (K * K * R.ρ v)).re * Real.exp (a * charPlaq G R v) +
      (Matrix.trace (K * R.ρ v)).re *
        (Real.exp (a * charPlaq G R v) * (a * (Matrix.trace (K * R.ρ v)).re)) =
      (Matrix.trace (K * K * R.ρ v)).re * Real.exp (a * charPlaq G R v) +
        a * ((Matrix.trace (K * R.ρ v)).re ^ 2 * Real.exp (a * charPlaq G R v)) :=
    fun v ↦ by ring
  have hsum := integral_add i1 (i2.const_mul a)
  rw [integral_const_mul] at hsum
  have hz' : ∫ v, ((Matrix.trace (K * K * R.ρ v)).re * Real.exp (a * charPlaq G R v) +
      a * ((Matrix.trace (K * R.ρ v)).re ^ 2 * Real.exp (a * charPlaq G R v)))
      ∂probHaar G = 0 :=
    (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ (hpt v).symm)).trans hz
  exact eq_neg_of_add_eq_zero_right (hsum.symm.trans hz')

/-- **`WI6` (`linkTiltMean`).** The mean of a function on the group under the link measure
    `exp (a charPlaq v) dv / Z`, `Z` the integral of the weight. -/
noncomputable def linkTiltMean {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (a : ℝ)
    (f : G → ℝ) : ℝ :=
  (∫ v, f v * Real.exp (a * charPlaq G R v) ∂probHaar G) /
    ∫ v, Real.exp (a * charPlaq G R v) ∂probHaar G

/-- **`WI6` (`ward_identity_linkTiltMean`).** THE WARD IDENTITY FOR THE MEANS:
    `a E_a[(Re tr K ρ v)²] = −E_a[Re tr (K K ρ v)]` under the link measure. -/
theorem ward_identity_linkTiltMean {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (a : ℝ)
    (K : Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • K)) :
    a * linkTiltMean R a (fun v ↦ (Matrix.trace (K * R.ρ v)).re ^ 2) =
      -linkTiltMean R a (fun v ↦ (Matrix.trace (K * K * R.ρ v)).re) := by
  have h := ward_identity_integral R a K φ hφ
  simp only [linkTiltMean]
  rw [← mul_div_assoc, h, neg_div]

end Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D
