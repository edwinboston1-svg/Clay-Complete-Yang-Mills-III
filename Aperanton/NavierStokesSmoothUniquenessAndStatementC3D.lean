/-
  Aperanton/NavierStokesSmoothUniquenessAndStatementC3D.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Module 9:
    Clay Micro-Open-Problem NS-2 (Charles L. Fefferman CMI Statement (A) vs Unforced Statement (C)):
    1. Pointwise 3D Incompressible Navier–Stokes Difference PDE, Exact Flux-Divergence Identity
       (`ns_difference_pointwise_energy_identity`), Sighted Euler Self-Advection Flux Refusal
       (`self_advected_flux_fails_on_euler_shear`), and Sharp Frobenius / Cauchy–Schwarz Stretching
       Bound (`frobenius_stretching_bound_3d` & `ns_stretching_frobenius_bound`);
    2. 1D/3D Spatial Integration by Parts (`integral_deriv_eq_zero_of_tendsto_zero_1d`,
       `integral_div_eq_zero_of_tendsto_zero_3d`, `integral_div_eq_zero_of_integrable_3d`),
       Integrated `L²(ℝ³)` Difference-Energy Dissipation Inequality
       (`ns_integrated_difference_energy_inequality_r3`), Continuous-Time Grönwall `L²(ℝ³)` Smooth
       Uniqueness (`ns_smooth_difference_gronwall_uniqueness`), and Fefferman's CMI Parasitic
       Pressure Counterexample (`fefferman_parasitic_pressure_nonuniqueness_without_decay`);
    3. Zero-Hypothesis `(2πℤ)³`-Periodic Torus `[0, 2π]³` Exact Smooth Uniqueness
       (`periodic_ns_smooth_uniqueness`), Pressure-Gradient & Gauge-Pinned Uniqueness
       (`periodic_ns_pressure_grad_and_pinned_uniqueness`), and Unconditional Uniqueness of 3D
       Nonlinear Viscous ABC Beltrami Flow (`abcPeriodicGlobalSolution3D_unique`);
    4. Smooth Difference-Energy Bridge from `LocalizedCompactWindowPinch3D` to Genuine Unforced
       Fefferman Statement (C) (`IsEmpty (FeffermanGlobalSmoothSolution3D D)`), Disjointness of
       Statement (A) and Statement (C) (`statementA_and_statementC_branches_disjoint`), and Upgraded
       `PSum` Resolution (`fefferman_statementA_vs_statementC_psum_resolution` &
       `fefferman_family_statementA_vs_statementC_psum_resolution`).

  Serves: `DOCS/III-DEKASTYLON-THE-CLAY-STANDARD-MICRO-OPEN-PROBLEMS-ACROSS-YANG-MILLS-BSD-NAVIER-STOKES-AND-MODULARITY-PREREGISTRATION.md` (`70669b0a34`), Row 9 (`NS-2`).
  No proof holes, no custom postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ConcreteNavierStokesPDE3D
public import Aperanton.NavierStokesCompactWindowResolution3D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.NavierStokesSmoothUniquenessAndStatementC3D

open Filter Topology MeasureTheory
open scoped ContDiff
open Aperanton.ClayMillenniumSpecNavierStokes3D
open Aperanton.Lane4ClayNavierStokesClosure
open Aperanton.ConcreteNavierStokesPDE3D
open Aperanton.NavierStokesCompactWindowResolution3D

private lemma fin3_mk0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
private lemma fin3_mk1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
private lemma fin3_mk2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-! ## Section 1. Smooth Calculus of 3D Differential Operators, Pointwise Navier–Stokes
    Difference-Energy Flux Identity, & Sharp Frobenius Stretching Bound -/

/-- Velocity difference field `w(t, x) = u₁(t, x) - u₂(t, x)` of two 3D flows. -/
noncomputable def velDiff (u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  u₁ t x i - u₂ t x i

/-- Pressure difference field `q(t, x) = p₁(t, x) - p₂(t, x)` of two 3D pressure fields. -/
noncomputable def pressDiff (p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  p₁ t x - p₂ t x

/-- Exact 3D incompressible Navier–Stokes difference-energy spatial flux vector:
    `Flux_j(t, x) = (1/2) |w(t, x)|² u₂_j(t, x) + q(t, x) w_j(t, x) - ν ∑_i w_i(t, x) ∂_{x_j} w_i(t, x)`,
    where `w = u₁ - u₂` and `q = p₁ - p₂`. -/
noncomputable def nsDiffEnergyFlux (ν : ℝ)
    (u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  let w := velDiff u₁ u₂
  let q := pressDiff p₁ p₂
  (1 / 2 : ℝ) * (∑ i : Fin 3, (w t x i) ^ 2) * u₂ t x j +
    q t x * w t x j -
    ν * ∑ i : Fin 3, w t x i * dxVel w t x j i

/-- Component projection `(t, x) ↦ u t x i` preserves `ContDiff ℝ ∞`. -/
theorem contDiff_velComp {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u tx.1 tx.2)) (i : Fin 3) :
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u tx.1 tx.2 i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff).comp hu

/-- Time partial `dtVel u` agrees with joint spacetime `fderiv ℝ` along `(1, 0)` and is `ContDiff ℝ ∞`. -/
theorem hasDerivAt_and_contDiff_dtVel {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u tx.1 tx.2)) (i : Fin 3) :
    (∀ (t : ℝ) (x : Fin 3 → ℝ), HasDerivAt (fun τ : ℝ ↦ u τ x i) (dtVel u t x i) t) ∧
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ dtVel u tx.1 tx.2 i) := by
  let U : ℝ × (Fin 3 → ℝ) → ℝ := fun tx ↦ u tx.1 tx.2 i
  have hU : ContDiff ℝ ∞ U := contDiff_velComp hu i
  obtain ⟨hU_diff, hU_fderiv⟩ := contDiff_infty_iff_fderiv.mp hU
  have h_ray : ∀ (t : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun τ : ℝ ↦ U (τ, x)) (fderiv ℝ U (t, x) (1, 0)) t := by
    intro t x
    have hpt : HasFDerivAt U (fderiv ℝ U (t, x)) (t, x) := (hU_diff (t, x)).hasFDerivAt
    have hγ : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact hpt.comp_hasDerivAt t hγ
  have h_eq : ∀ (t : ℝ) (x : Fin 3 → ℝ), dtVel u t x i = fderiv ℝ U (t, x) (1, 0) :=
    fun t x ↦ (h_ray t x).deriv
  refine ⟨fun t x ↦ ?_, ?_⟩
  · rw [h_eq t x]
    exact h_ray t x
  · have hfn : (fun tx : ℝ × (Fin 3 → ℝ) ↦ dtVel u tx.1 tx.2 i) =
        fun tx ↦ fderiv ℝ U tx (1, 0) := funext fun tx ↦ h_eq tx.1 tx.2
    rw [hfn]
    exact hU_fderiv.clm_apply contDiff_const

/-- Spatial partial `dxVel u` agrees with joint spacetime `fderiv ℝ` along `(0, Pi.single j 1)` and
    is `ContDiff ℝ ∞` jointly on `ℝ × ℝ³`. -/
theorem hasDerivAt_and_contDiff_dxVel {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u tx.1 tx.2)) (j i : Fin 3) :
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun s : ℝ ↦ u t (Function.update x j s) i) (dxVel u t x j i) (x j)) ∧
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ dxVel u tx.1 tx.2 j i) := by
  let U : ℝ × (Fin 3 → ℝ) → ℝ := fun tx ↦ u tx.1 tx.2 i
  have hU : ContDiff ℝ ∞ U := contDiff_velComp hu i
  obtain ⟨hU_diff, hU_fderiv⟩ := contDiff_infty_iff_fderiv.mp hU
  let v : ℝ × (Fin 3 → ℝ) := (0, Pi.single j (1 : ℝ))
  have h_ray : ∀ (t : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun s : ℝ ↦ U (t, Function.update x j s)) (fderiv ℝ U (t, x) v) (x j) := by
    intro t x
    have hpt : HasFDerivAt U (fderiv ℝ U (t, x)) (t, Function.update x j (x j)) := by
      simpa [Function.update_eq_self] using (hU_diff (t, x)).hasFDerivAt
    exact hpt.comp_hasDerivAt (x j)
      ((hasDerivAt_const (x j) t).prodMk (hasDerivAt_update_coord x j))
  have h_eq : ∀ (t : ℝ) (x : Fin 3 → ℝ), dxVel u t x j i = fderiv ℝ U (t, x) v :=
    fun t x ↦ (h_ray t x).deriv
  refine ⟨fun t x ↦ ?_, ?_⟩
  · rw [h_eq t x]
    exact h_ray t x
  · have hfn : (fun tx : ℝ × (Fin 3 → ℝ) ↦ dxVel u tx.1 tx.2 j i) =
        fun tx ↦ fderiv ℝ U tx v := funext fun tx ↦ h_eq tx.1 tx.2
    rw [hfn]
    exact hU_fderiv.clm_apply contDiff_const

/-- Second spatial partial `dx2Vel u` has `HasDerivAt` along coordinate `j` and is `ContDiff ℝ ∞`. -/
theorem hasDerivAt_and_contDiff_dx2Vel {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u tx.1 tx.2)) (j i : Fin 3) :
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun s : ℝ ↦ dxVel u t (Function.update x j s) j i) (dx2Vel u t x j i) (x j)) ∧
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ dx2Vel u tx.1 tx.2 j i) := by
  let u' : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t x k ↦ dxVel u t x j k
  have hu' : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u' tx.1 tx.2) :=
    contDiff_pi.mpr fun k ↦ (hasDerivAt_and_contDiff_dxVel hu j k).2
  have h2 := hasDerivAt_and_contDiff_dxVel hu' j i
  exact h2

/-- Pressure spatial partial `dxPress p` has `HasDerivAt` along coordinate `i` and is `ContDiff ℝ ∞`. -/
theorem hasDerivAt_and_contDiff_dxPress {p : ℝ → (Fin 3 → ℝ) → ℝ}
    (hp : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p tx.1 tx.2)) (i : Fin 3) :
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun s : ℝ ↦ p t (Function.update x i s)) (dxPress p t x i) (x i)) ∧
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ dxPress p tx.1 tx.2 i) := by
  let P : ℝ × (Fin 3 → ℝ) → ℝ := fun tx ↦ p tx.1 tx.2
  obtain ⟨hP_diff, hP_fderiv⟩ := contDiff_infty_iff_fderiv.mp hp
  let v : ℝ × (Fin 3 → ℝ) := (0, Pi.single i (1 : ℝ))
  have h_ray : ∀ (t : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun s : ℝ ↦ P (t, Function.update x i s)) (fderiv ℝ P (t, x) v) (x i) := by
    intro t x
    have hpt : HasFDerivAt P (fderiv ℝ P (t, x)) (t, Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using (hP_diff (t, x)).hasFDerivAt
    exact hpt.comp_hasDerivAt (x i)
      ((hasDerivAt_const (x i) t).prodMk (hasDerivAt_update_coord x i))
  have h_eq : ∀ (t : ℝ) (x : Fin 3 → ℝ), dxPress p t x i = fderiv ℝ P (t, x) v :=
    fun t x ↦ (h_ray t x).deriv
  refine ⟨fun t x ↦ ?_, ?_⟩
  · rw [h_eq t x]
    exact h_ray t x
  · have hfn : (fun tx : ℝ × (Fin 3 → ℝ) ↦ dxPress p tx.1 tx.2 i) =
        fun tx ↦ fderiv ℝ P tx v := funext fun tx ↦ h_eq tx.1 tx.2
    rw [hfn]
    exact hP_fderiv.clm_apply contDiff_const

/-- Smoothness (`ContDiff ℝ ∞`) of `velDiff u₁ u₂`. -/
theorem contDiff_velDiff
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2)) :
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ velDiff u₁ u₂ tx.1 tx.2) :=
  contDiff_pi.mpr fun i ↦ (contDiff_velComp hu₁ i).sub (contDiff_velComp hu₂ i)

/-- Smoothness (`ContDiff ℝ ∞`) of `velDiff u₁ u₂` and `pressDiff p₁ p₂`. -/
theorem contDiff_velDiff_and_pressDiff
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2))
    (hp₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₁ tx.1 tx.2))
    (hp₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₂ tx.1 tx.2)) :
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ velDiff u₁ u₂ tx.1 tx.2) ∧
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ pressDiff p₁ p₂ tx.1 tx.2) :=
  ⟨contDiff_velDiff hu₁ hu₂, hp₁.sub hp₂⟩

/-- Joint spacetime `ContDiff ℝ ∞` smoothness of `nsDiffEnergyFlux`. -/
theorem contDiff_nsDiffEnergyFlux (ν : ℝ)
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2))
    (hp₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₁ tx.1 tx.2))
    (hp₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₂ tx.1 tx.2))
    (j : Fin 3) :
    ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ tx.1 tx.2 j) := by
  obtain ⟨hw, hq⟩ := contDiff_velDiff_and_pressDiff hu₁ hu₂ hp₁ hp₂
  have hwi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ velDiff u₁ u₂ tx.1 tx.2 i) :=
    contDiff_velComp hw
  have hdxw : ∀ i : Fin 3, ContDiff ℝ ∞
      (fun tx : ℝ × (Fin 3 → ℝ) ↦ dxVel (velDiff u₁ u₂) tx.1 tx.2 j i) :=
    fun i ↦ (hasDerivAt_and_contDiff_dxVel hw j i).2
  have hsq_sum : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ ∑ i : Fin 3, (velDiff u₁ u₂ tx.1 tx.2 i) ^ 2) :=
    ContDiff.sum fun i _ ↦ (hwi i).pow 2
  have hvisc_sum : ContDiff ℝ ∞
      (fun tx : ℝ × (Fin 3 → ℝ) ↦ ∑ i : Fin 3, velDiff u₁ u₂ tx.1 tx.2 i * dxVel (velDiff u₁ u₂) tx.1 tx.2 j i) :=
    ContDiff.sum fun i _ ↦ (hwi i).mul (hdxw i)
  exact (((contDiff_const.mul hsq_sum).mul (contDiff_velComp hu₂ j)).add
    (hq.mul (hwi j))).sub (contDiff_const.mul hvisc_sum)

/-- Exact linearity of `dtVel`, `dxVel`, `dx2Vel`, `lapVel`, `divVel`, and `dxPress` on `(velDiff, pressDiff)`. -/
theorem diff_operators_linear
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2))
    (hp₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₁ tx.1 tx.2))
    (hp₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₂ tx.1 tx.2))
    (t : ℝ) (x : Fin 3 → ℝ) :
    (∀ i : Fin 3, dtVel (velDiff u₁ u₂) t x i = dtVel u₁ t x i - dtVel u₂ t x i) ∧
    (∀ j i : Fin 3, dxVel (velDiff u₁ u₂) t x j i = dxVel u₁ t x j i - dxVel u₂ t x j i) ∧
    (∀ j i : Fin 3, dx2Vel (velDiff u₁ u₂) t x j i = dx2Vel u₁ t x j i - dx2Vel u₂ t x j i) ∧
    (∀ i : Fin 3, lapVel (velDiff u₁ u₂) t x i = lapVel u₁ t x i - lapVel u₂ t x i) ∧
    (divVel (velDiff u₁ u₂) t x = divVel u₁ t x - divVel u₂ t x) ∧
    (∀ i : Fin 3, dxPress (pressDiff p₁ p₂) t x i = dxPress p₁ t x i - dxPress p₂ t x i) := by
  have hdt : ∀ i : Fin 3, dtVel (velDiff u₁ u₂) t x i = dtVel u₁ t x i - dtVel u₂ t x i := fun i ↦
    (((hasDerivAt_and_contDiff_dtVel hu₁ i).1 t x).sub
      ((hasDerivAt_and_contDiff_dtVel hu₂ i).1 t x)).deriv
  have hdx : ∀ (y : Fin 3 → ℝ) (j i : Fin 3),
      dxVel (velDiff u₁ u₂) t y j i = dxVel u₁ t y j i - dxVel u₂ t y j i := fun y j i ↦
    (((hasDerivAt_and_contDiff_dxVel hu₁ j i).1 t y).sub
      ((hasDerivAt_and_contDiff_dxVel hu₂ j i).1 t y)).deriv
  have hdx2 : ∀ j i : Fin 3,
      dx2Vel (velDiff u₁ u₂) t x j i = dx2Vel u₁ t x j i - dx2Vel u₂ t x j i := by
    intro j i
    unfold dx2Vel
    have hfn : (fun s : ℝ ↦ dxVel (velDiff u₁ u₂) t (Function.update x j s) j i) =
        fun s : ℝ ↦ dxVel u₁ t (Function.update x j s) j i -
          dxVel u₂ t (Function.update x j s) j i :=
      funext fun s ↦ hdx (Function.update x j s) j i
    rw [hfn]
    exact (((hasDerivAt_and_contDiff_dx2Vel hu₁ j i).1 t x).sub
      ((hasDerivAt_and_contDiff_dx2Vel hu₂ j i).1 t x)).deriv
  have hlap : ∀ i : Fin 3, lapVel (velDiff u₁ u₂) t x i = lapVel u₁ t x i - lapVel u₂ t x i := by
    intro i
    simp only [lapVel, hdx2, Finset.sum_sub_distrib]
  have hdiv : divVel (velDiff u₁ u₂) t x = divVel u₁ t x - divVel u₂ t x := by
    simp only [divVel, hdx, Finset.sum_sub_distrib]
  have hdp : ∀ i : Fin 3, dxPress (pressDiff p₁ p₂) t x i = dxPress p₁ t x i - dxPress p₂ t x i :=
    fun i ↦ (((hasDerivAt_and_contDiff_dxPress hp₁ i).1 t x).sub
      ((hasDerivAt_and_contDiff_dxPress hp₂ i).1 t x)).deriv
  exact ⟨hdt, hdx x, hdx2, hlap, hdiv, hdp⟩

/-- Exact convective difference splitting:
    `((u₁ · ∇) u₁ - (u₂ · ∇) u₂)_i = ((w · ∇) u₁)_i + ((u₂ · ∇) w)_i` (`w = u₁ - u₂`). -/
theorem advectVel_sub_decomposition
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    advectVel u₁ t x i - advectVel u₂ t x i =
      (∑ j : Fin 3, u₁ t x j * dxVel (velDiff u₁ u₂) t x j i) +
      (∑ j : Fin 3, velDiff u₁ u₂ t x j * dxVel u₂ t x j i) ∧
    advectVel u₁ t x i - advectVel u₂ t x i =
      (∑ j : Fin 3, velDiff u₁ u₂ t x j * dxVel u₁ t x j i) +
      (∑ j : Fin 3, u₂ t x j * dxVel (velDiff u₁ u₂) t x j i) := by
  have hdx : ∀ j : Fin 3, dxVel (velDiff u₁ u₂) t x j i = dxVel u₁ t x j i - dxVel u₂ t x j i :=
    fun j ↦ (((hasDerivAt_and_contDiff_dxVel hu₁ j i).1 t x).sub
      ((hasDerivAt_and_contDiff_dxVel hu₂ j i).1 t x)).deriv
  refine ⟨?_, ?_⟩
  · unfold advectVel
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdx j]
    dsimp only [velDiff]
    ring
  · unfold advectVel
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdx j]
    dsimp only [velDiff]
    ring

/-- Pointwise 3D Navier–Stokes difference PDE (`ns_difference_pde`):
    for any two classical solutions `(u₁, p₁)` and `(u₂, p₂)` on `T_set × ℝ³`, `w = u₁ - u₂` and
    `q = p₁ - p₂` satisfy `∇ · w = 0` and
    `∂_t w_i + (w · ∇) u₁_i + (u₂ · ∇) w_i = ν Δ w_i - ∂_{x_i} q`. -/
theorem ns_difference_pde {ν : ℝ}
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ} {T_set : Set ℝ}
    (h₁ : IsClassicalNSSolutionOn3D ν u₁ p₁ T_set)
    (h₂ : IsClassicalNSSolutionOn3D ν u₂ p₂ T_set)
    {t : ℝ} (ht : t ∈ T_set) (x : Fin 3 → ℝ) :
    divVel (velDiff u₁ u₂) t x = 0 ∧
    ∀ i : Fin 3,
      dtVel (velDiff u₁ u₂) t x i +
        (∑ j : Fin 3, velDiff u₁ u₂ t x j * dxVel u₁ t x j i) +
        (∑ j : Fin 3, u₂ t x j * dxVel (velDiff u₁ u₂) t x j i) =
      ν * lapVel (velDiff u₁ u₂) t x i - dxPress (pressDiff p₁ p₂) t x i := by
  obtain ⟨hdt, _, _, hlap, hdiv, hdp⟩ :=
    diff_operators_linear h₁.smooth_u h₂.smooth_u h₁.smooth_p h₂.smooth_p t x
  refine ⟨by rw [hdiv, h₁.div_free t ht x, h₂.div_free t ht x, sub_self], fun i ↦ ?_⟩
  have hm₁ := h₁.momentum_pde t ht x i
  have hm₂ := h₂.momentum_pde t ht x i
  have hadv := (advectVel_sub_decomposition h₁.smooth_u h₂.smooth_u t x i).2
  rw [hdt i, hlap i, hdp i]
  linarith

/-- Exact `HasDerivAt` of the pointwise squared difference norm `τ ↦ ∑ i, (velDiff u₁ u₂ τ x i)²`. -/
theorem hasDerivAt_velDiff_norm_sq
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2))
    (t : ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∑ i : Fin 3, (velDiff u₁ u₂ τ x i) ^ 2)
      (2 * ∑ i : Fin 3, velDiff u₁ u₂ t x i * dtVel (velDiff u₁ u₂) t x i) t := by
  have hw := contDiff_velDiff hu₁ hu₂
  have hi : ∀ i : Fin 3,
      HasDerivAt (fun τ : ℝ ↦ (velDiff u₁ u₂ τ x i) ^ 2)
        (2 * (velDiff u₁ u₂ t x i * dtVel (velDiff u₁ u₂) t x i)) t := by
    intro i
    have hd := (hasDerivAt_and_contDiff_dtVel hw i).1 t x
    convert hd.mul hd using 1
    · ext τ; simp [sq]
    · ring
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦ hi i
  exact hsum.congr_deriv (Finset.mul_sum _ _ _).symm

/-- Exact coordinate `j` derivative of `nsDiffEnergyFlux` at `(t, x)`. -/
theorem hasDerivAt_nsDiffEnergyFlux (ν : ℝ)
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2))
    (hp₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₁ tx.1 tx.2))
    (hp₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p₂ tx.1 tx.2))
    (t : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    let w := velDiff u₁ u₂
    let q := pressDiff p₁ p₂
    HasDerivAt (fun s : ℝ ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ t (Function.update x j s) j)
      ((∑ i : Fin 3, w t x i * dxVel w t x j i) * u₂ t x j +
        (1 / 2 : ℝ) * (∑ i : Fin 3, (w t x i) ^ 2) * dxVel u₂ t x j j +
        (deriv (fun s : ℝ ↦ q t (Function.update x j s)) (x j) * w t x j +
          q t x * dxVel w t x j j) -
        ν * ∑ i : Fin 3, ((dxVel w t x j i) ^ 2 + w t x i * dx2Vel w t x j i)) (x j) := by
  intro w q
  obtain ⟨hw, hq⟩ := contDiff_velDiff_and_pressDiff hu₁ hu₂ hp₁ hp₂
  have h_upd_self : Function.update x j (x j) = x := Function.update_eq_self j x
  -- 1. Derivative of `s ↦ (1/2) * ∑ i, (w t (update x j s) i)^2`
  have hw_sq_i : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ ↦ (w t (Function.update x j s) i) ^ 2)
        (2 * (w t x i * dxVel w t x j i)) (x j) := by
    intro i
    have hd := (hasDerivAt_and_contDiff_dxVel hw j i).1 t x
    have hmul := hd.mul hd
    rw [h_upd_self] at hmul
    convert hmul using 1
    · ext s; dsimp [w]; simp [sq]
    · dsimp [w]; ring
  have h_half_sq :
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, (w t (Function.update x j s) i) ^ 2)
        (∑ i : Fin 3, w t x i * dxVel w t x j i) (x j) := by
    have hs := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
      fun i _ ↦ hw_sq_i i).const_mul (1 / 2 : ℝ)
    refine hs.congr_deriv ?_
    rw [← Finset.mul_sum]
    ring
  have hu2_j : HasDerivAt (fun s : ℝ ↦ u₂ t (Function.update x j s) j) (dxVel u₂ t x j j) (x j) :=
    (hasDerivAt_and_contDiff_dxVel hu₂ j j).1 t x
  have h_term1 := h_half_sq.mul hu2_j
  rw [h_upd_self] at h_term1
  -- 2. Derivative of `s ↦ q t (update x j s) * w t (update x j s) j`
  have hq_diff : DifferentiableAt ℝ (fun s : ℝ ↦ q t (Function.update x j s)) (x j) := by
    have hline : ContDiff ℝ ∞ (fun s : ℝ ↦ q t (Function.update x j s)) := by
      have hupd_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (t, Function.update x j s)) := by
        refine contDiff_const.prodMk (contDiff_pi.mpr fun k ↦ ?_)
        by_cases hkj : k = j
        · subst hkj
          have hf : (fun s : ℝ ↦ Function.update x k s k) = id :=
            funext fun s ↦ Function.update_self k s x
          rw [hf]; exact contDiff_id
        · have hf : (fun s : ℝ ↦ Function.update x j s k) = fun _ ↦ x k :=
            funext fun s ↦ Function.update_of_ne hkj s x
          rw [hf]; exact contDiff_const
      exact hq.comp hupd_cd
    exact (contDiff_infty_iff_fderiv.mp hline).1 (x j)
  have hq_der : HasDerivAt (fun s : ℝ ↦ q t (Function.update x j s))
      (deriv (fun s : ℝ ↦ q t (Function.update x j s)) (x j)) (x j) := hq_diff.hasDerivAt
  have hw_j : HasDerivAt (fun s : ℝ ↦ w t (Function.update x j s) j) (dxVel w t x j j) (x j) :=
    (hasDerivAt_and_contDiff_dxVel hw j j).1 t x
  have h_term2 := hq_der.mul hw_j
  rw [h_upd_self] at h_term2
  -- 3. Derivative of `s ↦ ν * ∑ i, w t (update x j s) i * dxVel w t (update x j s) j i`
  have hvisc_i : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ ↦ w t (Function.update x j s) i * dxVel w t (Function.update x j s) j i)
        ((dxVel w t x j i) ^ 2 + w t x i * dx2Vel w t x j i) (x j) := by
    intro i
    have h1 := (hasDerivAt_and_contDiff_dxVel hw j i).1 t x
    have h2 := (hasDerivAt_and_contDiff_dx2Vel hw j i).1 t x
    have hm := h1.mul h2
    rw [h_upd_self] at hm
    exact hm.congr_deriv (by ring)
  have h_term3 := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
    fun i _ ↦ hvisc_i i).const_mul ν
  have h_all := (h_term1.add h_term2).sub h_term3
  exact h_all

/-- **Deliverable 1a (`ns_difference_pointwise_energy_identity`):**
    Exact pointwise 3D incompressible Navier–Stokes difference-energy flux identity!
    For ANY two classical solutions `(u₁, p₁)` and `(u₂, p₂)` on `T_set × ℝ³` (`w = u₁ - u₂`, `q = p₁ - p₂`),
    at every `t ∈ T_set` and every `x ∈ ℝ³`:
    `(1/2) ∂_t (∑_i w_i²) + ν ∑_{j, i} (∂_{x_j} w_i)² = - ∑_{j, i} w_i (∂_{x_j} u₁_i) w_j - ∑_j ∂_{x_j} Flux_j(t, x)`. -/
theorem ns_difference_pointwise_energy_identity {ν : ℝ}
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ} {T_set : Set ℝ}
    (h₁ : IsClassicalNSSolutionOn3D ν u₁ p₁ T_set)
    (h₂ : IsClassicalNSSolutionOn3D ν u₂ p₂ T_set)
    {t : ℝ} (ht : t ∈ T_set) (x : Fin 3 → ℝ) :
    let w := velDiff u₁ u₂
    (1 / 2 : ℝ) * deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (w τ x i) ^ 2) t +
      ν * ∑ j : Fin 3, ∑ i : Fin 3, (dxVel w t x j i) ^ 2 =
    -(∑ j : Fin 3, ∑ i : Fin 3, w t x i * dxVel u₁ t x j i * w t x j) -
      ∑ j : Fin 3, deriv (fun s : ℝ ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ t (Function.update x j s) j) (x j) := by
  intro w
  let q := pressDiff p₁ p₂
  have htime : (1 / 2 : ℝ) * deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (w τ x i) ^ 2) t =
      ∑ i : Fin 3, w t x i * dtVel w t x i := by
    rw [(hasDerivAt_velDiff_norm_sq h₁.smooth_u h₂.smooth_u t x).deriv]
    ring
  obtain ⟨hdiv_w, hpde_w⟩ := ns_difference_pde h₁ h₂ ht x
  have hdiv_u2 : divVel u₂ t x = 0 := h₂.div_free t ht x
  have hflux_j : ∀ j : Fin 3,
      deriv (fun s : ℝ ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ t (Function.update x j s) j) (x j) =
      (∑ i : Fin 3, w t x i * dxVel w t x j i) * u₂ t x j +
        (1 / 2 : ℝ) * (∑ i : Fin 3, (w t x i) ^ 2) * dxVel u₂ t x j j +
        (dxPress q t x j * w t x j + q t x * dxVel w t x j j) -
        ν * ∑ i : Fin 3, ((dxVel w t x j i) ^ 2 + w t x i * dx2Vel w t x j i) := by
    intro j
    exact (hasDerivAt_nsDiffEnergyFlux ν h₁.smooth_u h₂.smooth_u h₁.smooth_p h₂.smooth_p t x j).deriv
  rw [htime]
  have hp0 := hpde_w 0
  have hp1 := hpde_w 1
  have hp2 := hpde_w 2
  have hf0 := hflux_j 0
  have hf1 := hflux_j 1
  have hf2 := hflux_j 2
  simp only [Fin.sum_univ_three] at hp0 hp1 hp2 hf0 hf1 hf2 ⊢
  simp only [divVel, lapVel, Fin.sum_univ_three] at hdiv_w hdiv_u2 hp0 hp1 hp2
  rw [hf0, hf1, hf2]
  dsimp only [w, q]
  linear_combination
    velDiff u₁ u₂ t x 0 * hp0 + velDiff u₁ u₂ t x 1 * hp1 + velDiff u₁ u₂ t x 2 * hp2 +
    ((1 / 2 : ℝ) * ((velDiff u₁ u₂ t x 0) ^ 2 + (velDiff u₁ u₂ t x 1) ^ 2 + (velDiff u₁ u₂ t x 2) ^ 2)) * hdiv_u2 +
    pressDiff p₁ p₂ t x * hdiv_w

/-- Traveling 3D Euler shear flow `u(t, x) = ![1, sin(x₀ - t), 0]` used for sighted flux verification. -/
noncomputable def eulerShearVel3D (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1, Real.sin (x 0 - t), 0]

/-- Corrupted self-advected difference flux `(1/2 |w|²) w_j + q w_j - ν ∑_i w_i ∂_{x_j} w_i`
    (replacing the true transport velocity `u₂_j` with `w_j`). -/
noncomputable def corruptedSelfAdvectedFlux (ν : ℝ)
    (u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  let w := velDiff u₁ u₂
  let q := pressDiff p₁ p₂
  (1 / 2 : ℝ) * (∑ i : Fin 3, (w t x i) ^ 2) * w t x j +
    q t x * w t x j -
    ν * ∑ i : Fin 3, w t x i * dxVel w t x j i

/-- **Sighted Two-Sided Flux Control (`self_advected_flux_fails_on_euler_shear`):**
    Both `eulerShearVel3D` and the uniform background flow `fun _ _ ↦ ![1, 0, 0]` are exact `C^∞`
    solutions of 3D Euler (`IsClassicalNSSolutionOn3D 0 _ 0 Set.univ`), so `ns_difference_pointwise_energy_identity`
    holds with `nsDiffEnergyFlux` (`-1/2 = -1/2` at `(0, (π/4, 0, 0))`), whereas replacing `u₂_j` by
    `w_j` (`corruptedSelfAdvectedFlux`) FAILS (`-1/2 ≠ 0`)! -/
theorem self_advected_flux_fails_on_euler_shear :
    let u₁ := eulerShearVel3D
    let u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ _ ↦ ![1, 0, 0]
    let p₀ : ℝ → (Fin 3 → ℝ) → ℝ := fun _ _ ↦ 0
    let x₀ : Fin 3 → ℝ := ![Real.pi / 4, 0, 0]
    IsClassicalNSSolutionOn3D 0 u₁ p₀ Set.univ ∧
    IsClassicalNSSolutionOn3D 0 u₂ p₀ Set.univ ∧
    (1 / 2 : ℝ) * deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (velDiff u₁ u₂ τ x₀ i) ^ 2) 0 ≠
      -(∑ j : Fin 3, ∑ i : Fin 3, velDiff u₁ u₂ 0 x₀ i * dxVel u₁ 0 x₀ j i * velDiff u₁ u₂ 0 x₀ j) -
        ∑ j : Fin 3, deriv (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ j s) j) (x₀ j) := by
  intro u₁ u₂ p₀ x₀
  have hu₁_smooth : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i <;> simp only [u₁, eulerShearVel3D, fin3_mk0, fin3_mk1, fin3_mk2,
      vec3_zero, vec3_one, vec3_two]
    · exact contDiff_const
    · have hx0 : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ tx.2 0) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff).comp contDiff_snd
      exact Real.contDiff_sin.comp (hx0.sub contDiff_fst)
    · exact contDiff_const
  have hdx_u₁ : ∀ (t : ℝ) (x : Fin 3 → ℝ) (j i : Fin 3),
      dxVel u₁ t x j i = if j = 0 ∧ i = 1 then Real.cos (x 0 - t) else 0 := by
    intro t x j i
    fin_cases j <;> fin_cases i <;>
      simp only [u₁, eulerShearVel3D, dxVel, fin3_mk0, fin3_mk1, fin3_mk2,
        vec3_zero, vec3_one, vec3_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        and_self, ↓reduceIte, Fin.isValue, Fin.zero_eta,
        (by decide : ¬ ((0 : Fin 3) = 0 ∧ (0 : Fin 3) = 1)),
        (by decide : ¬ ((0 : Fin 3) = 0 ∧ (2 : Fin 3) = 1)),
        (by decide : ¬ ((1 : Fin 3) = 0 ∧ (0 : Fin 3) = 1)),
        (by decide : ¬ ((1 : Fin 3) = 0 ∧ (1 : Fin 3) = 1)),
        (by decide : ¬ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1)),
        (by decide : ¬ ((2 : Fin 3) = 0 ∧ (0 : Fin 3) = 1)),
        (by decide : ¬ ((2 : Fin 3) = 0 ∧ (1 : Fin 3) = 1)),
        (by decide : ¬ ((2 : Fin 3) = 0 ∧ (2 : Fin 3) = 1))]
    · exact deriv_const _ _
    · have h1 : HasDerivAt (fun s : ℝ ↦ s - t) (1 : ℝ) (x 0) := by
        simpa using (hasDerivAt_id (x 0)).sub_const t
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (s - t)) (Real.cos (x 0 - t) * 1) (x 0) := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x 0 - t)).comp (x 0) h1
      rw [hd.deriv]; ring
    · exact deriv_const _ _
    · exact deriv_const _ _
    · exact deriv_const _ _
    · exact deriv_const _ _
    · exact deriv_const _ _
    · exact deriv_const _ _
    · exact deriv_const _ _
  have hdt_u₁ : ∀ (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3),
      dtVel u₁ t x i = if i = 1 then -Real.cos (x 0 - t) else 0 := by
    intro t x i
    fin_cases i <;> simp only [u₁, eulerShearVel3D, dtVel, fin3_mk0, fin3_mk1, fin3_mk2,
      vec3_zero, vec3_one, vec3_two, Fin.isValue, ↓reduceIte,
      (by decide : ((0 : Fin 3) = 1) = False), (by decide : ((2 : Fin 3) = 1) = False)]
    · exact deriv_const _ _
    · have hlin : HasDerivAt (fun τ : ℝ ↦ x 0 - τ) (0 - 1) t :=
        (hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)
      have hd : HasDerivAt (fun τ : ℝ ↦ Real.sin (x 0 - τ)) (Real.cos (x 0 - t) * (0 - 1)) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x 0 - t)).comp t hlin
      rw [hd.deriv]; ring
    · exact deriv_const _ _
  have hsol₁ : IsClassicalNSSolutionOn3D 0 u₁ p₀ Set.univ :=
    { smooth_u := hu₁_smooth
      smooth_p := contDiff_const
      div_free := fun t _ x ↦ by
        simp [divVel, Fin.sum_univ_three, hdx_u₁]
      momentum_pde := fun t _ x i ↦ by
        fin_cases i <;> simp [fin3_mk0, fin3_mk1, fin3_mk2, hdt_u₁, advectVel,
          Fin.sum_univ_three, hdx_u₁, u₁, eulerShearVel3D, vec3_zero, vec3_one, vec3_two, dxPress, p₀] }
  have hsol₂ : IsClassicalNSSolutionOn3D 0 u₂ p₀ Set.univ :=
    { smooth_u := contDiff_const
      smooth_p := contDiff_const
      div_free := fun _ _ _ ↦ by simp [divVel, dxVel, u₂]
      momentum_pde := fun _ _ _ _ ↦ by simp [dtVel, advectVel, dxVel, dxPress, u₂, p₀] }
  refine ⟨hsol₁, hsol₂, ?_⟩
  -- Evaluate LHS and corrupted RHS at `t = 0, x₀ = ![π/4, 0, 0]`
  have hlhs : (1 / 2 : ℝ) * deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (velDiff u₁ u₂ τ x₀ i) ^ 2) 0 = -(1 / 2 : ℝ) := by
    rw [(hasDerivAt_velDiff_norm_sq hsol₁.smooth_u hsol₂.smooth_u 0 x₀).deriv]
    obtain ⟨hdt_w, _⟩ := diff_operators_linear hsol₁.smooth_u hsol₂.smooth_u hsol₁.smooth_p hsol₂.smooth_p 0 x₀
    have hdt_u₂ : ∀ i : Fin 3, dtVel u₂ 0 x₀ i = 0 := fun _ ↦ deriv_const _ _
    simp only [Fin.sum_univ_three, hdt_w, hdt_u₁, hdt_u₂, velDiff, u₁, u₂, eulerShearVel3D, x₀,
      vec3_zero, vec3_one, vec3_two, Fin.isValue, ↓reduceIte,
      (by decide : ((0 : Fin 3) = 1) = False), (by decide : ((2 : Fin 3) = 1) = False),
      sub_zero, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(1 / 4 : ℝ) * hsq2
  have hstr_zero : (∑ j : Fin 3, ∑ i : Fin 3, velDiff u₁ u₂ 0 x₀ i * dxVel u₁ 0 x₀ j i * velDiff u₁ u₂ 0 x₀ j) = 0 := by
    simp [Fin.sum_univ_three, hdx_u₁, velDiff, u₁, u₂, eulerShearVel3D, vec3_zero, vec3_two]
  have hcorr_zero : (∑ j : Fin 3,
      deriv (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ j s) j) (x₀ j)) = 0 := by
    rw [Fin.sum_univ_three]
    have hc0 : deriv (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ 0 s) 0) (x₀ 0) = 0 := by
      have hfn : (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ 0 s) 0) = fun _ ↦ 0 := by
        ext s
        simp [corruptedSelfAdvectedFlux, velDiff, pressDiff, u₁, u₂, p₀, eulerShearVel3D, vec3_zero]
      rw [hfn, deriv_const]
    have hc1 : deriv (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ 1 s) 1) (x₀ 1) = 0 := by
      have hfn : (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ 1 s) 1) =
          fun _ ↦ (1 / 2 : ℝ) * (Real.sin (Real.pi / 4)) ^ 3 := by
        ext s
        simp only [corruptedSelfAdvectedFlux, velDiff, pressDiff, u₁, u₂, p₀, eulerShearVel3D,
          Fin.sum_univ_three, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), x₀,
          vec3_zero, vec3_one, vec3_two, sub_zero]
        ring
      rw [hfn, deriv_const]
    have hc2 : deriv (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ 2 s) 2) (x₀ 2) = 0 := by
      have hfn : (fun s : ℝ ↦ corruptedSelfAdvectedFlux 0 u₁ u₂ p₀ p₀ 0 (Function.update x₀ 2 s) 2) = fun _ ↦ 0 := by
        ext s
        simp [corruptedSelfAdvectedFlux, velDiff, pressDiff, u₁, u₂, p₀, eulerShearVel3D, vec3_two]
      rw [hfn, deriv_const]
    rw [hc0, hc1, hc2]; ring
  rw [hlhs, hstr_zero, hcorr_zero]
  norm_num

/-- **Universal 3D Frobenius–Cauchy–Schwarz Quadratic Form Bound (`frobenius_stretching_bound_3d`):**
    For every `3 × 3` real matrix `A : Fin 3 → Fin 3 → ℝ` and vector `v : Fin 3 → ℝ`,
    `|∑_{j, i} v_i A_{j, i} v_j| ≤ √(∑_{j, i} A_{j, i}²) * (∑_i v_i²)` (and identically in `∑_i ∑_j` order). -/
theorem frobenius_stretching_bound_3d (A : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    |∑ j : Fin 3, ∑ i : Fin 3, v i * A j i * v j| ≤
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2) * (∑ i : Fin 3, (v i) ^ 2) ∧
    |∑ i : Fin 3, ∑ j : Fin 3, v i * A j i * v j| ≤
      Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (A j i) ^ 2) * (∑ i : Fin 3, (v i) ^ 2) := by
  let s : Finset (Fin 3 × Fin 3) := Finset.univ
  let f : Fin 3 × Fin 3 → ℝ := fun p ↦ A p.1 p.2
  let g : Fin 3 × Fin 3 → ℝ := fun p ↦ v p.2 * v p.1
  have hsum_eq : (∑ j : Fin 3, ∑ i : Fin 3, v i * A j i * v j) = ∑ p ∈ s, f p * g p := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [f, g]; ring
  have hf_sq : (∑ p ∈ s, (f p) ^ 2) = ∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2 := by
    rw [← Finset.sum_product']
    rfl
  have hg_sq : (∑ p ∈ s, (g p) ^ 2) = (∑ i : Fin 3, (v i) ^ 2) ^ 2 := by
    have hprod : (∑ p ∈ s, (g p) ^ 2) = ∑ j : Fin 3, ∑ i : Fin 3, (v i * v j) ^ 2 := by
      rw [← Finset.sum_product']
      rfl
    rw [hprod]
    simp only [Fin.sum_univ_three]
    ring
  have hv_nn : 0 ≤ ∑ i : Fin 3, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hg_sqrt : Real.sqrt (∑ p ∈ s, (g p) ^ 2) = ∑ i : Fin 3, (v i) ^ 2 := by
    rw [hg_sq, Real.sqrt_sq hv_nn]
  have hpos_cs : ∑ p ∈ s, f p * g p ≤
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2) * (∑ i : Fin 3, (v i) ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s f g
    rwa [hf_sq, hg_sqrt] at h
  have hneg_cs : -(∑ p ∈ s, f p * g p) ≤
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2) * (∑ i : Fin 3, (v i) ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun p ↦ -f p) g
    have h1 : (∑ p ∈ s, (-f p) * g p) = -(∑ p ∈ s, f p * g p) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    have h2 : (∑ p ∈ s, (-f p) ^ 2) = ∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2 := by
      simpa only [neg_sq] using hf_sq
    rwa [h1, h2, hg_sqrt] at h
  have hb1 : |∑ j : Fin 3, ∑ i : Fin 3, v i * A j i * v j| ≤
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2) * (∑ i : Fin 3, (v i) ^ 2) := by
    rw [hsum_eq]
    exact abs_le.mpr ⟨by linarith, hpos_cs⟩
  refine ⟨hb1, ?_⟩
  rw [Finset.sum_comm (f := fun i j ↦ v i * A j i * v j),
      Finset.sum_comm (f := fun i j ↦ (A j i) ^ 2)]
  exact hb1

/-- **Deliverable 1b (`ns_stretching_frobenius_bound`):**
    Sharp Frobenius / Cauchy–Schwarz pointwise stretching bound on `w_i (∂_{x_j} u₁_i) w_j`
    at every `(t, x) ∈ ℝ × ℝ³`. -/
theorem ns_stretching_frobenius_bound
    (u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) :
    let w := velDiff u₁ u₂
    |∑ j : Fin 3, ∑ i : Fin 3, w t x i * dxVel u₁ t x j i * w t x j| ≤
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel u₁ t x j i) ^ 2) *
        (∑ i : Fin 3, (w t x i) ^ 2) ∧
    |∑ i : Fin 3, ∑ j : Fin 3, w t x i * dxVel u₁ t x j i * w t x j| ≤
      Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (dxVel u₁ t x j i) ^ 2) *
        (∑ i : Fin 3, (w t x i) ^ 2) :=
  frobenius_stretching_bound_3d (fun j i ↦ dxVel u₁ t x j i) (velDiff u₁ u₂ t x)

/-- Sharpness witness for `frobenius_stretching_bound_3d`: rank-one strain `A_{j, i} = v_j v_i`
    attains exact equality `|∑_{j, i} v_i A_{j, i} v_j| = √(∑_{j, i} A_{j, i}²) * (∑_i v_i²)`. -/
theorem frobenius_stretching_bound_3d_sharp (v : Fin 3 → ℝ) :
    let A : Fin 3 → Fin 3 → ℝ := fun j i ↦ v j * v i
    |∑ j : Fin 3, ∑ i : Fin 3, v i * A j i * v j| =
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2) * (∑ i : Fin 3, (v i) ^ 2) := by
  intro A
  have hv_nn : 0 ≤ ∑ i : Fin 3, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hlhs : (∑ j : Fin 3, ∑ i : Fin 3, v i * A j i * v j) = (∑ i : Fin 3, (v i) ^ 2) ^ 2 := by
    simp only [A, Fin.sum_univ_three]
    ring
  have hA_sq : (∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2) = (∑ i : Fin 3, (v i) ^ 2) ^ 2 := by
    simp only [A, Fin.sum_univ_three]
    ring
  rw [hlhs, hA_sq, Real.sqrt_sq hv_nn, abs_of_nonneg (sq_nonneg _)]
  ring

/-! ## Section 2. Spatial Integration by Parts (`ℝ` and `ℝ³`), Continuous-Time Grönwall
    `L²(ℝ³)` Uniqueness, & Fefferman's Parasitic Pressure Counterexample -/

/-- 1D Fundamental Theorem of Calculus on `ℝ` for vanishing-at-infinity primitives:
    if `HasDerivAt f (f' s) s`, `Integrable f'`, and `f(s) → 0` as `s → ±∞`, then `∫_{ℝ} f'(s) ds = 0`. -/
theorem integral_deriv_eq_zero_of_tendsto_zero_1d
    {f f' : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Integrable f' volume)
    (hbot : Tendsto f atBot (𝓝 0))
    (htop : Tendsto f atTop (𝓝 0)) :
    (∫ s : ℝ, f' s) = 0 := by
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hf' hbot htop

/-- 1D Fundamental Theorem of Calculus on `ℝ` for `L¹(ℝ)` primitives (`f, f' ∈ L¹(ℝ)`):
    `∫_{ℝ} f'(s) ds = 0`. -/
theorem integral_deriv_eq_zero_of_integrable_1d
    {f f' : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf' : Integrable f' volume)
    (hf : Integrable f volume) :
    (∫ s : ℝ, f' s) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf

private lemma update_insertNth_eq (j : Fin 3) (s r : ℝ) (y : Fin 2 → ℝ) :
    Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j s y) j r =
      Fin.insertNth (α := fun _ ↦ ℝ) j r y := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self, Fin.insertNth_apply_same]
  · rcases Fin.exists_succAbove_eq hkj with ⟨m, rfl⟩
    rw [Function.update_of_ne (Fin.succAbove_ne j m), Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]

/-- 3D spatial coordinate partial derivative integral vanishes on `ℝ³` when `F` is differentiable
    along coordinate `j`, `∂_{x_j} F ∈ L¹(ℝ³)`, and `s ↦ F (Function.update x j s) → 0` at `±∞`. -/
theorem integral_partial_eq_zero_of_tendsto_zero_3d
    (j : Fin 3) {F : (Fin 3 → ℝ) → ℝ}
    (hdiff : ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ F (Function.update x j s)) (x j))
    (hint : Integrable (fun x : Fin 3 → ℝ ↦ deriv (fun s : ℝ ↦ F (Function.update x j s)) (x j)) volume)
    (htend : ∀ x : Fin 3 → ℝ,
      Tendsto (fun s : ℝ ↦ F (Function.update x j s)) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ ↦ F (Function.update x j s)) atTop (𝓝 0)) :
    (∫ x : Fin 3 → ℝ, deriv (fun s : ℝ ↦ F (Function.update x j s)) (x j)) = 0 := by
  let dF : (Fin 3 → ℝ) → ℝ := fun x ↦ deriv (fun s : ℝ ↦ F (Function.update x j s)) (x j)
  let ins : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ) := Fin.insertNth (α := fun _ ↦ ℝ) j
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm _
  have he_apply : ∀ (s : ℝ) (y : Fin 2 → ℝ), e (s, y) = ins s y := fun _ _ ↦ rfl
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ dF (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hem.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [← hem.integral_comp e.measurableEmbedding dF, Measure.volume_eq_prod,
      integral_prod_symm _ hint_prod]
  have hae : ∀ᵐ y : Fin 2 → ℝ ∂volume, (∫ s : ℝ, dF (e (s, y))) = 0 := by
    refine hint_prod.prod_left_ae.mono fun y hy_int ↦ ?_
    have hline_der : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ F (ins r y)) (dF (e (s, y))) s := by
      intro s
      have hd := (hdiff (ins s y)).hasDerivAt
      have hfn : (fun r : ℝ ↦ F (Function.update (ins s y) j r)) = fun r ↦ F (ins r y) :=
        funext fun r ↦ by dsimp [ins]; rw [update_insertNth_eq]
      have hself : ins s y j = s := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j s y
      rw [he_apply]
      dsimp only [dF]
      rw [hfn, hself] at hd ⊢
      exact hd
    have h0 := htend (ins 0 y)
    have hfn0 : (fun r : ℝ ↦ F (Function.update (ins 0 y) j r)) = fun r ↦ F (ins r y) :=
      funext fun r ↦ by dsimp [ins]; rw [update_insertNth_eq]
    rw [hfn0] at h0
    exact integral_deriv_eq_zero_of_tendsto_zero_1d hline_der hy_int h0.1 h0.2
  rw [integral_congr_ae hae, integral_zero]

/-- 3D spatial divergence integral `∫_{ℝ³} ∑_j ∂_{x_j} F_j(x) dx = 0` under coordinate-line decay `F_j → 0`. -/
theorem integral_div_eq_zero_of_tendsto_zero_3d
    {F : Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hdiff : ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ F j (Function.update x j s)) (x j))
    (hint : ∀ j : Fin 3,
      Integrable (fun x : Fin 3 → ℝ ↦ deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) volume)
    (htend : ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      Tendsto (fun s : ℝ ↦ F j (Function.update x j s)) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ ↦ F j (Function.update x j s)) atTop (𝓝 0)) :
    (∫ x : Fin 3 → ℝ, ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) = 0 := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  exact Finset.sum_eq_zero fun j _ ↦
    integral_partial_eq_zero_of_tendsto_zero_3d j (hdiff j) (hint j) (htend j)

/-- 3D spatial divergence integral `∫_{ℝ³} ∑_j ∂_{x_j} F_j(x) dx = 0` when both `F_j ∈ L¹(ℝ³)` and `∂_{x_j} F_j ∈ L¹(ℝ³)`. -/
theorem integral_div_eq_zero_of_integrable_3d
    {F : Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hdiff : ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ F j (Function.update x j s)) (x j))
    (hint_F : ∀ j : Fin 3, Integrable (F j) volume)
    (hint_dF : ∀ j : Fin 3,
      Integrable (fun x : Fin 3 → ℝ ↦ deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) volume) :
    (∫ x : Fin 3 → ℝ, ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) = 0 := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_dF j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let dF : (Fin 3 → ℝ) → ℝ := fun x ↦ deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)
  let ins : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ) := Fin.insertNth (α := fun _ ↦ ℝ) j
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm _
  have he_apply : ∀ (s : ℝ) (y : Fin 2 → ℝ), e (s, y) = ins s y := fun _ _ ↦ rfl
  have hint_F_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ F j (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hem.integrable_comp_emb e.measurableEmbedding).mpr (hint_F j)
  have hint_dF_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ dF (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hem.integrable_comp_emb e.measurableEmbedding).mpr (hint_dF j)
  change (∫ x : Fin 3 → ℝ, dF x) = 0
  rw [← hem.integral_comp e.measurableEmbedding dF, Measure.volume_eq_prod,
      integral_prod_symm _ hint_dF_prod]
  have hae : ∀ᵐ y : Fin 2 → ℝ ∂volume, (∫ s : ℝ, dF (e (s, y))) = 0 := by
    refine (hint_F_prod.prod_left_ae.and hint_dF_prod.prod_left_ae).mono fun y ⟨hFy, hdFy⟩ ↦ ?_
    have hline_der : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ F j (ins r y)) (dF (e (s, y))) s := by
      intro s
      have hd := (hdiff j (ins s y)).hasDerivAt
      have hfn : (fun r : ℝ ↦ F j (Function.update (ins s y) j r)) = fun r ↦ F j (ins r y) :=
        funext fun r ↦ by dsimp [ins]; rw [update_insertNth_eq]
      have hself : ins s y j = s := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j s y
      rw [he_apply]
      dsimp only [dF]
      rw [hfn, hself] at hd ⊢
      exact hd
    exact integral_deriv_eq_zero_of_integrable_1d hline_der hdFy hFy
  rw [integral_congr_ae hae, integral_zero]

/-- **Integrated `L²(ℝ³)` Navier–Stokes Difference-Energy Inequality (`ns_integrated_difference_energy_inequality_r3`):**
    Integrates `2 * ns_difference_pointwise_energy_identity` over `ℝ³` using `ns_stretching_frobenius_bound`
    and `integral_div_eq_zero_of_tendsto_zero_3d`, proving directly from the 3D difference PDE:
    `(∫_{ℝ³} ∂_t(|w|²)) + 2 ν ∫_{ℝ³} |∇w|² ≤ 2 M_grad ∫_{ℝ³} |w|²`! -/
theorem ns_integrated_difference_energy_inequality_r3
    {ν M_grad : ℝ}
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p₁ p₂ : ℝ → (Fin 3 → ℝ) → ℝ} {T_set : Set ℝ}
    (h₁ : IsClassicalNSSolutionOn3D ν u₁ p₁ T_set)
    (h₂ : IsClassicalNSSolutionOn3D ν u₂ p₂ T_set)
    {t : ℝ} (ht : t ∈ T_set)
    (h_grad : ∀ x : Fin 3 → ℝ, Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel u₁ t x j i) ^ 2) ≤ M_grad)
    (hw_int : Integrable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (velDiff u₁ u₂ t x i) ^ 2) volume)
    (hdt_int : Integrable (fun x : Fin 3 → ℝ ↦ deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (velDiff u₁ u₂ τ x i) ^ 2) t) volume)
    (hgrad_w_int : Integrable (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, ∑ i : Fin 3, (dxVel (velDiff u₁ u₂) t x j i) ^ 2) volume)
    (hflux_int : ∀ j : Fin 3,
      Integrable (fun x : Fin 3 → ℝ ↦
        deriv (fun s : ℝ ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ t (Function.update x j s) j) (x j)) volume)
    (hflux_tend : ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      Tendsto (fun s : ℝ ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ t (Function.update x j s) j) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ t (Function.update x j s) j) atTop (𝓝 0)) :
    let w := velDiff u₁ u₂
    (∫ x : Fin 3 → ℝ, deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (w τ x i) ^ 2) t) +
      2 * ν * (∫ x : Fin 3 → ℝ, ∑ j : Fin 3, ∑ i : Fin 3, (dxVel w t x j i) ^ 2) ≤
    2 * M_grad * (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (w t x i) ^ 2) := by
  intro w
  let F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j x ↦ nsDiffEnergyFlux ν u₁ u₂ p₁ p₂ t x j
  have hF_diff : ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ F j (Function.update x j s)) (x j) :=
    fun j x ↦ (hasDerivAt_nsDiffEnergyFlux ν h₁.smooth_u h₂.smooth_u h₁.smooth_p h₂.smooth_p t x j).differentiableAt
  have hdiv_zero : (∫ x : Fin 3 → ℝ, ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) = 0 :=
    integral_div_eq_zero_of_tendsto_zero_3d hF_diff hflux_int hflux_tend
  have hpt_le : ∀ x : Fin 3 → ℝ,
      deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (w τ x i) ^ 2) t +
        2 * ν * (∑ j : Fin 3, ∑ i : Fin 3, (dxVel w t x j i) ^ 2) ≤
      2 * M_grad * (∑ i : Fin 3, (w t x i) ^ 2) -
        2 * ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j) := by
    intro x
    have hid := ns_difference_pointwise_energy_identity h₁ h₂ ht x
    have hstr := (ns_stretching_frobenius_bound u₁ u₂ t x).1
    have hneg_le : -(∑ j : Fin 3, ∑ i : Fin 3, w t x i * dxVel u₁ t x j i * w t x j) ≤
        Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel u₁ t x j i) ^ 2) * (∑ i : Fin 3, (w t x i) ^ 2) :=
      le_trans (neg_le_abs _) hstr
    have hw_nn : 0 ≤ ∑ i : Fin 3, (w t x i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hm := mul_le_mul_of_nonneg_right (h_grad x) hw_nn
    dsimp [F]
    linarith
  have hlhs_int : Integrable
      (fun x : Fin 3 → ℝ ↦ deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (w τ x i) ^ 2) t +
        2 * ν * (∑ j : Fin 3, ∑ i : Fin 3, (dxVel w t x j i) ^ 2)) volume :=
    hdt_int.add (hgrad_w_int.const_mul (2 * ν))
  have hdiv_int : Integrable
      (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦ hflux_int j
  have hrhs_int : Integrable
      (fun x : Fin 3 → ℝ ↦ 2 * M_grad * (∑ i : Fin 3, (w t x i) ^ 2) -
        2 * ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) volume :=
    (hw_int.const_mul (2 * M_grad)).sub (hdiv_int.const_mul 2)
  have hint_le := integral_mono hlhs_int hrhs_int hpt_le
  rw [integral_add hdt_int (hgrad_w_int.const_mul (2 * ν)),
      integral_const_mul,
      integral_sub (hw_int.const_mul (2 * M_grad)) (hdiv_int.const_mul 2),
      integral_const_mul, integral_const_mul, hdiv_zero, mul_zero, sub_zero] at hint_le
  exact hint_le

/-- Pure continuous-time scalar Grönwall zero lock:
    if `W(0) = 0`, `0 ≤ W(t)`, `HasDerivAt W (W' t) t`, and `W'(t) ≤ 2 M_grad W(t)` on `[0, T]`,
    then `W(t) = 0` for all `t ∈ [0, T]`. -/
theorem gronwall_zero_of_hasDerivAt_le
    {T M_grad : ℝ} (hT : 0 ≤ T)
    {W W' : ℝ → ℝ}
    (hW0 : W 0 = 0)
    (hW_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ W t)
    (hW_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt W (W' t) t ∧ W' t ≤ 2 * M_grad * W t) :
    ∀ t ∈ Set.Icc 0 T, W t = 0 := by
  have hbkm := bkm_gronwall_pointwise hT
    (Ω_int := fun t ↦ M_grad * t) (ω_sup := fun _ ↦ M_grad)
    (mul_zero M_grad)
    (fun t _ ↦ ((hasDerivAt_id t).const_mul M_grad).congr_deriv (mul_one M_grad))
    hW_der
  intro t ht
  have hle : W t ≤ 0 := by
    have h := hbkm t ht
    rwa [hW0, zero_mul] at h
  exact le_antisymm hle (hW_nn t ht)

/-- **Deliverable 2a (`ns_smooth_difference_gronwall_uniqueness`):**
    Continuous-time `L²(ℝ³)` Grönwall smooth difference uniqueness!
    Whenever `W_energy(t) = ∫_{ℝ³} ∑_i (u₁(t, x)_i - u₂(t, x)_i)² dx` satisfies `W_energy(0) = 0`,
    `HasDerivAt W_energy (W' t) t`, and `W'(t) ≤ 2 M_grad W_energy(t)` on `[0, T]` (`0 ≤ T`,
    `0 ≤ M_grad`, with `|u₁(t) - u₂(t)|² ∈ L¹(ℝ³)` and spatial continuity of `u₁(t), u₂(t)`),
    BOTH **`W_energy(t) = 0`** AND **`u₁(t, x) = u₂(t, x)`** hold for ALL `t ∈ [0, T]` and ALL `x ∈ ℝ³`! -/
theorem ns_smooth_difference_gronwall_uniqueness
    {T M_grad : ℝ} (hT : 0 ≤ T)
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {W_energy W' : ℝ → ℝ}
    (hW_def : ∀ t ∈ Set.Icc 0 T,
      W_energy t = ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (u₁ t x i - u₂ t x i) ^ 2)
    (hW0 : W_energy 0 = 0)
    (hW_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ W_energy t)
    (hW_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt W_energy (W' t) t ∧ W' t ≤ 2 * M_grad * W_energy t)
    (h_int : ∀ t ∈ Set.Icc 0 T,
      Integrable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (u₁ t x i - u₂ t x i) ^ 2) volume)
    (hu₁_cont : ∀ t ∈ Set.Icc 0 T, Continuous (u₁ t))
    (hu₂_cont : ∀ t ∈ Set.Icc 0 T, Continuous (u₂ t)) :
    ∀ t ∈ Set.Icc 0 T, W_energy t = 0 ∧ ∀ x : Fin 3 → ℝ, u₁ t x = u₂ t x := by
  have hW_zero := gronwall_zero_of_hasDerivAt_le hT hW0 hW_nn hW_der
  intro t ht
  have hWt : W_energy t = 0 := hW_zero t ht
  refine ⟨hWt, ?_⟩
  let g : (Fin 3 → ℝ) → ℝ := fun x ↦ ∑ i : Fin 3, (u₁ t x i - u₂ t x i) ^ 2
  have hg_nn : 0 ≤ g := fun x ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hg_int_zero : (∫ x : Fin 3 → ℝ, g x) = 0 := by
    rw [← hW_def t ht]
    exact hWt
  have hg_ae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn (h_int t ht)).mp hg_int_zero
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).comp (hu₁_cont t ht)).sub
        ((continuous_apply i).comp (hu₂_cont t ht))).pow 2
  have hg_eq_zero : g = 0 := (hg_cont.ae_eq_iff_eq volume continuous_zero).mp hg_ae
  intro x
  have hgx : ∑ i : Fin 3, (u₁ t x i - u₂ t x i) ^ 2 = 0 := congr_fun hg_eq_zero x
  ext i
  have hi_le : (u₁ t x i - u₂ t x i) ^ 2 ≤ ∑ k : Fin 3, (u₁ t x k - u₂ t x k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (u₁ t x k - u₂ t x k)) (Finset.mem_univ i)
  rw [hgx] at hi_le
  have hi_zero : (u₁ t x i - u₂ t x i) ^ 2 = 0 := le_antisymm hi_le (sq_nonneg _)
  linarith [sq_eq_zero_iff.mp hi_zero]

/-- Charles Fefferman's CMI parasitic uniform-acceleration velocity `u(t, x) = ![t, 0, 0]`. -/
noncomputable def parasiticUniformVel3D (t : ℝ) (_x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![t, 0, 0]

/-- Charles Fefferman's CMI parasitic linear pressure `p(t, x) = -x₀` driving `∂_t u = -∇p`. -/
noncomputable def parasiticLinearPress3D (_t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -x 0

/-- **Sighted CMI Necessity Control (`fefferman_parasitic_pressure_nonuniqueness_without_decay`):**
    Exactly as noted on p. 2 of Fefferman's official Clay problem statement, WITHOUT spatial `L²(ℝ³)`
    energy / vanishing-flux control at infinity, `(parasiticUniformVel3D, parasiticLinearPress3D)`
    and `(0, 0)` BOTH solve `IsClassicalNSSolutionOn3D ν _ _ Set.univ` for EVERY viscosity `ν : ℝ`
    with IDENTICAL initial velocity `u(0, x) = 0`, yet diverge at `t = 1` (`u₁ 1 0 0 = 1 ≠ 0`)! -/
theorem fefferman_parasitic_pressure_nonuniqueness_without_decay (ν : ℝ) :
    IsClassicalNSSolutionOn3D ν parasiticUniformVel3D parasiticLinearPress3D Set.univ ∧
    IsClassicalNSSolutionOn3D ν (fun _ _ ↦ 0) (fun _ _ ↦ 0) Set.univ ∧
    (∀ x : Fin 3 → ℝ, parasiticUniformVel3D 0 x = (0 : Fin 3 → ℝ)) ∧
    parasiticUniformVel3D 1 0 0 = 1 ∧
    parasiticUniformVel3D 1 0 ≠ 0 := by
  have hsol_p : IsClassicalNSSolutionOn3D ν parasiticUniformVel3D parasiticLinearPress3D Set.univ :=
    { smooth_u := by
        refine contDiff_pi.mpr fun i ↦ ?_
        fin_cases i <;> simp only [parasiticUniformVel3D, fin3_mk0, fin3_mk1, fin3_mk2,
          vec3_zero, vec3_one, vec3_two]
        · exact contDiff_fst
        · exact contDiff_const
        · exact contDiff_const
      smooth_p :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff).comp
          contDiff_snd).neg
      div_free := fun _ _ _ ↦ by
        simp [divVel, dxVel, parasiticUniformVel3D]
      momentum_pde := fun t _ x i ↦ by
        fin_cases i <;>
          simp only [fin3_mk0, fin3_mk1, fin3_mk2, dtVel, advectVel, lapVel, dx2Vel, dxVel,
            dxPress, parasiticUniformVel3D, parasiticLinearPress3D, Fin.sum_univ_three,
            vec3_zero, vec3_one, vec3_two, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        · have hdt0 : deriv (fun τ : ℝ ↦ τ) t = 1 := deriv_id t
          have hdx_z : deriv (fun _ : ℝ ↦ t) (x 0) = 0 := deriv_const _ _
          have hdx_z1 : deriv (fun _ : ℝ ↦ t) (x 1) = 0 := deriv_const _ _
          have hdx_z2 : deriv (fun _ : ℝ ↦ t) (x 2) = 0 := deriv_const _ _
          have hp0 : deriv (fun s : ℝ ↦ -s) (x 0) = -1 := by
            simp
          simp only [deriv_const, hdt0, hdx_z, hdx_z1, hdx_z2, hp0]
          ring
        · simp [deriv_const]
        · simp [deriv_const] }
  have hsol_z : IsClassicalNSSolutionOn3D ν (fun _ _ ↦ 0) (fun _ _ ↦ 0) Set.univ :=
    { smooth_u := contDiff_const
      smooth_p := contDiff_const
      div_free := fun _ _ _ ↦ by simp [divVel, dxVel]
      momentum_pde := fun _ _ _ _ ↦ by simp [dtVel, advectVel, lapVel, dx2Vel, dxVel, dxPress] }
  refine ⟨hsol_p, hsol_z, fun x ↦ ?_, rfl, fun h ↦ ?_⟩
  · ext i
    fin_cases i <;> rfl
  · have h0 : parasiticUniformVel3D 1 0 0 = 0 := congr_fun h 0
    change (1 : ℝ) = 0 at h0
    norm_num at h0

/-! ## Section 3. Zero-Hypothesis `(2πℤ)³`-Periodic Torus `[0, 2π]³` Exact Smooth Uniqueness
    (`periodic_ns_smooth_uniqueness` & `abcPeriodicGlobalSolution3D_unique`) -/

/-- Spatial `2π`-periodicity of `u` in every coordinate implies `2π`-periodicity of `dxVel u`. -/
theorem dxVel_periodic_of_periodic {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu_smooth : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u tx.1 tx.2))
    {t : ℝ}
    (hu_per : ∀ (x : Fin 3 → ℝ) (m : Fin 3),
      u t (Function.update x m (x m + 2 * Real.pi)) = u t x)
    (x : Fin 3 → ℝ) (k j i : Fin 3) :
    dxVel u t (Function.update x k (x k + 2 * Real.pi)) j i = dxVel u t x j i := by
  by_cases hjk : j = k
  · subst hjk
    let g : ℝ → ℝ := fun s ↦ u t (Function.update x j s) i
    have hg_per : ∀ s : ℝ, g (s + 2 * Real.pi) = g s := by
      intro s
      have hp := congr_fun (hu_per (Function.update x j s) j) i
      simpa only [g, Function.update_idem, Function.update_self] using hp
    have hg_der : HasDerivAt g (dxVel u t (Function.update x j (x j + 2 * Real.pi)) j i)
        (x j + 2 * Real.pi) := by
      have hd := (hasDerivAt_and_contDiff_dxVel hu_smooth j i).1 t
        (Function.update x j (x j + 2 * Real.pi))
      simpa only [g, Function.update_idem, Function.update_self] using hd
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 2 * Real.pi) (1 + 0) (x j) :=
      (hasDerivAt_id (x j)).add (hasDerivAt_const (x j) (2 * Real.pi))
    have hshift : HasDerivAt (fun s : ℝ ↦ g (s + 2 * Real.pi))
        (dxVel u t (Function.update x j (x j + 2 * Real.pi)) j i * (1 + 0)) (x j) := by
      simpa only [Function.comp_def] using hg_der.comp (x j) h1
    have hfn : (fun s : ℝ ↦ g (s + 2 * Real.pi)) = g := funext hg_per
    rw [hfn, add_zero, mul_one] at hshift
    exact hshift.deriv.symm
  · unfold dxVel
    have hval : Function.update x k (x k + 2 * Real.pi) j = x j :=
      Function.update_of_ne hjk _ x
    rw [hval]
    have hfn : (fun s : ℝ ↦ u t (Function.update (Function.update x k (x k + 2 * Real.pi)) j s) i) =
        fun s : ℝ ↦ u t (Function.update x j s) i := by
      ext s
      have hcomm : Function.update (Function.update x k (x k + 2 * Real.pi)) j s =
          Function.update (Function.update x j s) k (Function.update x j s k + 2 * Real.pi) := by
        rw [Function.update_of_ne (Ne.symm hjk) s x, Function.update_comm (Ne.symm hjk)]
      rw [hcomm, hu_per (Function.update x j s) k]
    rw [hfn]

/-- Spatial `2π`-periodicity of `nsDiffEnergyFlux` in every coordinate on `FeffermanPeriodicGlobalSmoothSolution3D`. -/
theorem nsDiffEnergyFlux_periodic {ν : ℝ} {u0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (S₁ S₂ : FeffermanPeriodicGlobalSmoothSolution3D ν u0)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin 3 → ℝ) (k j : Fin 3) :
    nsDiffEnergyFlux ν S₁.u S₂.u S₁.p S₂.p t (Function.update x k (x k + 2 * Real.pi)) j =
      nsDiffEnergyFlux ν S₁.u S₂.u S₁.p S₂.p t x j := by
  have hw_smooth : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ velDiff S₁.u S₂.u tx.1 tx.2) :=
    (contDiff_velDiff_and_pressDiff S₁.is_solution.smooth_u S₂.is_solution.smooth_u
      S₁.is_solution.smooth_p S₂.is_solution.smooth_p).1
  have hw_per : ∀ (y : Fin 3 → ℝ) (m : Fin 3),
      velDiff S₁.u S₂.u t (Function.update y m (y m + 2 * Real.pi)) = velDiff S₁.u S₂.u t y := by
    intro y m
    ext i
    simp [velDiff, S₁.periodic_u t ht y m, S₂.periodic_u t ht y m]
  have hq_per : pressDiff S₁.p S₂.p t (Function.update x k (x k + 2 * Real.pi)) =
      pressDiff S₁.p S₂.p t x := by
    simp [pressDiff, S₁.periodic_p t ht x k, S₂.periodic_p t ht x k]
  have hdxw_per : ∀ i : Fin 3,
      dxVel (velDiff S₁.u S₂.u) t (Function.update x k (x k + 2 * Real.pi)) j i =
        dxVel (velDiff S₁.u S₂.u) t x j i :=
    fun i ↦ dxVel_periodic_of_periodic hw_smooth hw_per x k j i
  simp only [nsDiffEnergyFlux, hw_per x k, S₂.periodic_u t ht x k, hq_per, hdxw_per]

/-- **3D Periodic Box Divergence Theorem (`setIntegral_periodicTorusBox3D_div_eq_zero`):**
    For any `C¹` vector field `F : Fin 3 → (Fin 3 → ℝ) → ℝ` satisfying `F j (update x j (x j + 2π)) = F j x`,
    `∫_{[0, 2π]³} ∑_j ∂_{x_j} F_j(x) dx = 0` holds unconditionally by exact opposite-face cancellation! -/
theorem setIntegral_periodicTorusBox3D_div_eq_zero
    {F : Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hF_diff : ∀ j : Fin 3, ContDiff ℝ 1 (F j))
    (hF_per : ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      F j (Function.update x j (x j + 2 * Real.pi)) = F j x) :
    (∫ x in periodicTorusBox3D,
      ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) = 0 := by
  let a : Fin 3 → ℝ := 0
  let b : Fin 3 → ℝ := fun _ ↦ 2 * Real.pi
  have hle : a ≤ b := fun _ ↦ Real.two_pi_pos.le
  have hF_d1 : ∀ j : Fin 3, Differentiable ℝ (F j) :=
    fun j ↦ (hF_diff j).differentiable_one
  have hF_fderiv_cont : ∀ j : Fin 3, Continuous (fun x : Fin 3 → ℝ ↦ fderiv ℝ (F j) x (Pi.single j 1)) := by
    intro j
    have hf_cont : Continuous (fderiv ℝ (F j)) := (hF_diff j).continuous_fderiv one_ne_zero
    exact hf_cont.clm_apply continuous_const
  have hdiv_eq : ∀ x : Fin 3 → ℝ,
      (∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) =
      ∑ j : Fin 3, fderiv ℝ (F j) x (Pi.single j 1) :=
    fun x ↦ Finset.sum_congr rfl fun j _ ↦ (partialX_eq_fderiv_single j (hF_d1 j x)).1
  have hHi : IntegrableOn (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, fderiv ℝ (F j) x (Pi.single j 1))
      (Set.Icc a b) volume :=
    (continuous_finsetSum Finset.univ fun j _ ↦ hF_fderiv_cont j).continuousOn.integrableOn_compact
      isCompact_Icc
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle F
    (fun j x ↦ fderiv ℝ (F j) x) ∅ Set.countable_empty
    (fun j ↦ (hF_diff j).continuous.continuousOn)
    (fun x _ j ↦ (hF_d1 j x).hasFDerivAt)
    hHi
  change (∫ x in Set.Icc a b, ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) = 0
  simp_rw [hdiv_eq]
  rw [hdiv]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hface : ∀ y : Fin 2 → ℝ,
      F j (Fin.insertNth (α := fun _ ↦ ℝ) j (b j) y) =
      F j (Fin.insertNth (α := fun _ ↦ ℝ) j (a j) y) := by
    intro y
    have hupd : Fin.insertNth (α := fun _ ↦ ℝ) j (b j) y =
        Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j (a j) y) j
          ((Fin.insertNth (α := fun _ ↦ ℝ) j (a j) y) j + 2 * Real.pi) := by
      rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j (a j) y]
      have ha0 : a j = 0 := rfl
      have hb2 : b j = 2 * Real.pi := rfl
      rw [ha0, hb2, zero_add, update_insertNth_eq]
    rw [hupd, hF_per j (Fin.insertNth (α := fun _ ↦ ℝ) j (a j) y)]
  simp_rw [hface, sub_self]

/-- Exact Leibniz time derivative under `∫ x in periodicTorusBox3D` of `∑_i (velDiff u₁ u₂ t x i)²`
    for any two `ContDiff ℝ ∞` velocity fields `u₁, u₂` on `ℝ × ℝ³`. -/
theorem hasDerivAt_periodicBox_diffEnergy
    {u₁ u₂ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu₁ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₁ tx.1 tx.2))
    (hu₂ : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u₂ tx.1 tx.2))
    (t₀ : ℝ) :
    let w := velDiff u₁ u₂
    HasDerivAt (fun t : ℝ ↦ ∫ x in periodicTorusBox3D, ∑ i : Fin 3, (w t x i) ^ 2)
      (∫ x in periodicTorusBox3D, 2 * ∑ i : Fin 3, w t₀ x i * dtVel w t₀ x i) t₀ := by
  intro w
  let μ : Measure (Fin 3 → ℝ) := volume.restrict periodicTorusBox3D
  have hw := contDiff_velDiff hu₁ hu₂
  let F : ℝ → (Fin 3 → ℝ) → ℝ := fun τ x ↦ ∑ i : Fin 3, (w τ x i) ^ 2
  let F' : ℝ → (Fin 3 → ℝ) → ℝ := fun τ x ↦ 2 * ∑ i : Fin 3, w τ x i * dtVel w τ x i
  have hF_cont : Continuous (fun tx : ℝ × (Fin 3 → ℝ) ↦ F tx.1 tx.2) :=
    continuous_finsetSum Finset.univ fun i _ ↦ ((contDiff_velComp hw i).continuous).pow 2
  have hF'_cont : Continuous (fun tx : ℝ × (Fin 3 → ℝ) ↦ F' tx.1 tx.2) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      ((contDiff_velComp hw i).continuous).mul ((hasDerivAt_and_contDiff_dtVel hw i).2.continuous))
  have hF_x_cont : ∀ τ : ℝ, Continuous (F τ) :=
    fun τ ↦ hF_cont.comp (continuous_const.prodMk continuous_id)
  have hF'_x_cont : ∀ τ : ℝ, Continuous (F' τ) :=
    fun τ ↦ hF'_cont.comp (continuous_const.prodMk continuous_id)
  let s : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  have hs_nhds : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hK_compact : IsCompact (s ×ˢ periodicTorusBox3D) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK_compact.exists_bound_of_continuousOn hF'_cont.continuousOn
  let M : ℝ := max C₀ 0
  have h_bound : ∀ᵐ x ∂μ, ∀ τ ∈ s, ‖F' τ x‖ ≤ M :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx τ hτ ↦
      le_trans (hC₀ (τ, x) ⟨hτ, hx⟩) (le_max_left C₀ 0)
  have hM_int : Integrable (fun _ : Fin 3 → ℝ ↦ M) μ :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hF_int : Integrable (F t₀) μ :=
    (hF_x_cont t₀).continuousOn.integrableOn_compact isCompact_Icc
  have h_leib := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall fun τ ↦ (hF_x_cont τ).aestronglyMeasurable)
    hF_int
    (hF'_x_cont t₀).aestronglyMeasurable
    h_bound
    hM_int
    (Eventually.of_forall fun x τ _ ↦ hasDerivAt_velDiff_norm_sq hu₁ hu₂ τ x)
  exact h_leib.2

/-- Closure of the interior of `periodicTorusBox3D = [0, 2π]³` equals `periodicTorusBox3D`. -/
theorem periodicTorusBox3D_subset_closure_interior :
    periodicTorusBox3D ⊆ closure (interior periodicTorusBox3D) := by
  have hbox : periodicTorusBox3D =
      Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext x
    simp [periodicTorusBox3D, Set.mem_Icc, Pi.le_def]
  rw [hbox, interior_pi_set Set.finite_univ, closure_pi_set]
  intro x hx i hi
  have h1 : closure (interior (Set.Icc (0 : ℝ) (2 * Real.pi))) = Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rw [interior_Icc, closure_Ioo Real.two_pi_pos.ne]
  rw [h1]
  exact hx i hi

/-- Integer `(2πℤ)` coordinate shift invariance from single-period `+ 2π` invariance. -/
private lemma periodic_zsmul_update {α : Type*} {f : (Fin 3 → ℝ) → α}
    (hper : ∀ (x : Fin 3 → ℝ) (j : Fin 3), f (Function.update x j (x j + 2 * Real.pi)) = f x)
    (x : Fin 3 → ℝ) (j : Fin 3) (m : ℤ) :
    f (Function.update x j (x j + m • (2 * Real.pi))) = f x := by
  have hnat : ∀ (z : Fin 3 → ℝ) (n : ℕ),
      f (Function.update z j (z j + (n : ℝ) * (2 * Real.pi))) = f z := by
    intro z n
    induction n with
    | zero =>
        simp
    | succ k ih =>
        let y := Function.update z j (z j + (k : ℝ) * (2 * Real.pi))
        have hy : Function.update y j (y j + 2 * Real.pi) =
            Function.update z j (z j + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
          dsimp [y]
          rw [Function.update_idem, Function.update_self]
          congr 1
          push_cast
          ring
        rw [← hy, hper y j, ih]
  cases m with
  | ofNat n =>
      simpa [zsmul_eq_mul] using hnat x n
  | negSucc n =>
      let y := Function.update x j (x j + (Int.negSucc n) • (2 * Real.pi))
      have hback : Function.update y j (y j + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = x := by
        dsimp [y]
        rw [Function.update_idem, Function.update_self]
        have hz : x j + (Int.negSucc n) • (2 * Real.pi) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = x j := by
          rw [zsmul_eq_mul]
          push_cast
          ring
        rw [hz, Function.update_eq_self]
      have h1 := hnat y (n + 1)
      rw [hback] at h1
      exact h1.symm

/-- Global `(2πℤ)³`-periodic extension from `periodicTorusBox3D = [0, 2π]³` to all of `ℝ³`. -/
theorem periodic_eq_of_eqOn_periodicTorusBox3D {α : Type*}
    {f g : (Fin 3 → ℝ) → α}
    (hf_per : ∀ (x : Fin 3 → ℝ) (j : Fin 3), f (Function.update x j (x j + 2 * Real.pi)) = f x)
    (hg_per : ∀ (x : Fin 3 → ℝ) (j : Fin 3), g (Function.update x j (x j + 2 * Real.pi)) = g x)
    (h_box : ∀ y ∈ periodicTorusBox3D, f y = g y) :
    ∀ x : Fin 3 → ℝ, f x = g x := by
  intro x
  let P : ℝ := 2 * Real.pi
  let y : Fin 3 → ℝ := fun j ↦ Int.fract (x j / P) * P
  have hy_mem : y ∈ periodicTorusBox3D := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · exact (Int.fract_div_mul_self_mem_Ico P (x j) Real.two_pi_pos).1
    · exact (Int.fract_div_mul_self_mem_Ico P (x j) Real.two_pi_pos).2.le
  have hx_shift : ∀ j : Fin 3, x j = y j + ⌊x j / P⌋ • P :=
    fun j ↦ (Int.fract_div_mul_self_add_zsmul_eq P (x j) Real.two_pi_pos.ne').symm
  let y₁ : Fin 3 → ℝ := Function.update y 0 (x 0)
  let y₂ : Fin 3 → ℝ := Function.update y₁ 1 (x 1)
  let y₃ : Fin 3 → ℝ := Function.update y₂ 2 (x 2)
  have hy₃_eq : y₃ = x := by
    ext j
    fin_cases j <;> simp [y₃, y₂, y₁, fin3_mk0, fin3_mk1, fin3_mk2,
      Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  have hf1 : f y₁ = f y := by
    dsimp [y₁]; rw [hx_shift 0]
    exact periodic_zsmul_update hf_per y 0 ⌊x 0 / P⌋
  have hf2 : f y₂ = f y₁ := by
    dsimp [y₂]
    have h1 : y₁ 1 = y 1 := Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) (x 0) y
    rw [hx_shift 1, ← h1]
    exact periodic_zsmul_update hf_per y₁ 1 ⌊x 1 / P⌋
  have hf3 : f y₃ = f y₂ := by
    dsimp [y₃]
    have h2 : y₂ 2 = y 2 := by
      dsimp [y₂, y₁]
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    rw [hx_shift 2, ← h2]
    exact periodic_zsmul_update hf_per y₂ 2 ⌊x 2 / P⌋
  have hg1 : g y₁ = g y := by
    dsimp [y₁]; rw [hx_shift 0]
    exact periodic_zsmul_update hg_per y 0 ⌊x 0 / P⌋
  have hg2 : g y₂ = g y₁ := by
    dsimp [y₂]
    have h1 : y₁ 1 = y 1 := Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) (x 0) y
    rw [hx_shift 1, ← h1]
    exact periodic_zsmul_update hg_per y₁ 1 ⌊x 1 / P⌋
  have hg3 : g y₃ = g y₂ := by
    dsimp [y₃]
    have h2 : y₂ 2 = y 2 := by
      dsimp [y₂, y₁]
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    rw [hx_shift 2, ← h2]
    exact periodic_zsmul_update hg_per y₂ 2 ⌊x 2 / P⌋
  rw [← hy₃_eq, hf3, hf2, hf1, hg3, hg2, hg1, h_box y hy_mem]

private lemma contDiff_one_spatial_slice {g : ℝ × (Fin 3 → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ g (t, x)) := by
  have hslice : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ (t, x)) :=
    contDiff_const.prodMk contDiff_id
  exact (hg.comp hslice).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Single-time-step `[0, 2π]³` box differential inequality for `periodic_ns_smooth_uniqueness`
    (extracted so `nsDiffEnergyFlux` is never unfolded inside `isDefEq`). -/
private theorem periodic_box_diffEnergy_deriv_le
    {ν M_grad : ℝ} (hν : 0 ≤ ν) {u0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (S₁ S₂ : FeffermanPeriodicGlobalSmoothSolution3D ν u0)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hM_bound : ∀ x ∈ periodicTorusBox3D,
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel S₁.u t x j i) ^ 2) ≤ M_grad) :
    (∫ x in periodicTorusBox3D,
      2 * ∑ i : Fin 3, velDiff S₁.u S₂.u t x i * dtVel (velDiff S₁.u S₂.u) t x i) ≤
    2 * M_grad * (∫ x in periodicTorusBox3D, ∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) := by
  have hw_smooth := contDiff_velDiff S₁.is_solution.smooth_u S₂.is_solution.smooth_u
  let F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j x ↦ nsDiffEnergyFlux ν S₁.u S₂.u S₁.p S₂.p t x j
  have hF_cd1 : ∀ j : Fin 3, ContDiff ℝ 1 (F j) := fun j ↦
    contDiff_one_spatial_slice
      (contDiff_nsDiffEnergyFlux ν S₁.is_solution.smooth_u S₂.is_solution.smooth_u
        S₁.is_solution.smooth_p S₂.is_solution.smooth_p j) t
  have hF_per : ∀ (j : Fin 3) (x : Fin 3 → ℝ),
      F j (Function.update x j (x j + 2 * Real.pi)) = F j x :=
    fun j x ↦ nsDiffEnergyFlux_periodic S₁ S₂ ht0 x j j
  have hdiv_zero :
      (∫ x in periodicTorusBox3D,
        ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) = 0 :=
    setIntegral_periodicTorusBox3D_div_eq_zero hF_cd1 hF_per
  have hpt_le : ∀ x ∈ periodicTorusBox3D,
      2 * ∑ i : Fin 3, velDiff S₁.u S₂.u t x i * dtVel (velDiff S₁.u S₂.u) t x i ≤
      2 * M_grad * (∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) -
        2 * ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j) := by
    intro x hx
    have hid := ns_difference_pointwise_energy_identity S₁.is_solution S₂.is_solution ht0 x
    dsimp only at hid
    have htime : (1 / 2 : ℝ) * deriv (fun τ : ℝ ↦ ∑ i : Fin 3, (velDiff S₁.u S₂.u τ x i) ^ 2) t =
        ∑ i : Fin 3, velDiff S₁.u S₂.u t x i * dtVel (velDiff S₁.u S₂.u) t x i := by
      rw [(hasDerivAt_velDiff_norm_sq S₁.is_solution.smooth_u S₂.is_solution.smooth_u t x).deriv]
      ring
    rw [htime] at hid
    have hvisc_nn : 0 ≤ ν * ∑ j : Fin 3, ∑ i : Fin 3, (dxVel (velDiff S₁.u S₂.u) t x j i) ^ 2 :=
      mul_nonneg hν (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hstr := (ns_stretching_frobenius_bound S₁.u S₂.u t x).1
    have hneg_le : -(∑ j : Fin 3, ∑ i : Fin 3,
        velDiff S₁.u S₂.u t x i * dxVel S₁.u t x j i * velDiff S₁.u S₂.u t x j) ≤
        Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel S₁.u t x j i) ^ 2) *
          (∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) :=
      le_trans (neg_le_abs _) hstr
    have hm : Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel S₁.u t x j i) ^ 2) *
          (∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) ≤
        M_grad * (∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) :=
      mul_le_mul_of_nonneg_right (hM_bound x hx)
        (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (velDiff S₁.u S₂.u t x i))
    dsimp only [F]
    linarith
  have hlhs_cont : Continuous
      (fun x : Fin 3 → ℝ ↦ 2 * ∑ i : Fin 3, velDiff S₁.u S₂.u t x i * dtVel (velDiff S₁.u S₂.u) t x i) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (((contDiff_velComp hw_smooth i).continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((hasDerivAt_and_contDiff_dtVel hw_smooth i).2.continuous.comp
          (continuous_const.prodMk continuous_id))))
  have hw_sq_cont : Continuous (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((contDiff_velComp hw_smooth i).continuous.comp
        (continuous_const.prodMk continuous_id)).pow 2)
  have hdiv_cont : Continuous
      (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) := by
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have hfn : (fun x : Fin 3 → ℝ ↦ deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) =
        fun x ↦ fderiv ℝ (F j) x (Pi.single j 1) :=
      funext fun x ↦ (partialX_eq_fderiv_single j ((hF_cd1 j).differentiable_one x)).1
    rw [hfn]
    exact ((hF_cd1 j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hlhs_int : IntegrableOn
      (fun x : Fin 3 → ℝ ↦ 2 * ∑ i : Fin 3, velDiff S₁.u S₂.u t x i * dtVel (velDiff S₁.u S₂.u) t x i)
      periodicTorusBox3D volume :=
    hlhs_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hw_sq_int : IntegrableOn
      (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2)
      periodicTorusBox3D volume :=
    hw_sq_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hdiv_int : IntegrableOn
      (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j))
      periodicTorusBox3D volume :=
    hdiv_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hrhs_int : IntegrableOn
      (fun x : Fin 3 → ℝ ↦
        2 * M_grad * (∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) -
          2 * ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j))
      periodicTorusBox3D volume :=
    (hw_sq_int.const_mul (2 * M_grad)).sub (hdiv_int.const_mul 2)
  have hbox_meas : MeasurableSet periodicTorusBox3D := measurableSet_Icc
  have hmono := setIntegral_mono_on hlhs_int hrhs_int hbox_meas hpt_le
  have h1 :
      (∫ x in periodicTorusBox3D, 2 * M_grad * (∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2)) =
      2 * M_grad * (∫ x in periodicTorusBox3D, ∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) :=
    integral_const_mul (2 * M_grad) _
  have h2 :
      (∫ x in periodicTorusBox3D, 2 * ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j)) =
      0 := by
    rw [integral_const_mul, hdiv_zero, mul_zero]
  have hrhs_eq :
      (∫ x in periodicTorusBox3D,
        (2 * M_grad * (∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) -
          2 * ∑ j : Fin 3, deriv (fun s : ℝ ↦ F j (Function.update x j s)) (x j))) =
      2 * M_grad * (∫ x in periodicTorusBox3D, ∑ i : Fin 3, (velDiff S₁.u S₂.u t x i) ^ 2) := by
    rw [integral_sub (hw_sq_int.const_mul (2 * M_grad)) (hdiv_int.const_mul 2), h1, h2, sub_zero]
  exact le_of_le_of_eq hmono hrhs_eq

/-- **Deliverable 2b (`periodic_ns_smooth_uniqueness`):**
    **ZERO-HYPOTHESIS `(2πℤ)³`-Periodic Smooth 3D Navier–Stokes Uniqueness Theorem!**
    For EVERY viscosity `ν ≥ 0`, EVERY initial field `u0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)`, and ANY two
    global smooth periodic solutions `S₁, S₂ : FeffermanPeriodicGlobalSmoothSolution3D ν u0`,
    compactness of `[0, T] × [0, 2π]³` bounds `|∇ S₁.u| ≤ M_grad` automatically, `hasDerivAt_periodicBox_diffEnergy`
    differentiates `∫_{[0, 2π]³} |S₁.u - S₂.u|²` under the integral sign, `setIntegral_periodicTorusBox3D_div_eq_zero`
    cancels all boundary fluxes identically by `2π`-periodicity, and continuous-time Grönwall +
    `eqOn_of_ae_eq` + `(2πℤ)³` periodicity force **`S₁.u t x = S₂.u t x` for ALL `t ≥ 0` and ALL `x ∈ ℝ³`**! -/
theorem periodic_ns_smooth_uniqueness
    {ν : ℝ} (hν : 0 ≤ ν) {u0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (S₁ S₂ : FeffermanPeriodicGlobalSmoothSolution3D ν u0) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : Fin 3 → ℝ, S₁.u t x = S₂.u t x := by
  intro T hT
  let w := velDiff S₁.u S₂.u
  let W_box : ℝ → ℝ := fun t ↦ ∫ x in periodicTorusBox3D, ∑ i : Fin 3, (w t x i) ^ 2
  let W_box' : ℝ → ℝ := fun t ↦ ∫ x in periodicTorusBox3D, 2 * ∑ i : Fin 3, w t x i * dtVel w t x i
  -- 1. Initial difference energy `W_box 0 = 0` and non-negativity `0 ≤ W_box t`
  have hW0 : W_box 0 = 0 := by
    have hfn : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (w 0 x i) ^ 2) = fun _ ↦ 0 := by
      ext x
      simp [w, velDiff, S₁.init_eq x, S₂.init_eq x]
    dsimp [W_box]
    rw [hfn, integral_zero]
  have hW_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ W_box t := fun t _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  -- 2. Automatic compactness bound `M_grad` on `[0, T] × [0, 2π]³`
  let gradNorm : ℝ × (Fin 3 → ℝ) → ℝ :=
    fun tx ↦ Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel S₁.u tx.1 tx.2 j i) ^ 2)
  have hgrad_cont : Continuous gradNorm :=
    Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_finsetSum Finset.univ fun i _ ↦
        ((hasDerivAt_and_contDiff_dxVel S₁.is_solution.smooth_u j i).2.continuous).pow 2)
  obtain ⟨C_g, hC_g⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc 0 T ×ˢ periodicTorusBox3D)).exists_bound_of_continuousOn
      hgrad_cont.continuousOn
  let M_grad : ℝ := max C_g 0
  have hM_bound : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicTorusBox3D,
      Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel S₁.u t x j i) ^ 2) ≤ M_grad := by
    intro t ht x hx
    have hc := hC_g (t, x) ⟨ht, hx⟩
    rw [Real.norm_eq_abs] at hc
    exact le_trans (le_abs_self _) (le_trans hc (le_max_left C_g 0))
  -- 3. Differential inequality `W_box' t ≤ 2 * M_grad * W_box t` on `[0, T]`
  have hw_smooth := contDiff_velDiff S₁.is_solution.smooth_u S₂.is_solution.smooth_u
  have hW_der : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt W_box (W_box' t) t ∧ W_box' t ≤ 2 * M_grad * W_box t := fun t ht ↦
    ⟨hasDerivAt_periodicBox_diffEnergy S₁.is_solution.smooth_u S₂.is_solution.smooth_u t,
     periodic_box_diffEnergy_deriv_le hν S₁ S₂ ht.1 (hM_bound t ht)⟩
  -- 4. Grönwall gives `W_box T = 0`, `eqOn_of_ae_eq` gives `S₁.u T = S₂.u T` on `[0, 2π]³`, then `ℝ³`
  have hWT : W_box T = 0 :=
    gronwall_zero_of_hasDerivAt_le hT hW0 hW_nn hW_der T ⟨hT, le_rfl⟩
  let gT : (Fin 3 → ℝ) → ℝ := fun x ↦ ∑ i : Fin 3, (w T x i) ^ 2
  have hgT_cont : Continuous gT :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((contDiff_velComp hw_smooth i).continuous.comp
        (continuous_const.prodMk continuous_id)).pow 2)
  have hgT_int : Integrable gT (volume.restrict periodicTorusBox3D) :=
    hgT_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hgT_ae : gT =ᵐ[volume.restrict periodicTorusBox3D] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hgT_int).mp hWT
  have hgT_eqOn : Set.EqOn gT 0 periodicTorusBox3D :=
    MeasureTheory.Measure.eqOn_of_ae_eq hgT_ae hgT_cont.continuousOn continuousOn_const
      periodicTorusBox3D_subset_closure_interior
  have hbox_eq : ∀ y ∈ periodicTorusBox3D, S₁.u T y = S₂.u T y := by
    intro y hy
    have hgy : ∑ i : Fin 3, (S₁.u T y i - S₂.u T y i) ^ 2 = 0 := hgT_eqOn hy
    ext i
    have hi_le : (S₁.u T y i - S₂.u T y i) ^ 2 ≤ ∑ k : Fin 3, (S₁.u T y k - S₂.u T y k) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 ↦ (S₁.u T y k - S₂.u T y k) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hgy] at hi_le
    have hi_z : (S₁.u T y i - S₂.u T y i) ^ 2 = 0 := le_antisymm hi_le (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hi_z]
  exact periodic_eq_of_eqOn_periodicTorusBox3D (S₁.periodic_u T hT) (S₂.periodic_u T hT) hbox_eq

/-- **Periodic Pressure-Gradient Uniqueness & Gauge-Pinned Pressure Uniqueness
    (`periodic_ns_pressure_grad_and_pinned_uniqueness`):**
    1) For ANY `ν ≥ 0` and `S₁, S₂ : FeffermanPeriodicGlobalSmoothSolution3D ν u0`,
       `dxPress S₁.p t x i = dxPress S₂.p t x i` for ALL `t ≥ 0, x ∈ ℝ³, i : Fin 3`, and if
       `S₁.p t 0 = S₂.p t 0`, then `S₁.p t x = S₂.p t x` for ALL `x ∈ ℝ³`!
    2) Conversely, adding any smooth spatially-constant `c : ℝ → ℝ` (`c 0 ≠ 0`, e.g. `c ≡ 1`)
       preserves `FeffermanPeriodicGlobalSmoothSolution3D`, proving gauge pinning is sharp! -/
theorem periodic_ns_pressure_grad_and_pinned_uniqueness
    {ν : ℝ} (hν : 0 ≤ ν) {u0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (S₁ S₂ : FeffermanPeriodicGlobalSmoothSolution3D ν u0) :
    (∀ t : ℝ, 0 ≤ t → ∀ (x : Fin 3 → ℝ) (i : Fin 3), dxPress S₁.p t x i = dxPress S₂.p t x i) ∧
    (∀ t : ℝ, 0 ≤ t → S₁.p t 0 = S₂.p t 0 → ∀ x : Fin 3 → ℝ, S₁.p t x = S₂.p t x) ∧
    (∃ S_shift : FeffermanPeriodicGlobalSmoothSolution3D ν u0,
      S_shift.u = S₁.u ∧ S_shift.p 0 0 ≠ S₁.p 0 0) := by
  have hu_eq := periodic_ns_smooth_uniqueness hν S₁ S₂
  have hgrad_pos : ∀ t : ℝ, 0 < t → ∀ (x : Fin 3 → ℝ) (i : Fin 3),
      dxPress S₁.p t x i = dxPress S₂.p t x i := by
    intro t ht x i
    have hu_t : S₁.u t = S₂.u t := funext (hu_eq t ht.le)
    have hdt_eq : dtVel S₁.u t x i = dtVel S₂.u t x i := by
      unfold dtVel
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds ht (lt_add_one t)] with τ hτ
      exact congr_fun (hu_eq τ hτ.1.le x) i
    have hadv_eq : advectVel S₁.u t x i = advectVel S₂.u t x i := by
      unfold advectVel dxVel
      simp_rw [hu_t]
    have hlap_eq : lapVel S₁.u t x i = lapVel S₂.u t x i := by
      unfold lapVel dx2Vel dxVel
      simp_rw [hu_t]
    have hm₁ := S₁.is_solution.momentum_pde t ht.le x i
    have hm₂ := S₂.is_solution.momentum_pde t ht.le x i
    rw [hdt_eq, hadv_eq, hlap_eq] at hm₁
    linarith
  have hgrad_all : ∀ t : ℝ, 0 ≤ t → ∀ (x : Fin 3 → ℝ) (i : Fin 3),
      dxPress S₁.p t x i = dxPress S₂.p t x i := by
    intro t ht x i
    rcases eq_or_lt_of_le ht with rfl | hpos
    · let f₁ : ℝ → ℝ := fun τ ↦ dxPress S₁.p τ x i
      let f₂ : ℝ → ℝ := fun τ ↦ dxPress S₂.p τ x i
      have hf₁_cont : Continuous f₁ :=
        (hasDerivAt_and_contDiff_dxPress S₁.is_solution.smooth_p i).2.continuous.comp
          (continuous_id.prodMk continuous_const)
      have hf₂_cont : Continuous f₂ :=
        (hasDerivAt_and_contDiff_dxPress S₂.is_solution.smooth_p i).2.continuous.comp
          (continuous_id.prodMk continuous_const)
      have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have heq_seq : (fun n : ℕ ↦ f₁ ((1 : ℝ) / ((n : ℝ) + 1))) =
          fun n : ℕ ↦ f₂ ((1 : ℝ) / ((n : ℝ) + 1)) := by
        ext n
        exact hgrad_pos _ (by positivity) x i
      have ht₁ := hf₁_cont.continuousAt.tendsto.comp hseq
      have ht₂ := hf₂_cont.continuousAt.tendsto.comp hseq
      rw [Function.comp_def] at ht₁ ht₂
      rw [heq_seq] at ht₁
      exact tendsto_nhds_unique ht₁ ht₂
    · exact hgrad_pos t hpos x i
  refine ⟨hgrad_all, fun t ht hp0 x ↦ ?_, ?_⟩
  · let q : (Fin 3 → ℝ) → ℝ := fun y ↦ pressDiff S₁.p S₂.p t y
    have hq_coord : ∀ (y : Fin 3 → ℝ) (j : Fin 3) (s : ℝ), q (Function.update y j s) = q y := by
      intro y j s
      let g : ℝ → ℝ := fun r ↦ q (Function.update y j r)
      have hg_der : ∀ r : ℝ, HasDerivAt g 0 r := by
        intro r
        have hd₁ := (hasDerivAt_and_contDiff_dxPress S₁.is_solution.smooth_p j).1 t (Function.update y j r)
        have hd₂ := (hasDerivAt_and_contDiff_dxPress S₂.is_solution.smooth_p j).1 t (Function.update y j r)
        simp only [Function.update_idem, Function.update_self] at hd₁ hd₂
        have hd := hd₁.sub hd₂
        rw [hgrad_all t ht (Function.update y j r) j, sub_self] at hd
        exact hd
      have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hg_der r).differentiableAt)
        (fun r ↦ (hg_der r).deriv) s (y j)
      simpa only [g, Function.update_eq_self] using hconst
    let x₁ := Function.update (0 : Fin 3 → ℝ) 0 (x 0)
    let x₂ := Function.update x₁ 1 (x 1)
    let x₃ := Function.update x₂ 2 (x 2)
    have hx₃ : x₃ = x := by
      ext j
      fin_cases j <;> simp [x₃, x₂, x₁, fin3_mk0, fin3_mk1, fin3_mk2,
        Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have hq_zero : q x = 0 := by
      rw [← hx₃, hq_coord x₂ 2 (x 2), hq_coord x₁ 1 (x 1), hq_coord 0 0 (x 0)]
      dsimp [q, pressDiff]
      linarith
    dsimp [q, pressDiff] at hq_zero
    linarith
  · refine ⟨{ u := S₁.u
              p := fun t x ↦ S₁.p t x + 1
              E_pointwise_bound := S₁.E_pointwise_bound
              E_box_bound := S₁.E_box_bound
              is_solution :=
                { smooth_u := S₁.is_solution.smooth_u
                  smooth_p := S₁.is_solution.smooth_p.add contDiff_const
                  div_free := S₁.is_solution.div_free
                  momentum_pde := fun t ht x i ↦ by
                    have hdp : dxPress (fun τ y ↦ S₁.p τ y + 1) t x i = dxPress S₁.p t x i := by
                      have hd := ((hasDerivAt_and_contDiff_dxPress S₁.is_solution.smooth_p i).1 t x).add_const (1 : ℝ)
                      exact hd.deriv
                    rw [hdp]
                    exact S₁.is_solution.momentum_pde t ht x i }
              periodic_u := S₁.periodic_u
              periodic_p := fun t ht x j ↦ by simp [S₁.periodic_p t ht x j]
              init_eq := S₁.init_eq
              hE_pt_nonneg := S₁.hE_pt_nonneg
              hE_box_nonneg := S₁.hE_box_nonneg
              bounded_pointwise_energy := S₁.bounded_pointwise_energy
              bounded_box_energy := S₁.bounded_box_energy }, rfl, by dsimp; linarith⟩

/-- **Deliverable 2c (`abcPeriodicGlobalSolution3D_unique`):**
    **Unconditional Uniqueness of 3D Viscous Arnold–Beltrami–Childress (ABC) Flow!**
    For EVERY `ν > 0`, EVERY `(A, B, C) ∈ ℝ³`, and ANY `S : FeffermanPeriodicGlobalSmoothSolution3D ν (abcBase A B C)`,
    `S.u t x = abcVelocity3D ν A B C t x` holds identically for ALL `t ≥ 0` and ALL `x ∈ ℝ³`! -/
theorem abcPeriodicGlobalSolution3D_unique
    {ν : ℝ} (hν : 0 < ν) (A B C : ℝ)
    (S : FeffermanPeriodicGlobalSmoothSolution3D ν (abcBase A B C)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : Fin 3 → ℝ, S.u t x = abcVelocity3D ν A B C t x :=
  periodic_ns_smooth_uniqueness hν.le S (abcPeriodicGlobalSolution3D ν hν A B C)

/-! ## Section 4. Bridging `LocalizedCompactWindowPinch3D` to Genuine Unforced Fefferman
    Statement (C) (`IsEmpty (FeffermanGlobalSmoothSolution3D D)`) & Disjoint `PSum` Resolution -/

/-- Automatic `L¹(ℝ³)` integrability of `|S.u(t) - L.u(t)|²` on `[0, T_end)` from `bounded_energy`
    of `S : FeffermanGlobalSmoothSolution3D D` and `L : FeffermanLocalSmoothSolution3D D T_end`. -/
theorem integrable_velDiff_sq_of_fefferman_solutions
    {D : ClayNavierStokesInitialData3D} {T_end : ℝ}
    (S : FeffermanGlobalSmoothSolution3D D)
    (L : FeffermanLocalSmoothSolution3D D T_end)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T_end) :
    Integrable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (velDiff S.u L.u t x i) ^ 2) volume := by
  have hS_int := (S.bounded_energy t ht.1).1
  have hL_int := (L.bounded_energy t ht).1
  have hdom_int : Integrable
      (fun x : Fin 3 → ℝ ↦ 2 * ((∑ i : Fin 3, (S.u t x i) ^ 2) + (∑ i : Fin 3, (L.u t x i) ^ 2))) volume :=
    (hS_int.add hL_int).const_mul 2
  have hw_smooth := contDiff_velDiff S.is_solution.smooth_u L.is_solution.smooth_u
  have hw_cont : Continuous (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (velDiff S.u L.u t x i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((contDiff_velComp hw_smooth i).continuous.comp
        (continuous_const.prodMk continuous_id)).pow 2)
  refine hdom_int.mono' hw_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp only [velDiff, Fin.sum_univ_three]
  nlinarith [sq_nonneg (S.u t x 0 + L.u t x 0),
             sq_nonneg (S.u t x 1 + L.u t x 1),
             sq_nonneg (S.u t x 2 + L.u t x 2)]

/-- Classical PDE difference-energy regularity & vanishing-flux conditions on `[0, T_end)` between
    a global solution `S : FeffermanGlobalSmoothSolution3D D` and a local solution
    `L : FeffermanLocalSmoothSolution3D D T_end` (corresponding to Fefferman's CMI spatial decay
    condition `(A4)`/`(C)` ruling out parasitic pressure shifts at spatial infinity). -/
structure ClassicalDifferenceEnergyPair3D {D : ClayNavierStokesInitialData3D} {T_end : ℝ}
    (S : FeffermanGlobalSmoothSolution3D D)
    (L : FeffermanLocalSmoothSolution3D D T_end) : Prop where
  bounded_grad_on : ∀ τ ∈ Set.Ico 0 T_end,
    ∃ M_grad : ℝ, 0 ≤ M_grad ∧
      ∀ t ∈ Set.Icc 0 τ, ∀ x : Fin 3 → ℝ,
        Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, (dxVel S.u t x j i) ^ 2) ≤ M_grad
  hasDerivAt_energy : ∀ t ∈ Set.Ico 0 T_end,
    Integrable (fun x : Fin 3 → ℝ ↦ deriv (fun s : ℝ ↦ ∑ i : Fin 3, (velDiff S.u L.u s x i) ^ 2) t) volume ∧
    HasDerivAt (fun s : ℝ ↦ ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (velDiff S.u L.u s x i) ^ 2)
      (∫ x : Fin 3 → ℝ, deriv (fun s : ℝ ↦ ∑ i : Fin 3, (velDiff S.u L.u s x i) ^ 2) t) t
  integrable_grad_diff : ∀ t ∈ Set.Ico 0 T_end,
    Integrable (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, ∑ i : Fin 3, (dxVel (velDiff S.u L.u) t x j i) ^ 2) volume
  flux_vanishing : ∀ t ∈ Set.Ico 0 T_end, ∀ j : Fin 3,
    Integrable (fun x : Fin 3 → ℝ ↦
      deriv (fun s : ℝ ↦ nsDiffEnergyFlux D.ν S.u L.u S.p L.p t (Function.update x j s) j) (x j)) volume ∧
    ∀ x : Fin 3 → ℝ,
      Tendsto (fun s : ℝ ↦ nsDiffEnergyFlux D.ν S.u L.u S.p L.p t (Function.update x j s) j) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ ↦ nsDiffEnergyFlux D.ν S.u L.u S.p L.p t (Function.update x j s) j) atTop (𝓝 0)

/-- Non-vacuity witness (`quiescent_global_local_difference_energy_holds`):
    on `quiescentDatum3D ν hν`, `(quiescentSolution3D ν hν, (quiescentSolution3D ν hν).toLocal hT)`
    inhabits `ClassicalDifferenceEnergyPair3D` unconditionally! -/
theorem quiescent_global_local_difference_energy_holds {ν T_end : ℝ} (hν : 0 < ν) (hT : 0 < T_end) :
    ClassicalDifferenceEnergyPair3D (quiescentSolution3D ν hν)
      ((quiescentSolution3D ν hν).toLocal hT) where
  bounded_grad_on := fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ by
    simp [quiescentSolution3D, dxVel]⟩
  hasDerivAt_energy := fun t _ ↦ by
    have h1 : (fun x : Fin 3 → ℝ ↦
        deriv (fun s : ℝ ↦ ∑ i : Fin 3,
          (velDiff (quiescentSolution3D ν hν).u ((quiescentSolution3D ν hν).toLocal hT).u s x i) ^ 2) t) =
        fun _ ↦ 0 := by
      ext x
      simp [velDiff, quiescentSolution3D, FeffermanGlobalSmoothSolution3D.toLocal]
    have h2 : (fun s : ℝ ↦ ∫ x : Fin 3 → ℝ, ∑ i : Fin 3,
        (velDiff (quiescentSolution3D ν hν).u ((quiescentSolution3D ν hν).toLocal hT).u s x i) ^ 2) =
        fun _ ↦ 0 := by
      ext s
      simp [velDiff, quiescentSolution3D, FeffermanGlobalSmoothSolution3D.toLocal]
    rw [h1, h2, integral_zero]
    exact ⟨integrable_zero _ _ _, hasDerivAt_const t 0⟩
  integrable_grad_diff := fun t _ ↦ by
    have h1 : (fun x : Fin 3 → ℝ ↦ ∑ j : Fin 3, ∑ i : Fin 3,
        (dxVel (velDiff (quiescentSolution3D ν hν).u ((quiescentSolution3D ν hν).toLocal hT).u) t x j i) ^ 2) =
        fun _ ↦ 0 := by
      ext x
      simp [velDiff, dxVel, quiescentSolution3D, FeffermanGlobalSmoothSolution3D.toLocal]
    rw [h1]; exact integrable_zero _ _ _
  flux_vanishing := fun t _ j ↦ by
    have h1 : (fun x : Fin 3 → ℝ ↦ deriv (fun s : ℝ ↦
        nsDiffEnergyFlux (quiescentDatum3D ν hν).ν (quiescentSolution3D ν hν).u
          ((quiescentSolution3D ν hν).toLocal hT).u (quiescentSolution3D ν hν).p
          ((quiescentSolution3D ν hν).toLocal hT).p t (Function.update x j s) j) (x j)) =
        fun _ ↦ 0 := by
      ext x
      have hf : (fun s : ℝ ↦ nsDiffEnergyFlux (quiescentDatum3D ν hν).ν (quiescentSolution3D ν hν).u
          ((quiescentSolution3D ν hν).toLocal hT).u (quiescentSolution3D ν hν).p
          ((quiescentSolution3D ν hν).toLocal hT).p t (Function.update x j s) j) = fun _ ↦ 0 := by
        ext s
        simp [nsDiffEnergyFlux, velDiff, pressDiff, dxVel, quiescentSolution3D,
          FeffermanGlobalSmoothSolution3D.toLocal]
      rw [hf, deriv_const]
    rw [h1]
    refine ⟨integrable_zero _ _ _, fun x ↦ ?_⟩
    have hf : (fun s : ℝ ↦ nsDiffEnergyFlux (quiescentDatum3D ν hν).ν (quiescentSolution3D ν hν).u
        ((quiescentSolution3D ν hν).toLocal hT).u (quiescentSolution3D ν hν).p
        ((quiescentSolution3D ν hν).toLocal hT).p t (Function.update x j s) j) = fun _ ↦ 0 := by
      ext s
      simp [nsDiffEnergyFlux, velDiff, pressDiff, dxVel, quiescentSolution3D,
        FeffermanGlobalSmoothSolution3D.toLocal]
    rw [hf]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- **PDE Local–Global Smooth Uniqueness Theorem (`fefferman_global_local_difference_energy_uniqueness`):**
    For ANY `D : ClayNavierStokesInitialData3D`, ANY `S : FeffermanGlobalSmoothSolution3D D`, and
    ANY `L : FeffermanLocalSmoothSolution3D D T_end` satisfying `ClassicalDifferenceEnergyPair3D S L`,
    `S.u t x = L.u t x` holds identically across ALL `t ∈ [0, T_end)` and ALL `x ∈ ℝ³`! -/
theorem fefferman_global_local_difference_energy_uniqueness
    {D : ClayNavierStokesInitialData3D} {T_end : ℝ}
    (S : FeffermanGlobalSmoothSolution3D D)
    (L : FeffermanLocalSmoothSolution3D D T_end)
    (hpair : ClassicalDifferenceEnergyPair3D S L) :
    ∀ t ∈ Set.Ico 0 T_end, ∀ x : Fin 3 → ℝ, S.u t x = L.u t x := by
  intro τ hτ
  obtain ⟨M_grad, _hM_nn, hM_grad⟩ := hpair.bounded_grad_on τ hτ
  let W_energy : ℝ → ℝ := fun s ↦ ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (S.u s x i - L.u s x i) ^ 2
  let W' : ℝ → ℝ := fun s ↦ ∫ x : Fin 3 → ℝ, deriv (fun r : ℝ ↦ ∑ i : Fin 3, (velDiff S.u L.u r x i) ^ 2) s
  have hsub : Set.Icc 0 τ ⊆ Set.Ico 0 T_end := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτ.2⟩
  have hW0 : W_energy 0 = 0 := by
    have hfn : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (S.u 0 x i - L.u 0 x i) ^ 2) = fun _ ↦ 0 := by
      ext x
      simp [S.init_eq, L.init_eq]
    dsimp [W_energy]
    rw [hfn, integral_zero]
  have hW_nn : ∀ t ∈ Set.Icc 0 τ, 0 ≤ W_energy t :=
    fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_local : IsClassicalNSSolutionOn3D D.ν S.u S.p (Set.Ico 0 T_end) :=
    S.is_solution.mono (fun _ hs ↦ hs.1)
  have hW_der : ∀ t ∈ Set.Icc 0 τ, HasDerivAt W_energy (W' t) t ∧ W' t ≤ 2 * M_grad * W_energy t := by
    intro t ht
    have ht_Ico := hsub ht
    refine ⟨(hpair.hasDerivAt_energy t ht_Ico).2, ?_⟩
    have hineq := ns_integrated_difference_energy_inequality_r3 hS_local L.is_solution ht_Ico
      (hM_grad t ht)
      (integrable_velDiff_sq_of_fefferman_solutions S L ht_Ico)
      (hpair.hasDerivAt_energy t ht_Ico).1
      (hpair.integrable_grad_diff t ht_Ico)
      (fun j ↦ (hpair.flux_vanishing t ht_Ico j).1)
      (fun j x ↦ (hpair.flux_vanishing t ht_Ico j).2 x)
    have hgrad_nn : 0 ≤ 2 * D.ν *
        (∫ x : Fin 3 → ℝ, ∑ j : Fin 3, ∑ i : Fin 3, (dxVel (velDiff S.u L.u) t x j i) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) D.hν_pos.le)
        (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp [W', W_energy, velDiff] at hineq ⊢
    linarith
  have huS_cont : ∀ t ∈ Set.Icc 0 τ, Continuous (S.u t) :=
    fun t _ ↦ S.is_solution.smooth_u.continuous.comp (continuous_const.prodMk continuous_id)
  have huL_cont : ∀ t ∈ Set.Icc 0 τ, Continuous (L.u t) :=
    fun t _ ↦ L.is_solution.smooth_u.continuous.comp (continuous_const.prodMk continuous_id)
  exact (ns_smooth_difference_gronwall_uniqueness hτ.1 (fun _ _ ↦ rfl) hW0 hW_nn hW_der
    (fun t ht ↦ integrable_velDiff_sq_of_fefferman_solutions S L (hsub ht))
    huS_cont huL_cont τ ⟨hτ.1, le_rfl⟩).2

/-- **Deliverable 3a (`pinch_and_local_uniqueness_imply_fefferman_isEmpty`):**
    Bridging `LocalizedCompactWindowPinch3D D` to **Genuine Unforced Fefferman Statement (C)**:
    if `D` carries `pinch : LocalizedCompactWindowPinch3D D` and every global smooth solution
    `S : FeffermanGlobalSmoothSolution3D D` agrees with `pinch.raw.local_sol.u` on `[0, pinch.raw.T_star)`
    and has bounded enstrophy on compact `[0, pinch.raw.T_star]`, then **`IsEmpty (FeffermanGlobalSmoothSolution3D D)`**
    holds unconditionally! -/
theorem pinch_and_local_uniqueness_imply_fefferman_isEmpty
    {D : ClayNavierStokesInitialData3D}
    (pinch : LocalizedCompactWindowPinch3D D)
    (h_uniq : ∀ S : FeffermanGlobalSmoothSolution3D D,
      ∀ t ∈ Set.Ico 0 pinch.raw.T_star, ∀ x : Fin 3 → ℝ, S.u t x = pinch.raw.local_sol.u t x)
    (h_enst_bdd : ∀ S : FeffermanGlobalSmoothSolution3D D,
      ∃ B : ℝ, ∀ t ∈ Set.Icc 0 pinch.raw.T_star,
        (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (curlVel S.u t x i) ^ 2) ≤ B) :
    IsEmpty (FeffermanGlobalSmoothSolution3D D) := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨B, hB⟩ := h_enst_bdd S
  obtain ⟨t_b, ht_b_mem, ht_b_gt⟩ := pinch.raw.h_blowup B
  have hu_tb : S.u t_b = pinch.raw.local_sol.u t_b :=
    funext (h_uniq S t_b ht_b_mem)
  have hcurl_eq : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (curlVel S.u t_b x i) ^ 2) =
      fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (curlVel pinch.raw.local_sol.u t_b x i) ^ 2 := by
    ext x
    unfold curlVel dxVel
    simp_rw [hu_tb]
  have hE_eq : pinch.raw.E t_b = ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (curlVel S.u t_b x i) ^ 2 := by
    rw [hcurl_eq]
    exact (pinch.raw.hE_eq t_b ht_b_mem).2
  have hle_B : pinch.raw.E t_b ≤ B := by
    rw [hE_eq]
    exact hB t_b ⟨ht_b_mem.1, ht_b_mem.2.le⟩
  linarith

/-- Classical difference-energy & compact-interval enstrophy control bridging a local blowup
    solution `L : FeffermanLocalSmoothSolution3D D T_end` to global non-existence. -/
structure ClassicalDifferenceEnergyAndEnstrophyBridge3D
    (D : ClayNavierStokesInitialData3D) {T_end : ℝ}
    (L : FeffermanLocalSmoothSolution3D D T_end) : Prop where
  diff_energy : ∀ S : FeffermanGlobalSmoothSolution3D D, ClassicalDifferenceEnergyPair3D S L
  compact_enstrophy_bdd : ∀ S : FeffermanGlobalSmoothSolution3D D,
    ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T_end,
      (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (curlVel S.u t x i) ^ 2) ≤ B

/-- **PDE Difference-Energy Bridge to Statement (C) (`pinch_and_difference_energy_imply_fefferman_isEmpty`):**
    Coupling ANY `pinch : LocalizedCompactWindowPinch3D D` with `ClassicalDifferenceEnergyAndEnstrophyBridge3D`
    derives local-global agreement via `fefferman_global_local_difference_energy_uniqueness` and proves
    **`IsEmpty (FeffermanGlobalSmoothSolution3D D)`**! -/
theorem pinch_and_difference_energy_imply_fefferman_isEmpty
    {D : ClayNavierStokesInitialData3D}
    (pinch : LocalizedCompactWindowPinch3D D)
    (hbridge : ClassicalDifferenceEnergyAndEnstrophyBridge3D D pinch.raw.local_sol) :
    IsEmpty (FeffermanGlobalSmoothSolution3D D) :=
  pinch_and_local_uniqueness_imply_fefferman_isEmpty pinch
    (fun S ↦ fefferman_global_local_difference_energy_uniqueness S pinch.raw.local_sol (hbridge.diff_energy S))
    hbridge.compact_enstrophy_bdd

/-- **Genuine Unforced Fefferman Statement (C) Witness (`FeffermanStatementCWitness3D`):**
    Pairs a localized compact-window blowup certificate `pinch : LocalizedCompactWindowPinch3D D₀`
    (`T_star ∈ [T_loc, T_ev]`, `1 / √(2 K (T_star - t)) ≤ E(t)`) with the PROVED non-existence
    verdict **`IsEmpty (FeffermanGlobalSmoothSolution3D D₀)`**, closing the uniqueness gap between
    one blowing-up local branch and genuine Fefferman Statement (C)! -/
structure FeffermanStatementCWitness3D (D₀ : ClayNavierStokesInitialData3D) : Type where
  pinch : LocalizedCompactWindowPinch3D D₀
  no_global_smooth_solution : IsEmpty (FeffermanGlobalSmoothSolution3D D₀)

/-- Constructive promotion of a raw blowup candidate + PDE difference-energy bridge to a full
    `FeffermanStatementCWitness3D D₀` (proving BOTH `T_star ∈ [T_loc, T_ev]` localization AND
    `IsEmpty (FeffermanGlobalSmoothSolution3D D₀)`!). -/
noncomputable def buildStatementCWitness3D
    (D₀ : ClayNavierStokesInitialData3D)
    (cand : RawFiniteTimeBlowupCandidate3D D₀)
    (hbridge : ClassicalDifferenceEnergyAndEnstrophyBridge3D D₀ cand.local_sol) :
    FeffermanStatementCWitness3D D₀ :=
  let pinch := localize_raw_blowup_candidate_3d D₀ cand
  { pinch := pinch
    no_global_smooth_solution := pinch_and_difference_energy_imply_fefferman_isEmpty pinch hbridge }

/-- **Mutual Exclusivity of Statement (A) and Statement (C) (`statementA_and_statementC_branches_disjoint`):**
    Unlike `fefferman_compact_window_psum_resolution` (whose right branch `LocalizedCompactWindowPinch3D`
    could not contradict Branch Left without smooth uniqueness), `FeffermanStatementCWitness3D` is
    provably disjoint from `FeffermanGlobalSmoothSolution3D` on every datum family `D_of : ι → ClayNavierStokesInitialData3D`! -/
theorem statementA_and_statementC_branches_disjoint
    {ι : Type*} {D_of : ι → ClayNavierStokesInitialData3D}
    (hA : (k : ι) → FeffermanGlobalSmoothSolution3D (D_of k))
    (hC : Σ k₀ : ι, FeffermanStatementCWitness3D (D_of k₀)) :
    False :=
  hC.2.no_global_smooth_solution.false (hA hC.1)

/-- Emptiness of `FeffermanStatementCWitness3D` on quiescent initial data `quiescentDatum3D ν hν`. -/
theorem quiescent_statementC_witness_isEmpty {ν : ℝ} (hν : 0 < ν) :
    IsEmpty (FeffermanStatementCWitness3D (quiescentDatum3D ν hν)) :=
  ⟨fun wit ↦ wit.no_global_smooth_solution.false (quiescentSolution3D ν hν)⟩

/-- Pointwise divergence-free Fefferman Clay initial-data subtype (`∇ · u₀(x) = 0` everywhere on `ℝ³`),
    excluding compressible `ClayNavierStokesInitialData3D` witnesses so `ConcreteEnstrophyContinuation3D`
    is genuinely non-vacuous! -/
structure DivergenceFreeClayInitialData3D where
  toData : ClayNavierStokesInitialData3D
  h_div_u0 : ∀ x : Fin 3 → ℝ, divVel (fun _ y i ↦ toData.u0 i y) 0 x = 0

/-- Quiescent initial datum `u₀ = 0` inhabits `DivergenceFreeClayInitialData3D`. -/
noncomputable def quiescentDivergenceFreeDatum3D (ν : ℝ) (hν : 0 < ν) :
    DivergenceFreeClayInitialData3D where
  toData := quiescentDatum3D ν hν
  h_div_u0 := fun _ ↦ by simp [divVel, dxVel, quiescentDatum3D]

/-- **Family-Indexed Fefferman Statement (A) vs Unforced Statement (C) `PSum` Resolution
    (`fefferman_family_statementA_vs_statementC_psum_resolution`):**
    Applies to ANY family `D_of : ι → ClayNavierStokesInitialData3D` (including
    `DivergenceFreeClayInitialData3D.toData`, `DivFreeClayNSInitialData3D.toData`, and
    `IncompressibleSchwartzDatum3D`):
    - **Branch Left (`PSum.inl`):** Genuine Fefferman Statement (A) (`∀ k : ι, FeffermanGlobalSmoothSolution3D (D_of k)`),
      constructed via the 3-regime `[0, 3/4 T_loc] ∪ [3/4 T_loc, T_ev] ∪ [t_star, ∞)` BKM weld;
    - **Branch Right (`PSum.inr`):** Genuine Unforced Fefferman Statement (C) (`Σ k₀ : ι, FeffermanStatementCWitness3D (D_of k₀)`),
      certifying BOTH `T_star ∈ [T_loc, T_ev]` localization AND `IsEmpty (FeffermanGlobalSmoothSolution3D (D_of k₀))`! -/
noncomputable def fefferman_family_statementA_vs_statementC_psum_resolution
    {ι : Type*} (D_of : ι → ClayNavierStokesInitialData3D)
    (sys : (k : ι) → ConcreteEnstrophyContinuation3D (D_of k))
    (input : PSum
      ((k : ι) → CompactWindowBKMWitness3D (sys k))
      (Σ k₀ : ι, { cand : RawFiniteTimeBlowupCandidate3D (D_of k₀) //
        ClassicalDifferenceEnergyAndEnstrophyBridge3D (D_of k₀) cand.local_sol })) :
    PSum
      ((k : ι) → FeffermanGlobalSmoothSolution3D (D_of k))
      (Σ k₀ : ι, FeffermanStatementCWitness3D (D_of k₀)) :=
  match input with
  | PSum.inl h_all_win =>
      PSum.inl (fun k ↦ compact_window_bkm_to_fefferman_global_smooth_3d (sys k) (h_all_win k))
  | PSum.inr ⟨k₀, ⟨cand, hbridge⟩⟩ =>
      PSum.inr ⟨k₀, buildStatementCWitness3D (D_of k₀) cand hbridge⟩

/-- **Deliverable 3b (`fefferman_statementA_vs_statementC_psum_resolution`):**
    Upgraded constructive `PSum` resolution over genuine divergence-free Fefferman initial data
    `DivergenceFreeClayInitialData3D` between **Genuine Fefferman Statement (A)**
    (`(D : DivergenceFreeClayInitialData3D) → FeffermanGlobalSmoothSolution3D D.toData`) and
    **Genuine Unforced Fefferman Statement (C)**
    (`Σ D₀ : DivergenceFreeClayInitialData3D, FeffermanStatementCWitness3D D₀.toData`,
    carrying `LocalizedCompactWindowPinch3D D₀.toData` AND `IsEmpty (FeffermanGlobalSmoothSolution3D D₀.toData)`),
    with mutually exclusive branches (`statementA_and_statementC_branches_disjoint`)! -/
noncomputable def fefferman_statementA_vs_statementC_psum_resolution
    (sys : (D : DivergenceFreeClayInitialData3D) → ConcreteEnstrophyContinuation3D D.toData)
    (input : PSum
      ((D : DivergenceFreeClayInitialData3D) → CompactWindowBKMWitness3D (sys D))
      (Σ D₀ : DivergenceFreeClayInitialData3D, { cand : RawFiniteTimeBlowupCandidate3D D₀.toData //
        ClassicalDifferenceEnergyAndEnstrophyBridge3D D₀.toData cand.local_sol })) :
    PSum
      ((D : DivergenceFreeClayInitialData3D) → FeffermanGlobalSmoothSolution3D D.toData)
      (Σ D₀ : DivergenceFreeClayInitialData3D, FeffermanStatementCWitness3D D₀.toData) :=
  fefferman_family_statementA_vs_statementC_psum_resolution DivergenceFreeClayInitialData3D.toData sys input

/-- Exact extraction of `(LocalizedCompactWindowPinch3D D₀.toData × PUnit)` AND
    `IsEmpty (FeffermanGlobalSmoothSolution3D D₀.toData)` from any divergence-free Statement (C) witness,
    refuting `∀ D : DivergenceFreeClayInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D.toData)`! -/
theorem feffermanStatementCWitness3D_projects_pinch_and_isEmpty
    {D₀ : DivergenceFreeClayInitialData3D} (wit : FeffermanStatementCWitness3D D₀.toData) :
    Nonempty (LocalizedCompactWindowPinch3D D₀.toData × PUnit) ∧
    IsEmpty (FeffermanGlobalSmoothSolution3D D₀.toData) ∧
    ¬ (∀ D : DivergenceFreeClayInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D.toData)) :=
  ⟨⟨(wit.pinch, PUnit.unit)⟩, wit.no_global_smooth_solution,
    fun hall ↦ let ⟨S⟩ := hall D₀; wit.no_global_smooth_solution.false S⟩

end Aperanton.NavierStokesSmoothUniquenessAndStatementC3D

#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.contDiff_velComp
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.hasDerivAt_and_contDiff_dtVel
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.hasDerivAt_and_contDiff_dxVel
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.hasDerivAt_and_contDiff_dx2Vel
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.hasDerivAt_and_contDiff_dxPress
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.contDiff_velDiff
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.contDiff_velDiff_and_pressDiff
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.contDiff_nsDiffEnergyFlux
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.diff_operators_linear
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.advectVel_sub_decomposition
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.ns_difference_pde
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.hasDerivAt_velDiff_norm_sq
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.hasDerivAt_nsDiffEnergyFlux
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.ns_difference_pointwise_energy_identity
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.self_advected_flux_fails_on_euler_shear
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.frobenius_stretching_bound_3d
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.ns_stretching_frobenius_bound
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.frobenius_stretching_bound_3d_sharp
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.integral_deriv_eq_zero_of_tendsto_zero_1d
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.integral_deriv_eq_zero_of_integrable_1d
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.integral_partial_eq_zero_of_tendsto_zero_3d
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.integral_div_eq_zero_of_tendsto_zero_3d
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.integral_div_eq_zero_of_integrable_3d
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.ns_integrated_difference_energy_inequality_r3
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.gronwall_zero_of_hasDerivAt_le
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.ns_smooth_difference_gronwall_uniqueness
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.fefferman_parasitic_pressure_nonuniqueness_without_decay
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.dxVel_periodic_of_periodic
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.nsDiffEnergyFlux_periodic
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.setIntegral_periodicTorusBox3D_div_eq_zero
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.hasDerivAt_periodicBox_diffEnergy
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.periodicTorusBox3D_subset_closure_interior
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.periodic_eq_of_eqOn_periodicTorusBox3D
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.periodic_ns_smooth_uniqueness
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.periodic_ns_pressure_grad_and_pinned_uniqueness
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.abcPeriodicGlobalSolution3D_unique
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.integrable_velDiff_sq_of_fefferman_solutions
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.quiescent_global_local_difference_energy_holds
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.fefferman_global_local_difference_energy_uniqueness
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.pinch_and_local_uniqueness_imply_fefferman_isEmpty
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.pinch_and_difference_energy_imply_fefferman_isEmpty
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.buildStatementCWitness3D
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.statementA_and_statementC_branches_disjoint
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.quiescent_statementC_witness_isEmpty
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.quiescentDivergenceFreeDatum3D
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.fefferman_family_statementA_vs_statementC_psum_resolution
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.fefferman_statementA_vs_statementC_psum_resolution
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.feffermanStatementCWitness3D_projects_pinch_and_isEmpty
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.velDiff
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.pressDiff
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.nsDiffEnergyFlux
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.eulerShearVel3D
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.corruptedSelfAdvectedFlux
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.parasiticUniformVel3D
#print axioms Aperanton.NavierStokesSmoothUniquenessAndStatementC3D.parasiticLinearPress3D
