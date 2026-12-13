/-
  Aperanton/ConcreteNavierStokesPDE3D.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Lane 4 Module 4:
    Concrete 3D Fréchet-Calculus Differential Operators (`deriv` / `fderiv ℝ`),
    Exact Fefferman Clay 3D Navier–Stokes PDE Solution Types (`ℝ³` and `(2πℤ)³`-Periodic),
    3D Nonlinear Viscous Arnold–Beltrami–Childress (ABC) Exact Solution (`(u · ∇) u = -∇p ≠ 0`),
    and Two-Sided Sighted PDE Refusal Controls.

  Serves: `DOCS/III-OKTASTYLON-THE-CURVE-BOUND-BSD-REDUCTION-HEIGHT-REGULATOR-AND-CONCRETE-3D-NAVIER-STOKES-PDE-RESOLUTION-PREREGISTRATION.md` (`453404a33c`), §2.1.
  Replaces the unfixed predicate parameter `GlobalSmooth3D` exposed by `CrossLaneWallReading.R3`
  with concrete 3D real-calculus PDE definitions (`ContDiff ℝ ∞`, `fderiv ℝ`,
  `MeasureTheory.Integrable`), exact smooth solutions, and two-sided PDE refusals.
-/
module

public import Mathlib
public import Aperanton.ClayMillenniumSpecNavierStokes3D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.ConcreteNavierStokesPDE3D

open Aperanton.ClayMillenniumSpecNavierStokes3D
open MeasureTheory
open scoped ContDiff

/-! ## Section 1. Concrete 3D Differential Operators via Mathlib Calculus (`deriv` / `fderiv ℝ`) -/

/-- Time partial derivative `∂_t u_i(t, x)` of a 3D velocity field `u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)`. -/
noncomputable def dtVel (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  deriv (fun τ ↦ u τ x i) t

/-- First spatial partial derivative `∂_{x_j} u_i(t, x)` along coordinate `j : Fin 3`. -/
noncomputable def dxVel (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (j i : Fin 3) : ℝ :=
  deriv (fun s ↦ u t (Function.update x j s) i) (x j)

/-- Second pure spatial partial derivative `∂_{x_j}^2 u_i(t, x)` along coordinate `j : Fin 3`. -/
noncomputable def dx2Vel (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (j i : Fin 3) : ℝ :=
  deriv (fun s ↦ dxVel u t (Function.update x j s) j i) (x j)

/-- 3D vector Laplacian `(Δ u)_i(t, x) = ∑_{j=0}^2 ∂_{x_j}^2 u_i(t, x)`. -/
noncomputable def lapVel (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, dx2Vel u t x j i

/-- 3D spatial divergence `(∇ · u)(t, x) = ∑_{j=0}^2 ∂_{x_j} u_j(t, x)`. -/
noncomputable def divVel (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, dxVel u t x j j

/-- Nonlinear convective advection `((u · ∇) u)_i(t, x) = ∑_{j=0}^2 u_j(t, x) ∂_{x_j} u_i(t, x)`. -/
noncomputable def advectVel (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, u t x j * dxVel u t x j i

/-- 3D vorticity `(∇ × u)(t, x) = (∂_1 u_2 - ∂_2 u_1, ∂_2 u_0 - ∂_0 u_2, ∂_0 u_1 - ∂_1 u_0)`. -/
noncomputable def curlVel (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![dxVel u t x 1 2 - dxVel u t x 2 1,
    dxVel u t x 2 0 - dxVel u t x 0 2,
    dxVel u t x 0 1 - dxVel u t x 1 0]

/-- Spatial pressure gradient `(∇ p)_i(t, x) = ∂_{x_i} p(t, x)`. -/
noncomputable def dxPress (p : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  deriv (fun s ↦ p t (Function.update x i s)) (x i)

/-- Coordinate update `Function.update x j s` decomposes affinely as `x + (s - x j) • Pi.single j 1`. -/
theorem update_eq_add_smul_single (x : Fin 3 → ℝ) (j : Fin 3) (s : ℝ) :
    Function.update x j s = x + (s - x j) • (Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]

/-- The coordinate line `s ↦ Function.update x j s` has derivative `Pi.single j 1` at `x j`. -/
theorem hasDerivAt_update_coord (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j (1 : ℝ) : Fin 3 → ℝ) (x j) := by
  let e : Fin 3 → ℝ := Pi.single j (1 : ℝ)
  have h_eq : (fun s : ℝ ↦ Function.update x j s) = fun s : ℝ ↦ x + (s - x j) • e :=
    funext (update_eq_add_smul_single x j)
  rw [h_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s - x j) 1 (x j) :=
    (hasDerivAt_id (x j)).sub_const (x j)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - x j) • e) ((1 : ℝ) • e) (x j) :=
    h1.smul_const e
  rw [one_smul] at h2
  simpa using h2.const_add x

/-- **Fréchet Partial Derivative Equivalence (`partialX_eq_fderiv_single`):**
    For every function `g : (Fin 3 → ℝ) → ℝ` differentiable at `x`, the coordinate `deriv` via
    `Function.update x j` agrees identically with the Fréchet derivative `fderiv ℝ g x` evaluated
    on the standard basis vector `Pi.single j 1` (and with the coordinate ray derivative at `0`). -/
theorem partialX_eq_fderiv_single {g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (j : Fin 3)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun s ↦ g (Function.update x j s)) (x j) =
      fderiv ℝ g x (Pi.single j (1 : ℝ) : Fin 3 → ℝ) ∧
    deriv (fun s : ℝ ↦ g (x + s • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))) 0 =
      fderiv ℝ g x (Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
  let e : Fin 3 → ℝ := Pi.single j (1 : ℝ)
  constructor
  · have hgx : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) := by
      simpa [Function.update_eq_self] using hg.hasFDerivAt
    exact (hgx.comp_hasDerivAt (x j) (hasDerivAt_update_coord x j)).deriv
  · have h_ray : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • e) ((1 : ℝ) • e) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const e
      rw [one_smul] at h1
      simpa using h1.const_add x
    have hgx0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by
      simpa using hg.hasFDerivAt
    exact (hgx0.comp_hasDerivAt 0 h_ray).deriv

/-- Velocity spatial partial `dxVel` agrees with `fderiv ℝ` on `Pi.single j 1`. -/
theorem dxVel_eq_fderiv_single {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {x : Fin 3 → ℝ}
    (j i : Fin 3) (hu : DifferentiableAt ℝ (fun y ↦ u t y i) x) :
    dxVel u t x j i = fderiv ℝ (fun y ↦ u t y i) x (Pi.single j (1 : ℝ) : Fin 3 → ℝ) :=
  (partialX_eq_fderiv_single j hu).1

/-- Pressure gradient `dxPress` agrees with `fderiv ℝ` on `Pi.single i 1`. -/
theorem dxPress_eq_fderiv_single {p : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (i : Fin 3) (hp : DifferentiableAt ℝ (p t) x) :
    dxPress p t x i = fderiv ℝ (p t) x (Pi.single i (1 : ℝ) : Fin 3 → ℝ) :=
  (partialX_eq_fderiv_single i hp).1

/-! ## Section 2. Exact Fefferman Clay 3D Navier–Stokes PDE Solution Types (`ℝ³` & `(2πℤ)³`-Periodic) -/

/-- Classical `C^∞`-smooth 3D incompressible Navier–Stokes solution `(u, p)` on `T_set × ℝ³`
    with viscosity `ν` and zero external body force (`f ≡ 0`).
    Here `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)` denotes genuine `C^∞` smoothness (`∀ m : ℕ, C^m`), matching
    Fefferman's Clay specification `u, p ∈ C^∞([0, ∞) × ℝ³)` and admitting compactly supported
    `C_c^∞` Schwartz initial data `D.u0`. -/
structure IsClassicalNSSolutionOn3D (ν : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (p : ℝ → (Fin 3 → ℝ) → ℝ)
    (T_set : Set ℝ) : Prop where
  smooth_u : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ u tx.1 tx.2)
  smooth_p : ContDiff ℝ ∞ (fun tx : ℝ × (Fin 3 → ℝ) ↦ p tx.1 tx.2)
  div_free : ∀ t ∈ T_set, ∀ x : Fin 3 → ℝ, divVel u t x = 0
  momentum_pde : ∀ t ∈ T_set, ∀ x : Fin 3 → ℝ, ∀ i : Fin 3,
    dtVel u t x i + advectVel u t x i = ν * lapVel u t x i - dxPress p t x i

/-- Restricting the time domain preserves `IsClassicalNSSolutionOn3D`. -/
theorem IsClassicalNSSolutionOn3D.mono {ν : ℝ}
    {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : ℝ → (Fin 3 → ℝ) → ℝ}
    {T₁ T₂ : Set ℝ} (h : IsClassicalNSSolutionOn3D ν u p T₂) (hsub : T₁ ⊆ T₂) :
    IsClassicalNSSolutionOn3D ν u p T₁ where
  smooth_u := h.smooth_u
  smooth_p := h.smooth_p
  div_free := fun t ht ↦ h.div_free t (hsub ht)
  momentum_pde := fun t ht ↦ h.momentum_pde t (hsub ht)

/-- Fefferman's Clay Millennium global `C^∞` smooth, bounded-energy 3D Navier–Stokes solution type
    on `[0, ∞) × ℝ³` for initial datum `D : ClayNavierStokesInitialData3D`. -/
structure FeffermanGlobalSmoothSolution3D (D : ClayNavierStokesInitialData3D) : Type where
  u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  p : ℝ → (Fin 3 → ℝ) → ℝ
  E_bound : ℝ
  is_solution : IsClassicalNSSolutionOn3D D.ν u p (Set.Ici 0)
  init_eq : ∀ (x : Fin 3 → ℝ) (i : Fin 3), u 0 x i = D.u0 i x
  hE_nonneg : 0 ≤ E_bound
  bounded_energy : ∀ t : ℝ, 0 ≤ t →
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (u t x i) ^ 2) MeasureTheory.volume ∧
    (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (u t x i) ^ 2) ≤ E_bound

/-- Local-in-time `C^∞` smooth, bounded-energy 3D Navier–Stokes solution type on `[0, T_end) × ℝ³`
    (`0 < T_end`) for initial datum `D : ClayNavierStokesInitialData3D`. -/
structure FeffermanLocalSmoothSolution3D (D : ClayNavierStokesInitialData3D) (T_end : ℝ) : Type where
  hT_pos : 0 < T_end
  u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  p : ℝ → (Fin 3 → ℝ) → ℝ
  E_bound : ℝ
  is_solution : IsClassicalNSSolutionOn3D D.ν u p (Set.Ico 0 T_end)
  init_eq : ∀ (x : Fin 3 → ℝ) (i : Fin 3), u 0 x i = D.u0 i x
  hE_nonneg : 0 ≤ E_bound
  bounded_energy : ∀ t ∈ Set.Ico 0 T_end,
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (u t x i) ^ 2) MeasureTheory.volume ∧
    (∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (u t x i) ^ 2) ≤ E_bound

/-- Canonical restriction of a global Fefferman smooth solution on `[0, ∞)` to `[0, T_end)` (`0 < T_end`). -/
noncomputable def FeffermanGlobalSmoothSolution3D.toLocal {D : ClayNavierStokesInitialData3D}
    (S : FeffermanGlobalSmoothSolution3D D) {T_end : ℝ} (hT : 0 < T_end) :
    FeffermanLocalSmoothSolution3D D T_end where
  hT_pos := hT
  u := S.u
  p := S.p
  E_bound := S.E_bound
  is_solution := S.is_solution.mono (fun _ ht ↦ ht.1)
  init_eq := S.init_eq
  hE_nonneg := S.hE_nonneg
  bounded_energy := fun t ht ↦ S.bounded_energy t ht.1

/-- Fundamental periodic cube `[0, 2π]³ ⊂ ℝ³` for Fefferman's `(2πℤ)³`-periodic Clay variant. -/
noncomputable def periodicTorusBox3D : Set (Fin 3 → ℝ) :=
  Set.Icc (0 : Fin 3 → ℝ) (fun _ ↦ 2 * Real.pi)

/-- Fefferman's `(2πℤ)³`-periodic Clay 3D Navier–Stokes global smooth solution type on `[0, ∞) × ℝ³`
    with viscosity `ν` and initial velocity `u0`. Carries classical `C^∞` PDE satisfaction, spatial
    `2π`-periodicity of `(u, p)` in each coordinate `x_j`, initial match `u 0 = u0`, uniform
    pointwise kinetic energy density bound, and uniform `[0, 2π]³` box `L²` kinetic energy bound. -/
structure FeffermanPeriodicGlobalSmoothSolution3D (ν : ℝ)
    (u0 : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Type where
  u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  p : ℝ → (Fin 3 → ℝ) → ℝ
  E_pointwise_bound : ℝ
  E_box_bound : ℝ
  is_solution : IsClassicalNSSolutionOn3D ν u p (Set.Ici 0)
  periodic_u : ∀ t : ℝ, 0 ≤ t → ∀ (x : Fin 3 → ℝ) (j : Fin 3),
    u t (Function.update x j (x j + 2 * Real.pi)) = u t x
  periodic_p : ∀ t : ℝ, 0 ≤ t → ∀ (x : Fin 3 → ℝ) (j : Fin 3),
    p t (Function.update x j (x j + 2 * Real.pi)) = p t x
  init_eq : ∀ x : Fin 3 → ℝ, u 0 x = u0 x
  hE_pt_nonneg : 0 ≤ E_pointwise_bound
  hE_box_nonneg : 0 ≤ E_box_bound
  bounded_pointwise_energy : ∀ t : ℝ, 0 ≤ t → ∀ x : Fin 3 → ℝ,
    (∑ i : Fin 3, (u t x i) ^ 2) ≤ E_pointwise_bound
  bounded_box_energy : ∀ t : ℝ, 0 ≤ t →
    MeasureTheory.IntegrableOn (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (u t x i) ^ 2)
      periodicTorusBox3D MeasureTheory.volume ∧
    (∫ x in periodicTorusBox3D, ∑ i : Fin 3, (u t x i) ^ 2) ≤ E_box_bound

/-! ## Section 3. Genuine 3D Exact Solutions & Two-Sided Sighted PDE Refusals -/

/-! ### 3.1 Quiescent `ℝ³` Witness (`quiescentDatum3D`, `quiescentSolution3D`) -/

/-- Quiescent (`u₀ ≡ 0`) Schwartz Clay initial datum on `ℝ³` for viscosity `ν > 0`. -/
noncomputable def quiescentDatum3D (ν : ℝ) (hν : 0 < ν) : ClayNavierStokesInitialData3D where
  u0 := fun _ ↦ 0
  ν := ν
  hν_pos := hν
  h_div_free_fourier := fun ξ v hξ hdiv ↦ (lerayFourierProjector_properties ξ v hξ).2.2.2 hdiv

/-- Exact quiescent global smooth solution `(u = 0, p = 0, E_bound = 0)` on `[0, ∞) × ℝ³`
    inhabiting `FeffermanGlobalSmoothSolution3D (quiescentDatum3D ν hν)`. -/
noncomputable def quiescentSolution3D (ν : ℝ) (hν : 0 < ν) :
    FeffermanGlobalSmoothSolution3D (quiescentDatum3D ν hν) where
  u := fun _ _ _ ↦ 0
  p := fun _ _ ↦ 0
  E_bound := 0
  is_solution :=
    { smooth_u := contDiff_const
      smooth_p := contDiff_const
      div_free := fun _ _ _ ↦ by
        simp [divVel, dxVel]
      momentum_pde := fun _ _ _ _ ↦ by
        simp [dtVel, advectVel, lapVel, dx2Vel, dxVel, dxPress] }
  init_eq := fun _ _ ↦ rfl
  hE_nonneg := le_rfl
  bounded_energy := fun _ _ ↦ by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact ⟨integrable_zero _ _ _, by simp⟩

/-! ### 3.2 3D Nonlinear Viscous Arnold–Beltrami–Childress (ABC) Exact Solution -/

/-- Stationary 3D Arnold–Beltrami–Childress (ABC) eigenfield of `curl` with eigenvalue `+1`:
    `v(x) = (A sin x₂ + C cos x₁, B sin x₀ + A cos x₂, C sin x₁ + B cos x₀)`. -/
noncomputable def abcBase (A B C : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![A * Real.sin (x 2) + C * Real.cos (x 1),
    B * Real.sin (x 0) + A * Real.cos (x 2),
    C * Real.sin (x 1) + B * Real.cos (x 0)]

/-- 3D Viscous ABC velocity field `u(t, x) = e^{-ν t} abcBase(x)`. -/
noncomputable def abcVelocity3D (ν A B C : ℝ) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.exp (-ν * t) * abcBase A B C x i

/-- 3D Viscous ABC Bernoulli pressure `p(t, x) = -(1/2) e^{-2 ν t} |abcBase(x)|²` balancing `(u · ∇) u`. -/
noncomputable def abcPressure3D (ν A B C : ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.exp (-2 * ν * t) * ∑ j : Fin 3, (abcBase A B C x j) ^ 2

@[simp] theorem abcBase_zero (A B C : ℝ) (x : Fin 3 → ℝ) :
    abcBase A B C x 0 = A * Real.sin (x 2) + C * Real.cos (x 1) := rfl

@[simp] theorem abcBase_one (A B C : ℝ) (x : Fin 3 → ℝ) :
    abcBase A B C x 1 = B * Real.sin (x 0) + A * Real.cos (x 2) := rfl

@[simp] theorem abcBase_two (A B C : ℝ) (x : Fin 3 → ℝ) :
    abcBase A B C x 2 = C * Real.sin (x 1) + B * Real.cos (x 0) := rfl

private lemma fin3_mk0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
private lemma fin3_mk1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
private lemma fin3_mk2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma fin3_ne_01 : (0 : Fin 3) ≠ 1 := by decide
private lemma fin3_ne_02 : (0 : Fin 3) ≠ 2 := by decide
private lemma fin3_ne_10 : (1 : Fin 3) ≠ 0 := by decide
private lemma fin3_ne_12 : (1 : Fin 3) ≠ 2 := by decide
private lemma fin3_ne_20 : (2 : Fin 3) ≠ 0 := by decide
private lemma fin3_ne_21 : (2 : Fin 3) ≠ 1 := by decide

private lemma upd_0_1 (x : Fin 3 → ℝ) (s : ℝ) : Function.update x 0 s 1 = x 1 :=
  Function.update_of_ne fin3_ne_10 s x
private lemma upd_0_2 (x : Fin 3 → ℝ) (s : ℝ) : Function.update x 0 s 2 = x 2 :=
  Function.update_of_ne fin3_ne_20 s x
private lemma upd_1_0 (x : Fin 3 → ℝ) (s : ℝ) : Function.update x 1 s 0 = x 0 :=
  Function.update_of_ne fin3_ne_01 s x
private lemma upd_1_2 (x : Fin 3 → ℝ) (s : ℝ) : Function.update x 1 s 2 = x 2 :=
  Function.update_of_ne fin3_ne_21 s x
private lemma upd_2_0 (x : Fin 3 → ℝ) (s : ℝ) : Function.update x 2 s 0 = x 0 :=
  Function.update_of_ne fin3_ne_02 s x
private lemma upd_2_1 (x : Fin 3 → ℝ) (s : ℝ) : Function.update x 2 s 1 = x 1 :=
  Function.update_of_ne fin3_ne_12 s x

private lemma deriv_affine_sin (E a b s₀ : ℝ) :
    deriv (fun s ↦ E * (a * Real.sin s + b)) s₀ = E * (a * Real.cos s₀) := by
  have h : HasDerivAt (fun s ↦ E * (a * Real.sin s + b)) (E * (a * Real.cos s₀ + 0)) s₀ :=
    (((Real.hasDerivAt_sin s₀).const_mul a).add (hasDerivAt_const s₀ b)).const_mul E
  have hd := h.deriv
  linarith

private lemma deriv_affine_sin_right (E a b s₀ : ℝ) :
    deriv (fun s ↦ E * (b + a * Real.sin s)) s₀ = E * (a * Real.cos s₀) := by
  have heq : (fun s ↦ E * (b + a * Real.sin s)) = fun s ↦ E * (a * Real.sin s + b) :=
    funext fun _ ↦ by ring
  rw [heq, deriv_affine_sin]

private lemma deriv_affine_cos (E a b s₀ : ℝ) :
    deriv (fun s ↦ E * (a * Real.cos s + b)) s₀ = E * (-a * Real.sin s₀) := by
  have h : HasDerivAt (fun s ↦ E * (a * Real.cos s + b)) (E * (a * (-Real.sin s₀) + 0)) s₀ :=
    (((Real.hasDerivAt_cos s₀).const_mul a).add (hasDerivAt_const s₀ b)).const_mul E
  have hd := h.deriv
  linarith

private lemma deriv_affine_cos_right (E a b s₀ : ℝ) :
    deriv (fun s ↦ E * (b + a * Real.cos s)) s₀ = E * (-a * Real.sin s₀) := by
  have heq : (fun s ↦ E * (b + a * Real.cos s)) = fun s ↦ E * (a * Real.cos s + b) :=
    funext fun _ ↦ by ring
  rw [heq, deriv_affine_cos]

/-- Exact Jacobian matrix `∂_{x_j} u_i(t, x)` of 3D Viscous ABC flow:
    `![![0, B cos x₀, -B sin x₀], ![-C sin x₁, 0, C cos x₁], ![A cos x₂, -A sin x₂, 0]]` scaled by `e^{-ν t}`. -/
noncomputable def abcDxMatrix (ν A B C t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, Real.exp (-ν * t) * (B * Real.cos (x 0)), Real.exp (-ν * t) * (-B * Real.sin (x 0))],
    ![Real.exp (-ν * t) * (-C * Real.sin (x 1)), 0, Real.exp (-ν * t) * (C * Real.cos (x 1))],
    ![Real.exp (-ν * t) * (A * Real.cos (x 2)), Real.exp (-ν * t) * (-A * Real.sin (x 2)), 0]]

/-- Exact evaluation of all nine spatial first partial derivatives `dxVel` of `abcVelocity3D`. -/
theorem dxVel_abcVelocity3D (ν A B C t : ℝ) (x : Fin 3 → ℝ) (j i : Fin 3) :
    dxVel (abcVelocity3D ν A B C) t x j i = abcDxMatrix ν A B C t x j i := by
  fin_cases j <;> fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, dxVel, abcVelocity3D, abcDxMatrix,
      vec3_zero, vec3_one, vec3_two,
      abcBase_zero, abcBase_one, abcBase_two,
      Function.update_self, upd_0_1, upd_0_2, upd_1_0, upd_1_2, upd_2_0, upd_2_1]
  · exact deriv_const (x 0) _
  · exact deriv_affine_sin _ B _ (x 0)
  · exact deriv_affine_cos_right _ B _ (x 0)
  · exact deriv_affine_cos_right _ C _ (x 1)
  · exact deriv_const (x 1) _
  · exact deriv_affine_sin _ C _ (x 1)
  · exact deriv_affine_sin _ A _ (x 2)
  · exact deriv_affine_cos_right _ A _ (x 2)
  · exact deriv_const (x 2) _

/-- **Beltrami Eigenfield Theorem (`curlVel_abcVelocity3D`):**
    `∇ × u = u` holds identically for 3D Viscous ABC flow across all `(t, x) ∈ ℝ × ℝ³`. -/
theorem curlVel_abcVelocity3D (ν A B C t : ℝ) (x : Fin 3 → ℝ) :
    curlVel (abcVelocity3D ν A B C) t x = abcVelocity3D ν A B C t x := by
  ext i
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, curlVel, dxVel_abcVelocity3D, abcDxMatrix,
      abcVelocity3D, vec3_zero, vec3_one, vec3_two,
      abcBase_zero, abcBase_one, abcBase_two] <;>
    ring

/-- Exact incompressibility `∇ · u = 0` of 3D Viscous ABC flow across all `(t, x) ∈ ℝ × ℝ³`. -/
theorem divVel_abcVelocity3D (ν A B C t : ℝ) (x : Fin 3 → ℝ) :
    divVel (abcVelocity3D ν A B C) t x = 0 := by
  simp only [divVel, Fin.sum_univ_three, dxVel_abcVelocity3D, abcDxMatrix, Fin.isValue,
    vec3_zero, vec3_one, vec3_two]
  ring

/-- Exact vector Laplacian `Δ u = -u` of 3D Viscous ABC flow across all `(t, x) ∈ ℝ × ℝ³`. -/
theorem lapVel_abcVelocity3D (ν A B C t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    lapVel (abcVelocity3D ν A B C) t x i = -abcVelocity3D ν A B C t x i := by
  have hdx : ∀ y : Fin 3 → ℝ, ∀ j k : Fin 3,
      dxVel (abcVelocity3D ν A B C) t y j k = abcDxMatrix ν A B C t y j k :=
    fun y j k ↦ dxVel_abcVelocity3D ν A B C t y j k
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, lapVel, Fin.sum_univ_three, dx2Vel, hdx,
      abcDxMatrix, abcVelocity3D, Fin.isValue, vec3_zero, vec3_one, vec3_two,
      abcBase_zero, abcBase_one, abcBase_two, Function.update_self]
  · have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) (x 0) = 0 := deriv_const (x 0) 0
    have h1 : deriv (fun s : ℝ ↦ Real.exp (-ν * t) * (-C * Real.sin s)) (x 1) =
        Real.exp (-ν * t) * (-C * Real.cos (x 1)) := by
      have h := deriv_affine_sin (Real.exp (-ν * t)) (-C) 0 (x 1)
      simpa only [add_zero] using h
    have h2 : deriv (fun s : ℝ ↦ Real.exp (-ν * t) * (A * Real.cos s)) (x 2) =
        Real.exp (-ν * t) * (-A * Real.sin (x 2)) := by
      have h := deriv_affine_cos (Real.exp (-ν * t)) A 0 (x 2)
      simpa only [add_zero] using h
    rw [h0, h1, h2]
    ring
  · have h0 : deriv (fun s : ℝ ↦ Real.exp (-ν * t) * (B * Real.cos s)) (x 0) =
        Real.exp (-ν * t) * (-B * Real.sin (x 0)) := by
      have h := deriv_affine_cos (Real.exp (-ν * t)) B 0 (x 0)
      simpa only [add_zero] using h
    have h1 : deriv (fun _ : ℝ ↦ (0 : ℝ)) (x 1) = 0 := deriv_const (x 1) 0
    have h2 : deriv (fun s : ℝ ↦ Real.exp (-ν * t) * (-A * Real.sin s)) (x 2) =
        Real.exp (-ν * t) * (-A * Real.cos (x 2)) := by
      have h := deriv_affine_sin (Real.exp (-ν * t)) (-A) 0 (x 2)
      simpa only [add_zero] using h
    rw [h0, h1, h2]
    ring
  · have h0 : deriv (fun s : ℝ ↦ Real.exp (-ν * t) * (-B * Real.sin s)) (x 0) =
        Real.exp (-ν * t) * (-B * Real.cos (x 0)) := by
      have h := deriv_affine_sin (Real.exp (-ν * t)) (-B) 0 (x 0)
      simpa only [add_zero] using h
    have h1 : deriv (fun s : ℝ ↦ Real.exp (-ν * t) * (C * Real.cos s)) (x 1) =
        Real.exp (-ν * t) * (-C * Real.sin (x 1)) := by
      have h := deriv_affine_cos (Real.exp (-ν * t)) C 0 (x 1)
      simpa only [add_zero] using h
    have h2 : deriv (fun _ : ℝ ↦ (0 : ℝ)) (x 2) = 0 := deriv_const (x 2) 0
    rw [h0, h1, h2]
    ring

/-- Exact time derivative `∂_t u = -ν u` of 3D Viscous ABC flow across all `(t, x) ∈ ℝ × ℝ³`. -/
theorem dtVel_abcVelocity3D (ν A B C t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    dtVel (abcVelocity3D ν A B C) t x i = -ν * abcVelocity3D ν A B C t x i := by
  unfold dtVel abcVelocity3D
  have hlin : HasDerivAt (fun τ : ℝ ↦ -ν * τ) (-ν * 1) t :=
    (hasDerivAt_id t).const_mul (-ν)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-ν * τ)) (Real.exp (-ν * t) * (-ν * 1)) t :=
    (Real.hasDerivAt_exp (-ν * t)).comp t hlin
  have hmul : HasDerivAt (fun τ : ℝ ↦ Real.exp (-ν * τ) * abcBase A B C x i)
      ((Real.exp (-ν * t) * (-ν * 1)) * abcBase A B C x i) t :=
    hexp.mul_const (abcBase A B C x i)
  rw [hmul.deriv]
  ring

private lemma deriv_press_template (K c₀ a b c d s₀ : ℝ) :
    deriv (fun s : ℝ ↦ K * (c₀ + (a * Real.sin s + b) ^ 2 + (c + d * Real.cos s) ^ 2)) s₀ =
      K * (2 * (a * Real.sin s₀ + b) * (a * Real.cos s₀) -
           2 * (c + d * Real.cos s₀) * (d * Real.sin s₀)) := by
  have h_sin : HasDerivAt (fun s : ℝ ↦ a * Real.sin s + b) (a * Real.cos s₀ + 0) s₀ :=
    ((Real.hasDerivAt_sin s₀).const_mul a).add (hasDerivAt_const s₀ b)
  have h_sq1 : HasDerivAt (fun s : ℝ ↦ (a * Real.sin s + b) * (a * Real.sin s + b))
      ((a * Real.cos s₀ + 0) * (a * Real.sin s₀ + b) +
       (a * Real.sin s₀ + b) * (a * Real.cos s₀ + 0)) s₀ :=
    h_sin.mul h_sin
  have h_cos : HasDerivAt (fun s : ℝ ↦ c + d * Real.cos s) (0 + d * (-Real.sin s₀)) s₀ :=
    (hasDerivAt_const s₀ c).add ((Real.hasDerivAt_cos s₀).const_mul d)
  have h_sq2 : HasDerivAt (fun s : ℝ ↦ (c + d * Real.cos s) * (c + d * Real.cos s))
      ((0 + d * (-Real.sin s₀)) * (c + d * Real.cos s₀) +
       (c + d * Real.cos s₀) * (0 + d * (-Real.sin s₀))) s₀ :=
    h_cos.mul h_cos
  have h_sum : HasDerivAt
      (fun s : ℝ ↦ K * (c₀ + ((a * Real.sin s + b) * (a * Real.sin s + b)) +
        ((c + d * Real.cos s) * (c + d * Real.cos s))))
      (K * (0 + ((a * Real.cos s₀ + 0) * (a * Real.sin s₀ + b) +
        (a * Real.sin s₀ + b) * (a * Real.cos s₀ + 0)) +
        ((0 + d * (-Real.sin s₀)) * (c + d * Real.cos s₀) +
        (c + d * Real.cos s₀) * (0 + d * (-Real.sin s₀))))) s₀ :=
    (((hasDerivAt_const s₀ c₀).add h_sq1).add h_sq2).const_mul K
  have heq : (fun s : ℝ ↦ K * (c₀ + (a * Real.sin s + b) ^ 2 + (c + d * Real.cos s) ^ 2)) =
      fun s : ℝ ↦ K * (c₀ + ((a * Real.sin s + b) * (a * Real.sin s + b)) +
        ((c + d * Real.cos s) * (c + d * Real.cos s))) :=
    funext fun _ ↦ by ring
  rw [heq, h_sum.deriv]
  ring

/-- **Exact Nonlinear Balance (`advectVel_add_dxPress_abc`):**
    For 3D Viscous ABC flow, `(u · ∇) u + ∇p = 0` holds identically across all `(t, x) ∈ ℝ × ℝ³`. -/
theorem advectVel_add_dxPress_abc (ν A B C t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    advectVel (abcVelocity3D ν A B C) t x i + dxPress (abcPressure3D ν A B C) t x i = 0 := by
  have hexp_sq : Real.exp (-ν * t) * Real.exp (-ν * t) = Real.exp (-2 * ν * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  fin_cases i
  · simp only [fin3_mk0, advectVel, Fin.sum_univ_three, dxVel_abcVelocity3D, abcDxMatrix,
      abcVelocity3D, dxPress, abcPressure3D, Fin.isValue,
      vec3_zero, vec3_one, vec3_two,
      abcBase_zero, abcBase_one, abcBase_two,
      Function.update_self, upd_0_1, upd_0_2]
    have hp := deriv_press_template (-(1 / 2 : ℝ) * Real.exp (-2 * ν * t))
      ((A * Real.sin (x 2) + C * Real.cos (x 1)) ^ 2)
      B (A * Real.cos (x 2)) (C * Real.sin (x 1)) B (x 0)
    rw [hp]
    linear_combination ((A * Real.cos (x 2) * (B * Real.cos (x 0)) -
      B * Real.sin (x 0) * (C * Real.sin (x 1)))) * hexp_sq
  · simp only [fin3_mk1, advectVel, Fin.sum_univ_three, dxVel_abcVelocity3D, abcDxMatrix,
      abcVelocity3D, dxPress, abcPressure3D, Fin.isValue,
      vec3_zero, vec3_one, vec3_two,
      abcBase_zero, abcBase_one, abcBase_two,
      Function.update_self, upd_1_0, upd_1_2]
    have heq : (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * ν * t) *
        ((A * Real.sin (x 2) + C * Real.cos s) ^ 2 +
         (B * Real.sin (x 0) + A * Real.cos (x 2)) ^ 2 +
         (C * Real.sin s + B * Real.cos (x 0)) ^ 2)) =
        fun s : ℝ ↦ (-(1 / 2 : ℝ) * Real.exp (-2 * ν * t)) *
          ((B * Real.sin (x 0) + A * Real.cos (x 2)) ^ 2 +
           (C * Real.sin s + B * Real.cos (x 0)) ^ 2 +
           (A * Real.sin (x 2) + C * Real.cos s) ^ 2) :=
      funext fun _ ↦ by ring
    rw [heq, deriv_press_template]
    linear_combination ((B * Real.cos (x 0) * (C * Real.cos (x 1)) -
      A * Real.sin (x 2) * (C * Real.sin (x 1)))) * hexp_sq
  · simp only [fin3_mk2, advectVel, Fin.sum_univ_three, dxVel_abcVelocity3D, abcDxMatrix,
      abcVelocity3D, dxPress, abcPressure3D, Fin.isValue,
      vec3_zero, vec3_one, vec3_two,
      abcBase_zero, abcBase_one, abcBase_two,
      Function.update_self, upd_2_0, upd_2_1]
    have heq : (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * ν * t) *
        ((A * Real.sin s + C * Real.cos (x 1)) ^ 2 +
         (B * Real.sin (x 0) + A * Real.cos s) ^ 2 +
         (C * Real.sin (x 1) + B * Real.cos (x 0)) ^ 2)) =
        fun s : ℝ ↦ (-(1 / 2 : ℝ) * Real.exp (-2 * ν * t)) *
          ((C * Real.sin (x 1) + B * Real.cos (x 0)) ^ 2 +
           (A * Real.sin s + C * Real.cos (x 1)) ^ 2 +
           (B * Real.sin (x 0) + A * Real.cos s) ^ 2) :=
      funext fun _ ↦ by ring
    rw [heq, deriv_press_template]
    linear_combination ((A * Real.cos (x 2) * (C * Real.cos (x 1)) -
      A * Real.sin (x 2) * (B * Real.sin (x 0)))) * hexp_sq

/-- Joint smoothness (`ContDiff ℝ n` for every `n : WithTop ℕ∞`, including both `C^∞` and `C^ω`)
    of `abcVelocity3D` and `abcPressure3D` on `ℝ × ℝ³`. -/
theorem abcVelocity_and_pressure_contDiff (ν A B C : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun tx : ℝ × (Fin 3 → ℝ) ↦ abcVelocity3D ν A B C tx.1 tx.2) ∧
    ContDiff ℝ n (fun tx : ℝ × (Fin 3 → ℝ) ↦ abcPressure3D ν A B C tx.1 tx.2) := by
  have ht : ContDiff ℝ n (fun tx : ℝ × (Fin 3 → ℝ) ↦ tx.1) := contDiff_fst
  have hx : ∀ k : Fin 3, ContDiff ℝ n (fun tx : ℝ × (Fin 3 → ℝ) ↦ tx.2 k) :=
    fun k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff).comp contDiff_snd
  have hexp1 : ContDiff ℝ n (fun tx : ℝ × (Fin 3 → ℝ) ↦ Real.exp (-ν * tx.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul ht)
  have hexp2 : ContDiff ℝ n (fun tx : ℝ × (Fin 3 → ℝ) ↦ Real.exp (-2 * ν * tx.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul ht)
  have hbase : ∀ i : Fin 3, ContDiff ℝ n (fun tx : ℝ × (Fin 3 → ℝ) ↦ abcBase A B C tx.2 i) := by
    intro i
    fin_cases i <;> simp only [fin3_mk0, fin3_mk1, fin3_mk2, abcBase_zero, abcBase_one, abcBase_two]
    · exact (contDiff_const.mul (Real.contDiff_sin.comp (hx 2))).add
        (contDiff_const.mul (Real.contDiff_cos.comp (hx 1)))
    · exact (contDiff_const.mul (Real.contDiff_sin.comp (hx 0))).add
        (contDiff_const.mul (Real.contDiff_cos.comp (hx 2)))
    · exact (contDiff_const.mul (Real.contDiff_sin.comp (hx 1))).add
        (contDiff_const.mul (Real.contDiff_cos.comp (hx 0)))
  refine ⟨contDiff_pi.mpr fun i ↦ hexp1.mul (hbase i), ?_⟩
  have hp_eq : (fun tx : ℝ × (Fin 3 → ℝ) ↦ abcPressure3D ν A B C tx.1 tx.2) =
      fun tx : ℝ × (Fin 3 → ℝ) ↦
        (-(1 / 2 : ℝ) * Real.exp (-2 * ν * tx.1)) *
          ((abcBase A B C tx.2 0) ^ 2 + (abcBase A B C tx.2 1) ^ 2 + (abcBase A B C tx.2 2) ^ 2) :=
    funext fun tx ↦ by simp [abcPressure3D, Fin.sum_univ_three, mul_assoc]
  rw [hp_eq]
  exact (contDiff_const.mul hexp2).mul
    (((hbase 0).pow 2).add ((hbase 1).pow 2) |>.add ((hbase 2).pow 2))

/-- 3D Viscous ABC flow solves the classical 3D incompressible Navier–Stokes PDE on ALL of `ℝ × ℝ³`! -/
theorem abc_classical_solution_univ (ν A B C : ℝ) :
    IsClassicalNSSolutionOn3D ν (abcVelocity3D ν A B C) (abcPressure3D ν A B C) Set.univ where
  smooth_u := (abcVelocity_and_pressure_contDiff ν A B C ∞).1
  smooth_p := (abcVelocity_and_pressure_contDiff ν A B C ∞).2
  div_free := fun t _ x ↦ divVel_abcVelocity3D ν A B C t x
  momentum_pde := fun t _ x i ↦ by
    have hdt := dtVel_abcVelocity3D ν A B C t x i
    have hlap := lapVel_abcVelocity3D ν A B C t x i
    have hadv := advectVel_add_dxPress_abc ν A B C t x i
    rw [hdt, hlap]
    linarith

/-- Spatial `2π`-periodicity of `abcBase` in each coordinate `j : Fin 3`. -/
theorem abcBase_periodic (A B C : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    abcBase A B C (Function.update x j (x j + 2 * Real.pi)) = abcBase A B C x := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, abcBase_zero, abcBase_one, abcBase_two,
      Function.update_self, upd_0_1, upd_0_2, upd_1_0, upd_1_2, upd_2_0, upd_2_1,
      Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Pointwise kinetic energy bound `∑_i |u_i(t, x)|² ≤ 2 (A² + B² + C²)` for `ν > 0, t ≥ 0`. -/
theorem abcVelocity3D_energy_density_le {ν : ℝ} (hν : 0 < ν) (A B C : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, (abcVelocity3D ν A B C t x i) ^ 2) ≤ 2 * (A ^ 2 + B ^ 2 + C ^ 2) := by
  have hexp_le : Real.exp (-ν * t) ≤ 1 := by
    calc Real.exp (-ν * t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  have hexp_nn : 0 ≤ Real.exp (-ν * t) := (Real.exp_pos _).le
  have hexp_sq_le : (Real.exp (-ν * t)) ^ 2 ≤ 1 := by nlinarith
  have hbase_le : (∑ i : Fin 3, (abcBase A B C x i) ^ 2) ≤ 2 * (A ^ 2 + B ^ 2 + C ^ 2) := by
    simp only [Fin.sum_univ_three, abcBase_zero, abcBase_one, abcBase_two]
    nlinarith [Real.sin_sq_add_cos_sq (x 0), Real.sin_sq_add_cos_sq (x 1),
      Real.sin_sq_add_cos_sq (x 2),
      sq_nonneg (A * Real.sin (x 2) - C * Real.cos (x 1)),
      sq_nonneg (B * Real.sin (x 0) - A * Real.cos (x 2)),
      sq_nonneg (C * Real.sin (x 1) - B * Real.cos (x 0))]
  have hbase_nn : 0 ≤ ∑ i : Fin 3, (abcBase A B C x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfactor : (∑ i : Fin 3, (abcVelocity3D ν A B C t x i) ^ 2) =
      (Real.exp (-ν * t)) ^ 2 * (∑ i : Fin 3, (abcBase A B C x i) ^ 2) := by
    simp only [abcVelocity3D, Fin.sum_univ_three]
    ring
  rw [hfactor]
  nlinarith

/-- Lebesgue volume of `[0, 2π]³` equals `(2π)³ = 8 π³`. -/
theorem volume_periodicTorusBox3D_real :
    MeasureTheory.volume.real periodicTorusBox3D = (2 * Real.pi) ^ 3 := by
  have hbox : periodicTorusBox3D =
      Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext x
    simp [periodicTorusBox3D, Set.mem_Icc, Pi.le_def]
  rw [Measure.real_def, hbox]
  have hvol : (MeasureTheory.volume (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) (2 * Real.pi))) =
      ∏ _ : Fin 3, MeasureTheory.volume (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    Measure.pi_pi (fun _ : Fin 3 ↦ (MeasureTheory.volume : Measure ℝ)) _
  rw [hvol]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc, sub_zero,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Global `(2πℤ)³`-periodic Fefferman smooth 3D Navier–Stokes solution witness inhabited by
    3D Viscous ABC flow for all `ν > 0` and all amplitudes `A, B, C ∈ ℝ`. -/
noncomputable def abcPeriodicGlobalSolution3D (ν : ℝ) (hν : 0 < ν) (A B C : ℝ) :
    FeffermanPeriodicGlobalSmoothSolution3D ν (abcBase A B C) where
  u := abcVelocity3D ν A B C
  p := abcPressure3D ν A B C
  E_pointwise_bound := 2 * (A ^ 2 + B ^ 2 + C ^ 2)
  E_box_bound := 16 * Real.pi ^ 3 * (A ^ 2 + B ^ 2 + C ^ 2)
  is_solution := (abc_classical_solution_univ ν A B C).mono (Set.subset_univ _)
  periodic_u := fun t _ x j ↦ by
    ext i
    simp [abcVelocity3D, abcBase_periodic]
  periodic_p := fun t _ x j ↦ by
    simp [abcPressure3D, abcBase_periodic]
  init_eq := fun x ↦ by
    ext i
    simp [abcVelocity3D]
  hE_pt_nonneg := by positivity
  hE_box_nonneg := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  bounded_pointwise_energy := fun t ht x ↦
    abcVelocity3D_energy_density_le hν A B C ht x
  bounded_box_energy := fun t ht ↦ by
    let M : ℝ := 2 * (A ^ 2 + B ^ 2 + C ^ 2)
    have h_u_cont : Continuous (fun x : Fin 3 → ℝ ↦ abcVelocity3D ν A B C t x) :=
      ((abcVelocity_and_pressure_contDiff ν A B C ∞).1.continuous).comp
        (continuous_const.prodMk continuous_id)
    have hf_cont : Continuous (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (abcVelocity3D ν A B C t x i) ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp h_u_cont).pow 2
    have hf_int : IntegrableOn (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (abcVelocity3D ν A B C t x i) ^ 2)
        periodicTorusBox3D MeasureTheory.volume :=
      hf_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hM_int : IntegrableOn (fun _ : Fin 3 → ℝ ↦ M)
        periodicTorusBox3D MeasureTheory.volume :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    refine ⟨hf_int, ?_⟩
    have hmono : (∫ x in periodicTorusBox3D, ∑ i : Fin 3, (abcVelocity3D ν A B C t x i) ^ 2) ≤
        ∫ _x in periodicTorusBox3D, M :=
      MeasureTheory.setIntegral_mono_on hf_int hM_int measurableSet_Icc fun x _ ↦
        abcVelocity3D_energy_density_le hν A B C ht x
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, volume_periodicTorusBox3D_real] at hmono
    have hrhs : (2 * Real.pi) ^ 3 * M = 16 * Real.pi ^ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
      dsimp [M]
      ring
    linarith

/-- **Exact 3D Nonlinear Viscous ABC Theorem (`abc_viscous_flow_is_exact_3d_ns_solution`):**
    For every viscosity `ν > 0` and amplitudes `A, B, C ∈ ℝ`:
    1) `abcVelocity3D ν A B C` is an exact 3D Beltrami eigenfield (`curlVel u = u`);
    2) `(abcVelocity3D ν A B C, abcPressure3D ν A B C)` solves `IsClassicalNSSolutionOn3D` on `Set.univ`;
    3) `(abcVelocity3D ν A B C, abcPressure3D ν A B C)` inhabits `FeffermanPeriodicGlobalSmoothSolution3D`. -/
theorem abc_viscous_flow_is_exact_3d_ns_solution (ν : ℝ) (hν : 0 < ν) (A B C : ℝ) :
    (∀ t x, curlVel (abcVelocity3D ν A B C) t x = abcVelocity3D ν A B C t x) ∧
    IsClassicalNSSolutionOn3D ν (abcVelocity3D ν A B C) (abcPressure3D ν A B C) Set.univ ∧
    Nonempty (FeffermanPeriodicGlobalSmoothSolution3D ν (abcBase A B C)) :=
  ⟨curlVel_abcVelocity3D ν A B C,
   abc_classical_solution_univ ν A B C,
   ⟨abcPeriodicGlobalSolution3D ν hν A B C⟩⟩

/-- Exact convective advection `(u · ∇) u` of 3D Viscous ABC flow at `(t, x) = (0, 0)` equals
    `![A * B, B * C, A * C]`. -/
theorem advectVel_abc_at_origin (ν A B C : ℝ) :
    advectVel (abcVelocity3D ν A B C) 0 0 = ![A * B, B * C, A * C] := by
  ext i
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, advectVel, Fin.sum_univ_three, dxVel_abcVelocity3D,
      abcDxMatrix, abcVelocity3D, Fin.isValue, vec3_zero, vec3_one, vec3_two,
      abcBase_zero, abcBase_one, abcBase_two, Pi.zero_apply,
      mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero] <;>
    ring

/-- **Non-Triviality of 3D Nonlinear Advection (`abc_advection_nonzero`):**
    At `A = 1, B = 1, C = 0, t = 0, x = 0`, the nonlinear convective term `(u · ∇) u` has
    zeroth component `1` and hence is strictly non-zero (`≠ 0`), proving `(u · ∇) u` does NOT
    vanish identically and is genuinely balanced by `-∇p`. -/
theorem abc_advection_nonzero (ν : ℝ) :
    advectVel (abcVelocity3D ν 1 1 0) 0 0 0 = 1 ∧
    advectVel (abcVelocity3D ν 1 1 0) 0 0 ≠ 0 := by
  have h0 : advectVel (abcVelocity3D ν 1 1 0) 0 0 0 = 1 := by
    have h := congr_fun (advectVel_abc_at_origin ν 1 1 0) 0
    simpa [vec3_zero] using h
  refine ⟨h0, fun hzero ↦ ?_⟩
  have h1 : advectVel (abcVelocity3D ν 1 1 0) 0 0 0 = 0 := by rw [hzero]; rfl
  linarith

/-! ### 3.3 Two-Sided Sighted PDE Refusal Controls -/

/-- General zero-pressure refusal: whenever `A * B ≠ 0`, dropping the Bernoulli pressure (`p ≡ 0`)
    falsifies the 3D Navier–Stokes momentum PDE on `[0, ∞)` because `(u · ∇) u ≠ 0`. -/
theorem abc_zero_pressure_refused_of_mul_ne_zero {ν A B C : ℝ} (hAB : A * B ≠ 0) :
    ¬ IsClassicalNSSolutionOn3D ν (abcVelocity3D ν A B C) (fun _ _ ↦ 0) (Set.Ici 0) := by
  intro hsol
  have hm := hsol.momentum_pde 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) 0 0
  rw [dtVel_abcVelocity3D, lapVel_abcVelocity3D] at hm
  have hadv : advectVel (abcVelocity3D ν A B C) 0 0 0 = A * B := by
    have h := congr_fun (advectVel_abc_at_origin ν A B C) 0
    simpa [vec3_zero] using h
  have hp0 : dxPress (fun _ _ ↦ (0 : ℝ)) 0 0 0 = 0 := by
    simp [dxPress]
  rw [hadv, hp0] at hm
  apply hAB
  linarith

/-- **PDE Refusal Control 1 (`abc_zero_pressure_refused`):**
    Dropping pressure (`p ≡ 0`) from 3D Viscous ABC flow `(ν = 1, A = 1, B = 1, C = 0)` is
    refused by `IsClassicalNSSolutionOn3D` (`(u · ∇) u` is unbalanced!). -/
theorem abc_zero_pressure_refused :
    ¬ IsClassicalNSSolutionOn3D 1 (abcVelocity3D 1 1 1 0) (fun _ _ ↦ 0) (Set.Ici 0) :=
  abc_zero_pressure_refused_of_mul_ne_zero (by norm_num)

/-- Exact divergence `∇ · x = 3` of the linear compressible radial field `u(t, x) = x`. -/
theorem divVel_linear_id (t : ℝ) (x : Fin 3 → ℝ) :
    divVel (fun _ y ↦ y) t x = 3 := by
  have hcoord : ∀ j : Fin 3, dxVel (fun _ y ↦ y) t x j j = 1 := by
    intro j
    unfold dxVel
    have heq : (fun s : ℝ ↦ Function.update x j s j) = id :=
      funext fun s ↦ Function.update_self j s x
    rw [heq, deriv_id]
  simp only [divVel, Fin.sum_univ_three, hcoord]
  norm_num

/-- **PDE Refusal Control 2 (`compressible_linear_field_refused`):**
    The smooth linear field `u(t, x) = x` has `divVel = 3 ≠ 0`, so for EVERY viscosity `ν` and
    EVERY pressure field `p`, `IsClassicalNSSolutionOn3D ν (fun _ x ↦ x) p (Set.Ici 0)` is FALSE! -/
theorem compressible_linear_field_refused (ν : ℝ) (p : ℝ → (Fin 3 → ℝ) → ℝ) :
    ¬ IsClassicalNSSolutionOn3D ν (fun _ x ↦ x) p (Set.Ici 0) := by
  intro hsol
  have hd := hsol.div_free 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) 0
  rw [divVel_linear_id] at hd
  norm_num at hd

/-- **PDE Refusal Control 3 (`abc_wrong_viscosity_refused`):**
    Running `abcVelocity3D ν₁ 1 0 0` under a mismatched viscosity parameter `ν₂ ≠ ν₁` falsifies
    the viscous diffusion balance `∂_t u = ν₂ Δ u` at `(t, x) = (0, (0, 0, π/2))`. -/
theorem abc_wrong_viscosity_refused {ν₁ ν₂ : ℝ} (hne : ν₁ ≠ ν₂) :
    ¬ IsClassicalNSSolutionOn3D ν₂ (abcVelocity3D ν₁ 1 0 0) (abcPressure3D ν₁ 1 0 0) (Set.Ici 0) := by
  intro hsol
  let x₀ : Fin 3 → ℝ := ![0, 0, Real.pi / 2]
  have hm := hsol.momentum_pde 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) x₀ 0
  have hadv := advectVel_add_dxPress_abc ν₁ 1 0 0 0 x₀ 0
  rw [dtVel_abcVelocity3D, lapVel_abcVelocity3D] at hm
  have hu0 : abcVelocity3D ν₁ 1 0 0 0 x₀ 0 = 1 := by
    simp [abcVelocity3D, x₀, vec3_one, vec3_two, Real.sin_pi_div_two]
  rw [hu0] at hm
  apply hne
  linarith

end Aperanton.ConcreteNavierStokesPDE3D
