/-
  Aperanton/DivFreeSchwartzVortexRingDatum3D.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Module 8 (`NS-1`):
    Charles Fefferman CMI Statement (A) — Pointwise Divergence-Free 3D Schwartz Initial Data
    (`IncompressibleSchwartzDatum3D`), Sighted Compressible-Bump Unsolvability Control,
    Explicit 3D Vector-Potential Curl Swirling Vortex-Ring Family (`vortexRingVelocity3D A = ∇ × Ψ_A`),
    Strict Positivity of Initial Kinetic Energy `E_u(0) > 0` and Initial Enstrophy `E_ω(0) > 0`,
    and Explicit Constructive Inhabitation of BOTH the Non-Zero Subcritical Small-Data Regime
    (`T_ev < (3/4) * T_loc`) and the Supercritical Compact-Window Regime (`(3/4) * T_loc < T_ev`).

  Serves: `DOCS/III-DEKASTYLON-THE-CLAY-STANDARD-MICRO-OPEN-PROBLEMS-ACROSS-YANG-MILLS-BSD-NAVIER-STOKES-AND-MODULARITY-PREREGISTRATION.md` (`70669b0a34`), Row #8 (`NS-1`).

  WHAT THIS MODULE PROVES AND REFUSES:
    1. `ClayNavierStokesInitialData3D.h_div_free_fourier` in `ClayMillenniumSpecNavierStokes3D`
       omitted `u0` from its quantifier, admitting compressible Schwartz fields such as
       `compressibleBumpDatum3D ν hν` (`u0 = (streamBump3D, 0, 0)`) for which both
       `FeffermanGlobalSmoothSolution3D` and `FeffermanLocalSmoothSolution3D` are `IsEmpty`
       (`clayNavierStokesInitialData3D_admits_unsolvable_compressible_bump`).
       `IncompressibleSchwartzDatum3D` closes this gap by pairing `D : ClayNavierStokesInitialData3D`
       with genuine pointwise spatial incompressibility `∀ x : ℝ³, divVel u0 0 x = 0`.
    2. For every amplitude `A ∈ ℝ`, constructs the explicit compactly supported 3D Schwartz vector
       potential `vortexVectorPotential3D A = (A ψ, 0, A ψ) ∈ 𝓢(ℝ³, ℝ³)` (`ψ(x) = b(x₀) b(x₁) b(x₂)`
       supported in `[-2, 2]³`) and its 3-component curl velocity field `vortexRingVelocity3D A`:
         `u_{A,0}(x) = A b(x₀) b'(x₁) b(x₂)`,
         `u_{A,1}(x) = A (b(x₀) b(x₁) b'(x₂) - b'(x₀) b(x₁) b(x₂))`,
         `u_{A,2}(x) = -A b(x₀) b'(x₁) b(x₂)`.
       Proves `vortexRingVelocity3D A = ∇ × Ψ_A` everywhere (`vortexRingVelocity3D_eq_curl_potential`),
       all three spatial components are genuinely non-zero for `A ≠ 0` (`vortexRingVelocity3D_all_components_ne_zero`),
       and `∇ · u_A(x) = 0` holds everywhere on `ℝ³` (`divVel_vortexRingVelocity3D`), inhabiting
       `IncompressibleSchwartzDatum3D` via `vortexRingDatum ν hν A`.
    3. Computes the exact closed-form 3D vorticity `curlVel u_A = vortexRingVorticity3D A`, proves
       quadratic scaling `Eu(u_A) = A² Eu(u_1)` and `Eω(u_A) = A² Eω(u_1)`, and proves via the Mean
       Value Theorem (`exists_deriv_eq_slope`) and `integral_pos_of_integrable_nonneg_nonzero` that
       BOTH `0 < Eu(u_A)` AND `0 < Eω(u_A)` hold for every `A ≠ 0` (`vortexRing_energy_and_enstrophy_pos`).
    4. For ANY `ν > 0`, `C_str > 0`, `K > 0`, constructs explicit rational-formula amplitudes
       `subcriticalVortexAmplitude ν C_str K > 0` and `supercriticalVortexAmplitude ν C_str K > 0`
       such that:
       - `vortexRingDatum ν hν (subcriticalVortexAmplitude ν C_str K)` is strictly non-zero
         (`0 < Eu_0`, `0 < Eω_0`), strictly inside the critical action-enstrophy gate
         (`4 C_str² √(Eu_0 Eω_0) < ν²`), and satisfies `T_ev < (3/4) * T_loc` (discharging
         `small_data_fefferman_global_smooth_3d` on its positive non-quiescent branch!);
       - `vortexRingDatum ν hν (supercriticalVortexAmplitude ν C_str K)` satisfies
         `(3/4) * T_loc < T_loc < T_ev` AND `ν² < 4 C_str² √(Eu_0 Eω_0)` (proving
         `CompactWindowBKMWitness3D` is genuinely non-vacuous on divergence-free 3D Schwartz data!).

  Law 51 Scope: Unconditional real-calculus and Lebesgue-integration constructions of smooth
  divergence-free initial data across subcritical and supercritical regimes; supercritical
  compact-window `[3/4 T_loc, T_ev]` Navier–Stokes regularity remains an explicit typed hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ClayMillenniumSpecNavierStokes3D
public import Aperanton.Lane4ClayNavierStokesClosure
public import Aperanton.ConcreteNavierStokesPDE3D
public import Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D
public import Aperanton.NavierStokesCompactWindowResolution3D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.DivFreeSchwartzVortexRingDatum3D

open MeasureTheory Filter Topology
open scoped ContDiff
open Aperanton.ClayMillenniumSpecNavierStokes3D
open Aperanton.Lane4ClayNavierStokesClosure
open Aperanton.ConcreteNavierStokesPDE3D
open Aperanton.NavierStokesKatoFujitaAndLeiLinPDE3D
open Aperanton.NavierStokesCompactWindowResolution3D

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

/-! ## Section 1. Genuine Pointwise Divergence-Free Clay Initial Data (`IncompressibleSchwartzDatum3D`)
    & Compactly Supported 1D/3D Tensor-Product Schwartz Infrastructure -/

/-- Fefferman CMI Statement (A) genuinely incompressible 3D Schwartz initial datum:
    bundles `D : ClayNavierStokesInitialData3D` (`u₀ ∈ 𝓢(ℝ³, ℝ³)`, `ν > 0`, `f ≡ 0`) together with
    pointwise spatial divergence-freeness `∀ x : ℝ³, (∇ · u₀)(x) = 0`. -/
structure IncompressibleSchwartzDatum3D where
  D : ClayNavierStokesInitialData3D
  h_div_zero : ∀ x : Fin 3 → ℝ, divVel (fun _ y i ↦ D.u0 i y) 0 x = 0

/-- Underlying `ClayNavierStokesInitialData3D` projection of an `IncompressibleSchwartzDatum3D`. -/
abbrev IncompressibleSchwartzDatum3D.toData (I : IncompressibleSchwartzDatum3D) :
    ClayNavierStokesInitialData3D := I.D

/-- Quiescent zero-velocity datum `u₀ ≡ 0` lifted to `IncompressibleSchwartzDatum3D`. -/
noncomputable def quiescentIncompressibleDatum3D (ν : ℝ) (hν : 0 < ν) :
    IncompressibleSchwartzDatum3D where
  D := quiescentDatum3D ν hν
  h_div_zero := fun _ ↦ by simp [divVel, dxVel, quiescentDatum3D]

/-- Any `ClayNavierStokesInitialData3D` failing `∇ · u₀(x₀) = 0` at a single point `x₀ ∈ ℝ³`
    admits NO global or local Fefferman smooth solution, and cannot lift to
    `IncompressibleSchwartzDatum3D`. -/
theorem compressibleDatum_has_no_fefferman_solution
    (D : ClayNavierStokesInitialData3D) {x₀ : Fin 3 → ℝ}
    (h_not_div : divVel (fun _ y i ↦ D.u0 i y) 0 x₀ ≠ 0) :
    IsEmpty (FeffermanGlobalSmoothSolution3D D) ∧
    (∀ T : ℝ, IsEmpty (FeffermanLocalSmoothSolution3D D T)) ∧
    ¬ ∃ I : IncompressibleSchwartzDatum3D, I.D = D := by
  refine ⟨⟨fun S ↦ h_not_div ?_⟩, fun T ↦ ⟨fun S ↦ h_not_div ?_⟩, ?_⟩
  · have h0 := S.is_solution.div_free 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) x₀
    have heq : divVel S.u 0 x₀ = divVel (fun _ y i ↦ D.u0 i y) 0 x₀ := by
      unfold divVel dxVel
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn : (fun s : ℝ ↦ S.u 0 (Function.update x₀ j s) j) =
          fun s : ℝ ↦ D.u0 j (Function.update x₀ j s) :=
        funext fun s ↦ S.init_eq (Function.update x₀ j s) j
      rw [hfn]
    exact heq.symm.trans h0
  · have h0 := S.is_solution.div_free 0 ⟨le_rfl, S.hT_pos⟩ x₀
    have heq : divVel S.u 0 x₀ = divVel (fun _ y i ↦ D.u0 i y) 0 x₀ := by
      unfold divVel dxVel
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn : (fun s : ℝ ↦ S.u 0 (Function.update x₀ j s) j) =
          fun s : ℝ ↦ D.u0 j (Function.update x₀ j s) :=
        funext fun s ↦ S.init_eq (Function.update x₀ j s) j
      rw [hfn]
    exact heq.symm.trans h0
  · rintro ⟨I, rfl⟩
    exact h_not_div (I.h_div_zero x₀)

/-- Explicit 1D smooth compactly supported radial bump on `ℝ` with inner radius `1` and outer
    support radius `2` (`b0 ≡ 1` on `[-1, 1]`, `b0 ≡ 0` outside `(-2, 2)`). -/
def radialBump1D2 : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

/-- Base 1D `C_c^∞(ℝ)` profile `b0(s) = radialBump1D2(s)`. -/
noncomputable def b0 (s : ℝ) : ℝ := radialBump1D2 s

/-- First derivative `b1(s) = b0'(s) ∈ C_c^∞(ℝ)`. -/
noncomputable def b1 (s : ℝ) : ℝ := deriv b0 s

/-- Second derivative `b2(s) = b0''(s) ∈ C_c^∞(ℝ)`. -/
noncomputable def b2 (s : ℝ) : ℝ := deriv b1 s

theorem b0_contDiff : ContDiff ℝ ∞ b0 := radialBump1D2.contDiff

theorem b0_differentiable : Differentiable ℝ b0 :=
  (contDiff_infty_iff_deriv.mp b0_contDiff).1

theorem b1_contDiff : ContDiff ℝ ∞ b1 :=
  (contDiff_infty_iff_deriv.mp b0_contDiff).2

theorem b1_differentiable : Differentiable ℝ b1 :=
  (contDiff_infty_iff_deriv.mp b1_contDiff).1

theorem b2_contDiff : ContDiff ℝ ∞ b2 :=
  (contDiff_infty_iff_deriv.mp b1_contDiff).2

theorem b2_differentiable : Differentiable ℝ b2 :=
  (contDiff_infty_iff_deriv.mp b2_contDiff).1

theorem b0_one_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) : b0 s = 1 := by
  unfold b0
  apply ContDiffBump.one_of_mem_closedBall
  simpa [radialBump1D2, Metric.mem_closedBall, Real.dist_eq] using hs

theorem b0_zero_of_two_le_abs {s : ℝ} (hs : 2 ≤ |s|) : b0 s = 0 := by
  unfold b0
  apply ContDiffBump.zero_of_le_dist
  simpa [radialBump1D2, Real.dist_eq] using hs

theorem b0_at_zero : b0 0 = 1 :=
  b0_one_of_abs_le_one (by norm_num)

theorem b0_at_three : b0 3 = 0 :=
  b0_zero_of_two_le_abs (by norm_num)

theorem b1_at_zero : b1 0 = 0 := by
  unfold b1
  have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
  have hev : b0 =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds (by norm_num : |(0 : ℝ)| < 1)] with s hs
    exact b0_one_of_abs_le_one (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

theorem exists_b1_eq_neg_third : ∃ s₀ ∈ Set.Ioo (0 : ℝ) 3, b1 s₀ = -1 / 3 ∧ b1 s₀ ≠ 0 := by
  obtain ⟨s₀, hs₀, hd⟩ := exists_deriv_eq_slope b0 (by norm_num : (0 : ℝ) < 3)
    b0_differentiable.continuous.continuousOn b0_differentiable.differentiableOn
  have hval : b1 s₀ = -1 / 3 := by
    change deriv b0 s₀ = -1 / 3
    rw [hd, b0_at_three, b0_at_zero]
    norm_num
  exact ⟨s₀, hs₀, hval, by rw [hval]; norm_num⟩

private lemma deriv_supp_of_supp {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ s : ℝ, f s ≠ 0 → |s| ≤ r) :
    ∀ s : ℝ, deriv f s ≠ 0 → |s| ≤ r := by
  intro s hs
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen {v : ℝ | r < |v|} := isOpen_lt continuous_const continuous_abs
  have hev : f =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hgt] with v hv
    by_contra hne
    exact not_le_of_gt hv (hf v hne)
  apply hs
  rw [hev.deriv_eq, deriv_const]

theorem b0_supp {s : ℝ} (hs : b0 s ≠ 0) : |s| ≤ 2 := by
  by_contra hgt
  push Not at hgt
  exact hs (b0_zero_of_two_le_abs hgt.le)

theorem b1_supp {s : ℝ} (hs : b1 s ≠ 0) : |s| ≤ 2 :=
  deriv_supp_of_supp (fun _ h ↦ b0_supp h) s hs

theorem b2_supp {s : ℝ} (hs : b2 s ≠ 0) : |s| ≤ 2 :=
  deriv_supp_of_supp (fun _ h ↦ b1_supp h) s hs

/-- Separable 3D product `f(x₀) * g(x₁) * h(x₂)` on `ℝ³`. -/
noncomputable def prod3Raw (f g h : ℝ → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  f (x 0) * g (x 1) * h (x 2)

theorem prod3Raw_contDiff {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (prod3Raw f g h) := by
  have hx0 : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ f (x 0)) :=
    hf.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ g (x 1)) :=
    hg.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
  have hx2 : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ h (x 2)) :=
    hh.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
  exact (hx0.mul hx1).mul hx2

private lemma prod3Raw_zero_of_coord_gt {f g h : ℝ → ℝ}
    (hf : ∀ s, f s ≠ 0 → |s| ≤ 2)
    (hg : ∀ s, g s ≠ 0 → |s| ≤ 2)
    (hh : ∀ s, h s ≠ 0 → |s| ≤ 2)
    {x : Fin 3 → ℝ} {k : Fin 3} (hk : 2 < |x k|) :
    prod3Raw f g h x = 0 := by
  fin_cases k <;> simp only [fin3_mk0, fin3_mk1, fin3_mk2] at hk
  · have hz : f (x 0) = 0 := by
      by_contra hne
      exact not_le_of_gt hk (hf (x 0) hne)
    simp [prod3Raw, hz]
  · have hz : g (x 1) = 0 := by
      by_contra hne
      exact not_le_of_gt hk (hg (x 1) hne)
    simp [prod3Raw, hz]
  · have hz : h (x 2) = 0 := by
      by_contra hne
      exact not_le_of_gt hk (hh (x 2) hne)
    simp [prod3Raw, hz]

theorem prod3Raw_hasCompactSupport {f g h : ℝ → ℝ}
    (hf : ∀ s, f s ≠ 0 → |s| ≤ 2)
    (hg : ∀ s, g s ≠ 0 → |s| ≤ 2)
    (hh : ∀ s, h s ≠ 0 → |s| ≤ 2) :
    HasCompactSupport (prod3Raw f g h) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin 3 → ℝ) 2) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
  intro k
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  by_contra hgt
  push Not at hgt
  exact hx (prod3Raw_zero_of_coord_gt hf hg hh hgt)

/-- Separable 3D Schwartz test function `f(x₀) g(x₁) h(x₂) ∈ 𝓢(ℝ³, ℝ)` built from three `C_c^∞(ℝ)`
    factors supported in `[-2, 2]`. -/
noncomputable def prod3Schwartz (f g h : ℝ → ℝ)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) (hhs : ContDiff ℝ ∞ h)
    (hfc : ∀ s, f s ≠ 0 → |s| ≤ 2)
    (hgc : ∀ s, g s ≠ 0 → |s| ≤ 2)
    (hhc : ∀ s, h s ≠ 0 → |s| ≤ 2) :
    SchwartzMap (Fin 3 → ℝ) ℝ :=
  (prod3Raw_hasCompactSupport hfc hgc hhc).toSchwartzMap (prod3Raw_contDiff hfs hgs hhs)

@[simp] theorem prod3Schwartz_apply (f g h : ℝ → ℝ)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) (hhs : ContDiff ℝ ∞ h)
    (hfc : ∀ s, f s ≠ 0 → |s| ≤ 2)
    (hgc : ∀ s, g s ≠ 0 → |s| ≤ 2)
    (hhc : ∀ s, h s ≠ 0 → |s| ≤ 2)
    (x : Fin 3 → ℝ) :
    prod3Schwartz f g h hfs hgs hhs hfc hgc hhc x = prod3Raw f g h x := rfl

private lemma deriv_prod3Raw_0 {f g h : ℝ → ℝ} (hf : Differentiable ℝ f) (x : Fin 3 → ℝ) :
    deriv (fun s : ℝ ↦ prod3Raw f g h (Function.update x 0 s)) (x 0) =
      prod3Raw (deriv f) g h x := by
  have hfn : (fun s : ℝ ↦ prod3Raw f g h (Function.update x 0 s)) =
      fun s : ℝ ↦ f s * (g (x 1) * h (x 2)) := by
    ext s
    simp only [prod3Raw, Function.update_self, upd_0_1, upd_0_2, mul_assoc]
  rw [hfn]
  have hd := ((hf (x 0)).hasDerivAt.mul_const (g (x 1) * h (x 2))).deriv
  rw [hd]
  simp [prod3Raw, mul_assoc]

private lemma deriv_prod3Raw_1 {f g h : ℝ → ℝ} (hg : Differentiable ℝ g) (x : Fin 3 → ℝ) :
    deriv (fun s : ℝ ↦ prod3Raw f g h (Function.update x 1 s)) (x 1) =
      prod3Raw f (deriv g) h x := by
  have hfn : (fun s : ℝ ↦ prod3Raw f g h (Function.update x 1 s)) =
      fun s : ℝ ↦ g s * (f (x 0) * h (x 2)) := by
    ext s
    simp only [prod3Raw, Function.update_self, upd_1_0, upd_1_2]
    ring
  rw [hfn]
  have hd := ((hg (x 1)).hasDerivAt.mul_const (f (x 0) * h (x 2))).deriv
  rw [hd]
  dsimp [prod3Raw]
  ring

private lemma deriv_prod3Raw_2 {f g h : ℝ → ℝ} (hh : Differentiable ℝ h) (x : Fin 3 → ℝ) :
    deriv (fun s : ℝ ↦ prod3Raw f g h (Function.update x 2 s)) (x 2) =
      prod3Raw f g (deriv h) x := by
  have hfn : (fun s : ℝ ↦ prod3Raw f g h (Function.update x 2 s)) =
      fun s : ℝ ↦ (f (x 0) * g (x 1)) * h s := by
    ext s
    simp only [prod3Raw, Function.update_self, upd_2_0, upd_2_1]
  rw [hfn]
  have hd := ((hh (x 2)).hasDerivAt.const_mul (f (x 0) * g (x 1))).deriv
  rw [hd]
  rfl

/-- Base 3D scalar stream bump `ψ(x) = b0(x₀) b0(x₁) b0(x₂) ∈ 𝓢(ℝ³, ℝ)`. -/
noncomputable def streamBump3D : SchwartzMap (Fin 3 → ℝ) ℝ :=
  prod3Schwartz b0 b0 b0 b0_contDiff b0_contDiff b0_contDiff
    (fun _ ↦ b0_supp) (fun _ ↦ b0_supp) (fun _ ↦ b0_supp)

/-- Compressible Schwartz datum `(streamBump3D, 0, 0)` inhabiting `ClayNavierStokesInitialData3D`. -/
noncomputable def compressibleBumpDatum3D (ν : ℝ) (hν : 0 < ν) :
    ClayNavierStokesInitialData3D where
  u0 := ![streamBump3D, 0, 0]
  ν := ν
  hν_pos := hν
  h_div_free_fourier := fun ξ v hξ hdiv ↦ (lerayFourierProjector_properties ξ v hξ).2.2.2 hdiv

/-- **Sighted Clay Specification Control (`clayNavierStokesInitialData3D_admits_unsolvable_compressible_bump`):**
    Because `ClayNavierStokesInitialData3D.h_div_free_fourier` forgot to mention `u0`, for EVERY
    viscosity `ν > 0` the smooth compactly supported datum `compressibleBumpDatum3D ν hν` inhabits
    `ClayNavierStokesInitialData3D` yet has `∇ · u₀ ≠ 0`, making `FeffermanGlobalSmoothSolution3D`
    and `FeffermanLocalSmoothSolution3D` `IsEmpty`! -/
theorem clayNavierStokesInitialData3D_admits_unsolvable_compressible_bump {ν : ℝ} (hν : 0 < ν) :
    (compressibleBumpDatum3D ν hν).ν = ν ∧
    (∃ x₀ : Fin 3 → ℝ,
      divVel (fun _ y i ↦ (compressibleBumpDatum3D ν hν).u0 i y) 0 x₀ ≠ 0) ∧
    IsEmpty (FeffermanGlobalSmoothSolution3D (compressibleBumpDatum3D ν hν)) ∧
    (∀ T : ℝ, IsEmpty (FeffermanLocalSmoothSolution3D (compressibleBumpDatum3D ν hν) T)) ∧
    (¬ ∃ I : IncompressibleSchwartzDatum3D, I.D = compressibleBumpDatum3D ν hν) ∧
    ¬ ∀ D : ClayNavierStokesInitialData3D, Nonempty (FeffermanGlobalSmoothSolution3D D) := by
  obtain ⟨s₀, _hs₀, _hb1_eq, hb1_ne⟩ := exists_b1_eq_neg_third
  let x₀ : Fin 3 → ℝ := ![s₀, 0, 0]
  have hdiv_x₀ : divVel (fun _ y i ↦ (compressibleBumpDatum3D ν hν).u0 i y) 0 x₀ = b1 s₀ := by
    unfold divVel dxVel compressibleBumpDatum3D
    rw [Fin.sum_univ_three]
    have hd0 : deriv (fun s : ℝ ↦ (![streamBump3D, 0, 0] : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) 0
        (Function.update x₀ 0 s)) (x₀ 0) = b1 s₀ := by
      simp only [vec3_zero, streamBump3D, prod3Schwartz_apply]
      rw [deriv_prod3Raw_0 b0_differentiable x₀]
      simp only [x₀, prod3Raw, vec3_zero, vec3_one, vec3_two, b0_at_zero, mul_one]
      rfl
    have hd1 : deriv (fun s : ℝ ↦ (![streamBump3D, 0, 0] : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) 1
        (Function.update x₀ 1 s)) (x₀ 1) = 0 := by
      simp only [vec3_one, zero_apply, deriv_const]
    have hd2 : deriv (fun s : ℝ ↦ (![streamBump3D, 0, 0] : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) 2
        (Function.update x₀ 2 s)) (x₀ 2) = 0 := by
      simp only [vec3_two, zero_apply, deriv_const]
    rw [hd0, hd1, hd2, add_zero, add_zero]
  have hdiv_ne : divVel (fun _ y i ↦ (compressibleBumpDatum3D ν hν).u0 i y) 0 x₀ ≠ 0 := by
    rw [hdiv_x₀]
    exact hb1_ne
  obtain ⟨hg_emp, hl_emp, hno_lift⟩ :=
    compressibleDatum_has_no_fefferman_solution (compressibleBumpDatum3D ν hν) hdiv_ne
  refine ⟨rfl, ⟨x₀, hdiv_ne⟩, hg_emp, hl_emp, hno_lift, fun hall ↦ ?_⟩
  obtain ⟨S⟩ := hall (compressibleBumpDatum3D ν hν)
  exact hg_emp.false S

/-! ## Section 2. Explicit 3D Schwartz Vector Potential `Ψ_A` & Swirling Curl Vortex Ring
    `vortexRingVelocity3D A = ∇ × Ψ_A` (`IncompressibleSchwartzDatum3D`) -/

noncomputable def mode010 : SchwartzMap (Fin 3 → ℝ) ℝ :=
  prod3Schwartz b0 b1 b0 b0_contDiff b1_contDiff b0_contDiff
    (fun _ ↦ b0_supp) (fun _ ↦ b1_supp) (fun _ ↦ b0_supp)

noncomputable def mode001 : SchwartzMap (Fin 3 → ℝ) ℝ :=
  prod3Schwartz b0 b0 b1 b0_contDiff b0_contDiff b1_contDiff
    (fun _ ↦ b0_supp) (fun _ ↦ b0_supp) (fun _ ↦ b1_supp)

noncomputable def mode100 : SchwartzMap (Fin 3 → ℝ) ℝ :=
  prod3Schwartz b1 b0 b0 b1_contDiff b0_contDiff b0_contDiff
    (fun _ ↦ b1_supp) (fun _ ↦ b0_supp) (fun _ ↦ b0_supp)

/-- Compactly supported 3D Schwartz vector potential `Ψ_A(x) = (A ψ(x), 0, A ψ(x)) ∈ 𝓢(ℝ³, ℝ³)`
    where `ψ(x) = b0(x₀) b0(x₁) b0(x₂)`. -/
noncomputable def vortexVectorPotential3D (A : ℝ) : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ :=
  ![A • streamBump3D, 0, A • streamBump3D]

/-- Explicit 3-component 3D swirling curl vortex-ring initial velocity `u_A ∈ 𝓢(ℝ³, ℝ³)`:
    `u_A(x) = (A b0(x₀) b1(x₁) b0(x₂), A (b0(x₀) b0(x₁) b1(x₂) - b1(x₀) b0(x₁) b0(x₂)), -A b0(x₀) b1(x₁) b0(x₂))`. -/
noncomputable def vortexRingVelocity3D (A : ℝ) : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ :=
  ![A • mode010, A • (mode001 - mode100), (-A) • mode010]

@[simp] theorem vortexRingVelocity3D_zero_coord (A : ℝ) (x : Fin 3 → ℝ) :
    vortexRingVelocity3D A 0 x = A * prod3Raw b0 b1 b0 x := by
  simp only [vortexRingVelocity3D, vec3_zero, smul_apply, smul_eq_mul, mode010, prod3Schwartz_apply]

@[simp] theorem vortexRingVelocity3D_one_coord (A : ℝ) (x : Fin 3 → ℝ) :
    vortexRingVelocity3D A 1 x = A * (prod3Raw b0 b0 b1 x - prod3Raw b1 b0 b0 x) := by
  simp only [vortexRingVelocity3D, vec3_one, smul_apply, sub_apply, smul_eq_mul,
    mode001, mode100, prod3Schwartz_apply]

@[simp] theorem vortexRingVelocity3D_two_coord (A : ℝ) (x : Fin 3 → ℝ) :
    vortexRingVelocity3D A 2 x = -A * prod3Raw b0 b1 b0 x := by
  simp only [vortexRingVelocity3D, vec3_two, smul_apply, smul_eq_mul, mode010, prod3Schwartz_apply]

/-- Exact linear homogeneity `u_A = A • u_1` across all components and points `x ∈ ℝ³`. -/
theorem vortexRingVelocity3D_smul_one (A : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    vortexRingVelocity3D A i x = A * vortexRingVelocity3D 1 i x := by
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2,
      vortexRingVelocity3D_zero_coord, vortexRingVelocity3D_one_coord,
      vortexRingVelocity3D_two_coord] <;>
    ring

/-- Compact support of `vortexRingVelocity3D A` inside the cube `[-2, 2]³ ⊂ ℝ³`:
    if `2 < |x k|` for any coordinate `k : Fin 3`, all three components vanish. -/
theorem vortexRingVelocity3D_zero_outside_cube (A : ℝ) {x : Fin 3 → ℝ} {k : Fin 3}
    (hk : 2 < |x k|) (i : Fin 3) :
    vortexRingVelocity3D A i x = 0 := by
  have hz010 := prod3Raw_zero_of_coord_gt (fun _ ↦ b0_supp) (fun _ ↦ b1_supp) (fun _ ↦ b0_supp) hk
  have hz001 := prod3Raw_zero_of_coord_gt (fun _ ↦ b0_supp) (fun _ ↦ b0_supp) (fun _ ↦ b1_supp) hk
  have hz100 := prod3Raw_zero_of_coord_gt (fun _ ↦ b1_supp) (fun _ ↦ b0_supp) (fun _ ↦ b0_supp) hk
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2,
      vortexRingVelocity3D_zero_coord, vortexRingVelocity3D_one_coord,
      vortexRingVelocity3D_two_coord, hz010, hz001, hz100, sub_zero, mul_zero]

/-- **Vector-Potential Curl Representation (`vortexRingVelocity3D_eq_curl_potential`):**
    `vortexRingVelocity3D A` equals the exact 3D curl `∇ × Ψ_A` of the Schwartz vector potential
    `vortexVectorPotential3D A` everywhere on `ℝ³`! -/
theorem vortexRingVelocity3D_eq_curl_potential (A : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    vortexRingVelocity3D A i x =
      curlVel (fun _ y k ↦ vortexVectorPotential3D A k y) 0 x i := by
  have hd_stream_0 : deriv (fun s : ℝ ↦ A * prod3Raw b0 b0 b0 (Function.update x 0 s)) (x 0) =
      A * prod3Raw b1 b0 b0 x := by
    have hd := (((b0_differentiable (x 0)).hasDerivAt.mul_const (b0 (x 1) * b0 (x 2))).const_mul A).deriv
    have hfn : (fun s : ℝ ↦ A * prod3Raw b0 b0 b0 (Function.update x 0 s)) =
        fun s : ℝ ↦ A * (b0 s * (b0 (x 1) * b0 (x 2))) := by
      ext s; simp [prod3Raw, Function.update_self, upd_0_1, upd_0_2, mul_assoc]
    rw [hfn, hd]
    dsimp [prod3Raw, b1]; ring
  have hd_stream_1 : deriv (fun s : ℝ ↦ A * prod3Raw b0 b0 b0 (Function.update x 1 s)) (x 1) =
      A * prod3Raw b0 b1 b0 x := by
    have hd := (((b0_differentiable (x 1)).hasDerivAt.mul_const (b0 (x 0) * b0 (x 2))).const_mul A).deriv
    have hfn : (fun s : ℝ ↦ A * prod3Raw b0 b0 b0 (Function.update x 1 s)) =
        fun s : ℝ ↦ A * (b0 s * (b0 (x 0) * b0 (x 2))) := by
      ext s; simp only [prod3Raw, Function.update_self, upd_1_0, upd_1_2]; ring
    rw [hfn, hd]
    dsimp [prod3Raw, b1]; ring
  have hd_stream_2 : deriv (fun s : ℝ ↦ A * prod3Raw b0 b0 b0 (Function.update x 2 s)) (x 2) =
      A * prod3Raw b0 b0 b1 x := by
    have hd := (((b0_differentiable (x 2)).hasDerivAt.const_mul (b0 (x 0) * b0 (x 1))).const_mul A).deriv
    have hfn : (fun s : ℝ ↦ A * prod3Raw b0 b0 b0 (Function.update x 2 s)) =
        fun s : ℝ ↦ A * ((b0 (x 0) * b0 (x 1)) * b0 s) := by
      ext s; simp only [prod3Raw, Function.update_self, upd_2_0, upd_2_1]
    rw [hfn, hd]
    dsimp [prod3Raw, b1]
  fin_cases i
  · simp only [fin3_mk0, vortexRingVelocity3D_zero_coord, curlVel, dxVel,
      vortexVectorPotential3D, vec3_zero, vec3_one, vec3_two,
      smul_apply, zero_apply, smul_eq_mul,
      streamBump3D, prod3Schwartz_apply, deriv_const, sub_zero]
    exact hd_stream_1.symm
  · simp only [fin3_mk1, vortexRingVelocity3D_one_coord, curlVel, dxVel,
      vortexVectorPotential3D, vec3_zero, vec3_one, vec3_two,
      smul_apply, zero_apply, smul_eq_mul,
      streamBump3D, prod3Schwartz_apply]
    rw [hd_stream_2, hd_stream_0]
    ring
  · simp only [fin3_mk2, vortexRingVelocity3D_two_coord, curlVel, dxVel,
      vortexVectorPotential3D, vec3_zero, vec3_one, vec3_two,
      smul_apply, zero_apply, smul_eq_mul,
      streamBump3D, prod3Schwartz_apply, deriv_const, zero_sub]
    rw [hd_stream_1]
    ring

/-- Exact Jacobian entries `∂_{x_j} u_{A, i}(x)` of `vortexRingVelocity3D A` at every `x ∈ ℝ³`. -/
noncomputable def vortexRingJacobian3D (A : ℝ) (x : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![A * prod3Raw b1 b1 b0 x,
      A * (prod3Raw b1 b0 b1 x - prod3Raw b2 b0 b0 x),
      -A * prod3Raw b1 b1 b0 x],
    ![A * prod3Raw b0 b2 b0 x,
      A * (prod3Raw b0 b1 b1 x - prod3Raw b1 b1 b0 x),
      -A * prod3Raw b0 b2 b0 x],
    ![A * prod3Raw b0 b1 b1 x,
      A * (prod3Raw b0 b0 b2 x - prod3Raw b1 b0 b1 x),
      -A * prod3Raw b0 b1 b1 x]]

private lemma deriv_const_mul_sub {u v : ℝ → ℝ} {z : ℝ} (A : ℝ)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    deriv (fun s : ℝ ↦ A * (u s - v s)) z = A * (deriv u z - deriv v z) :=
  ((hu.hasDerivAt.sub hv.hasDerivAt).const_mul A).deriv

/-- Evaluation of all nine spatial first partial derivatives `dxVel` of `vortexRingVelocity3D A`. -/
theorem dxVel_vortexRingVelocity3D (A t : ℝ) (x : Fin 3 → ℝ) (j i : Fin 3) :
    dxVel (fun _ y k ↦ vortexRingVelocity3D A k y) t x j i =
      vortexRingJacobian3D A x j i := by
  fin_cases j <;> fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, dxVel, vortexRingJacobian3D,
      vec3_zero, vec3_one, vec3_two,
      vortexRingVelocity3D_zero_coord, vortexRingVelocity3D_one_coord,
      vortexRingVelocity3D_two_coord]
  · have h := (deriv_prod3Raw_0 (g := b1) (h := b0) b0_differentiable x)
    have hmul : deriv (fun s : ℝ ↦ A * prod3Raw b0 b1 b0 (Function.update x 0 s)) (x 0) =
        A * deriv (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 0 s)) (x 0) :=
      deriv_const_mul A (by
        have hfn : (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 0 s)) =
            fun s : ℝ ↦ b0 s * (b1 (x 1) * b0 (x 2)) := by
          ext s; simp [prod3Raw, Function.update_self, upd_0_1, upd_0_2, mul_assoc]
        rw [hfn]
        exact (b0_differentiable (x 0)).mul_const _)
    rw [hmul, h]; rfl
  · have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ prod3Raw b0 b0 b1 (Function.update x 0 s)) (x 0) := by
      have hfn : (fun s : ℝ ↦ prod3Raw b0 b0 b1 (Function.update x 0 s)) =
          fun s : ℝ ↦ b0 s * (b0 (x 1) * b1 (x 2)) := by
        ext s; simp [prod3Raw, Function.update_self, upd_0_1, upd_0_2, mul_assoc]
      rw [hfn]; exact (b0_differentiable (x 0)).mul_const _
    have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ prod3Raw b1 b0 b0 (Function.update x 0 s)) (x 0) := by
      have hfn : (fun s : ℝ ↦ prod3Raw b1 b0 b0 (Function.update x 0 s)) =
          fun s : ℝ ↦ b1 s * (b0 (x 1) * b0 (x 2)) := by
        ext s; simp [prod3Raw, Function.update_self, upd_0_1, upd_0_2, mul_assoc]
      rw [hfn]; exact (b1_differentiable (x 0)).mul_const _
    rw [deriv_const_mul_sub A hd1 hd2,
      deriv_prod3Raw_0 b0_differentiable x, deriv_prod3Raw_0 b1_differentiable x]
    rfl
  · have h := (deriv_prod3Raw_0 (g := b1) (h := b0) b0_differentiable x)
    have hmul : deriv (fun s : ℝ ↦ -A * prod3Raw b0 b1 b0 (Function.update x 0 s)) (x 0) =
        -A * deriv (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 0 s)) (x 0) :=
      deriv_const_mul (-A) (by
        have hfn : (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 0 s)) =
            fun s : ℝ ↦ b0 s * (b1 (x 1) * b0 (x 2)) := by
          ext s; simp [prod3Raw, Function.update_self, upd_0_1, upd_0_2, mul_assoc]
        rw [hfn]
        exact (b0_differentiable (x 0)).mul_const _)
    rw [hmul, h]; rfl
  · have h := (deriv_prod3Raw_1 (f := b0) (h := b0) b1_differentiable x)
    have hmul : deriv (fun s : ℝ ↦ A * prod3Raw b0 b1 b0 (Function.update x 1 s)) (x 1) =
        A * deriv (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 1 s)) (x 1) :=
      deriv_const_mul A (by
        have hfn : (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 1 s)) =
            fun s : ℝ ↦ b1 s * (b0 (x 0) * b0 (x 2)) := by
          ext s; simp only [prod3Raw, Function.update_self, upd_1_0, upd_1_2]; ring
        rw [hfn]
        exact (b1_differentiable (x 1)).mul_const _)
    rw [hmul, h]; rfl
  · have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ prod3Raw b0 b0 b1 (Function.update x 1 s)) (x 1) := by
      have hfn : (fun s : ℝ ↦ prod3Raw b0 b0 b1 (Function.update x 1 s)) =
          fun s : ℝ ↦ b0 s * (b0 (x 0) * b1 (x 2)) := by
        ext s; simp only [prod3Raw, Function.update_self, upd_1_0, upd_1_2]; ring
      rw [hfn]; exact (b0_differentiable (x 1)).mul_const _
    have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ prod3Raw b1 b0 b0 (Function.update x 1 s)) (x 1) := by
      have hfn : (fun s : ℝ ↦ prod3Raw b1 b0 b0 (Function.update x 1 s)) =
          fun s : ℝ ↦ b0 s * (b1 (x 0) * b0 (x 2)) := by
        ext s; simp only [prod3Raw, Function.update_self, upd_1_0, upd_1_2]; ring
      rw [hfn]; exact (b0_differentiable (x 1)).mul_const _
    rw [deriv_const_mul_sub A hd1 hd2,
      deriv_prod3Raw_1 b0_differentiable x, deriv_prod3Raw_1 b0_differentiable x]
    rfl
  · have h := (deriv_prod3Raw_1 (f := b0) (h := b0) b1_differentiable x)
    have hmul : deriv (fun s : ℝ ↦ -A * prod3Raw b0 b1 b0 (Function.update x 1 s)) (x 1) =
        -A * deriv (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 1 s)) (x 1) :=
      deriv_const_mul (-A) (by
        have hfn : (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 1 s)) =
            fun s : ℝ ↦ b1 s * (b0 (x 0) * b0 (x 2)) := by
          ext s; simp only [prod3Raw, Function.update_self, upd_1_0, upd_1_2]; ring
        rw [hfn]
        exact (b1_differentiable (x 1)).mul_const _)
    rw [hmul, h]; rfl
  · have h := (deriv_prod3Raw_2 (f := b0) (g := b1) b0_differentiable x)
    have hmul : deriv (fun s : ℝ ↦ A * prod3Raw b0 b1 b0 (Function.update x 2 s)) (x 2) =
        A * deriv (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 2 s)) (x 2) :=
      deriv_const_mul A (by
        have hfn : (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 2 s)) =
            fun s : ℝ ↦ (b0 (x 0) * b1 (x 1)) * b0 s := by
          ext s; simp only [prod3Raw, Function.update_self, upd_2_0, upd_2_1]
        rw [hfn]
        exact (b0_differentiable (x 2)).const_mul _)
    rw [hmul, h]; rfl
  · have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ prod3Raw b0 b0 b1 (Function.update x 2 s)) (x 2) := by
      have hfn : (fun s : ℝ ↦ prod3Raw b0 b0 b1 (Function.update x 2 s)) =
          fun s : ℝ ↦ (b0 (x 0) * b0 (x 1)) * b1 s := by
        ext s; simp only [prod3Raw, Function.update_self, upd_2_0, upd_2_1]
      rw [hfn]; exact (b1_differentiable (x 2)).const_mul _
    have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ prod3Raw b1 b0 b0 (Function.update x 2 s)) (x 2) := by
      have hfn : (fun s : ℝ ↦ prod3Raw b1 b0 b0 (Function.update x 2 s)) =
          fun s : ℝ ↦ (b1 (x 0) * b0 (x 1)) * b0 s := by
        ext s; simp only [prod3Raw, Function.update_self, upd_2_0, upd_2_1]
      rw [hfn]; exact (b0_differentiable (x 2)).const_mul _
    rw [deriv_const_mul_sub A hd1 hd2,
      deriv_prod3Raw_2 b1_differentiable x, deriv_prod3Raw_2 b0_differentiable x]
    rfl
  · have h := (deriv_prod3Raw_2 (f := b0) (g := b1) b0_differentiable x)
    have hmul : deriv (fun s : ℝ ↦ -A * prod3Raw b0 b1 b0 (Function.update x 2 s)) (x 2) =
        -A * deriv (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 2 s)) (x 2) :=
      deriv_const_mul (-A) (by
        have hfn : (fun s : ℝ ↦ prod3Raw b0 b1 b0 (Function.update x 2 s)) =
            fun s : ℝ ↦ (b0 (x 0) * b1 (x 1)) * b0 s := by
          ext s; simp only [prod3Raw, Function.update_self, upd_2_0, upd_2_1]
        rw [hfn]
        exact (b0_differentiable (x 2)).const_mul _)
    rw [hmul, h]; rfl

/-- **Exact Pointwise Incompressibility (`divVel_vortexRingVelocity3D`):**
    `∇ · u_A(x) = 0` holds identically for all `A ∈ ℝ`, `t ∈ ℝ`, and `x ∈ ℝ³`! -/
theorem divVel_vortexRingVelocity3D (A t : ℝ) (x : Fin 3 → ℝ) :
    divVel (fun _ y k ↦ vortexRingVelocity3D A k y) t x = 0 := by
  simp only [divVel, Fin.sum_univ_three, dxVel_vortexRingVelocity3D, vortexRingJacobian3D,
    Fin.isValue, vec3_zero, vec3_one, vec3_two]
  ring

/-- `ClayNavierStokesInitialData3D` instance for `vortexRingVelocity3D A` at viscosity `ν > 0`. -/
noncomputable def vortexRingClayDatum (ν : ℝ) (hν : 0 < ν) (A : ℝ) :
    ClayNavierStokesInitialData3D where
  u0 := vortexRingVelocity3D A
  ν := ν
  hν_pos := hν
  h_div_free_fourier := fun ξ v hξ hdiv ↦ (lerayFourierProjector_properties ξ v hξ).2.2.2 hdiv

/-- **Genuine Pointwise Divergence-Free 3D Schwartz Vortex-Ring Datum (`vortexRingDatum`):**
    Inhabits `IncompressibleSchwartzDatum3D` for every viscosity `ν > 0` and every amplitude `A ∈ ℝ`. -/
noncomputable def vortexRingDatum (ν : ℝ) (hν : 0 < ν) (A : ℝ) :
    IncompressibleSchwartzDatum3D where
  D := vortexRingClayDatum ν hν A
  h_div_zero := fun x ↦ divVel_vortexRingVelocity3D A 0 x

/-- **Genuine 3D Three-Component Non-Vanishing (`vortexRingVelocity3D_all_components_ne_zero`):**
    Whenever `A ≠ 0`, ALL THREE spatial components `u_{A,0}`, `u_{A,1}`, and `u_{A,2}` of
    `vortexRingVelocity3D A` are non-zero Schwartz functions on `ℝ³`! -/
theorem vortexRingVelocity3D_all_components_ne_zero {A : ℝ} (hA : A ≠ 0) :
    vortexRingVelocity3D A 0 ≠ 0 ∧
    vortexRingVelocity3D A 1 ≠ 0 ∧
    vortexRingVelocity3D A 2 ≠ 0 := by
  obtain ⟨s₀, _hs₀, hb1_eq, hb1_ne⟩ := exists_b1_eq_neg_third
  let p₀ : Fin 3 → ℝ := ![0, s₀, 0]
  let p₁ : Fin 3 → ℝ := ![0, 0, s₀]
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hv : vortexRingVelocity3D A 0 p₀ = 0 := by rw [h0]; rfl
    simp only [vortexRingVelocity3D_zero_coord, prod3Raw, p₀,
      vec3_zero, vec3_one, vec3_two, b0_at_zero, mul_one, one_mul] at hv
    exact mul_ne_zero hA hb1_ne hv
  · have hv : vortexRingVelocity3D A 1 p₁ = 0 := by rw [h1]; rfl
    simp only [vortexRingVelocity3D_one_coord, prod3Raw, p₁,
      vec3_zero, vec3_one, vec3_two, b0_at_zero, b1_at_zero,
      mul_one, one_mul, zero_mul, sub_zero] at hv
    exact mul_ne_zero hA hb1_ne hv
  · have hv : vortexRingVelocity3D A 2 p₀ = 0 := by rw [h2]; rfl
    simp only [vortexRingVelocity3D_two_coord, prod3Raw, p₀,
      vec3_zero, vec3_one, vec3_two, b0_at_zero, mul_one, one_mul] at hv
    exact mul_ne_zero (neg_ne_zero.mpr hA) hb1_ne hv

/-! ## Section 3. Closed-Form 3D Vorticity, Quadratic Scaling, & Strict Positivity of BOTH
    Initial Kinetic Energy `E_u(0) > 0` AND Initial Enstrophy `E_ω(0) > 0` for `A ≠ 0` -/

/-- Exact closed-form 3D vorticity `ω_A(x) = (∇ × u_A)(x)` of `vortexRingVelocity3D A`. -/
noncomputable def vortexRingVorticity3D (A : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![A * (-prod3Raw b0 b2 b0 x - prod3Raw b0 b0 b2 x + prod3Raw b1 b0 b1 x),
    A * (prod3Raw b0 b1 b1 x + prod3Raw b1 b1 b0 x),
    A * (prod3Raw b1 b0 b1 x - prod3Raw b2 b0 b0 x - prod3Raw b0 b2 b0 x)]

/-- Exact pointwise equality `curlVel u_A = vortexRingVorticity3D A` across all `(t, x) ∈ ℝ × ℝ³`. -/
theorem curlVel_vortexRingVelocity3D (A t : ℝ) (x : Fin 3 → ℝ) :
    curlVel (fun _ y k ↦ vortexRingVelocity3D A k y) t x = vortexRingVorticity3D A x := by
  ext i
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, curlVel, dxVel_vortexRingVelocity3D,
      vortexRingJacobian3D, vortexRingVorticity3D, vec3_zero, vec3_one, vec3_two] <;>
    ring

/-- Linear homogeneity `ω_A(x) = A • ω_1(x)` of the vorticity field. -/
theorem vortexRingVorticity3D_smul_one (A : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    vortexRingVorticity3D A x i = A * vortexRingVorticity3D 1 x i := by
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, vortexRingVorticity3D,
      vec3_zero, vec3_one, vec3_two] <;>
    ring

private lemma vortexRingVorticity3D_continuous (A : ℝ) (i : Fin 3) :
    Continuous (fun x : Fin 3 → ℝ ↦ vortexRingVorticity3D A x i) := by
  have hc020 := (prod3Raw_contDiff b0_contDiff b2_contDiff b0_contDiff).continuous
  have hc002 := (prod3Raw_contDiff b0_contDiff b0_contDiff b2_contDiff).continuous
  have hc101 := (prod3Raw_contDiff b1_contDiff b0_contDiff b1_contDiff).continuous
  have hc011 := (prod3Raw_contDiff b0_contDiff b1_contDiff b1_contDiff).continuous
  have hc110 := (prod3Raw_contDiff b1_contDiff b1_contDiff b0_contDiff).continuous
  have hc200 := (prod3Raw_contDiff b2_contDiff b0_contDiff b0_contDiff).continuous
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, vortexRingVorticity3D,
      vec3_zero, vec3_one, vec3_two]
  · exact continuous_const.mul ((hc020.neg.sub hc002).add hc101)
  · exact continuous_const.mul (hc011.add hc110)
  · exact continuous_const.mul ((hc101.sub hc200).sub hc020)

private lemma vortexRingVorticity3D_zero_outside_cube (A : ℝ) {x : Fin 3 → ℝ} {k : Fin 3}
    (hk : 2 < |x k|) (i : Fin 3) :
    vortexRingVorticity3D A x i = 0 := by
  have hz020 := prod3Raw_zero_of_coord_gt (fun _ ↦ b0_supp) (fun _ ↦ b2_supp) (fun _ ↦ b0_supp) hk
  have hz002 := prod3Raw_zero_of_coord_gt (fun _ ↦ b0_supp) (fun _ ↦ b0_supp) (fun _ ↦ b2_supp) hk
  have hz101 := prod3Raw_zero_of_coord_gt (fun _ ↦ b1_supp) (fun _ ↦ b0_supp) (fun _ ↦ b1_supp) hk
  have hz011 := prod3Raw_zero_of_coord_gt (fun _ ↦ b0_supp) (fun _ ↦ b1_supp) (fun _ ↦ b1_supp) hk
  have hz110 := prod3Raw_zero_of_coord_gt (fun _ ↦ b1_supp) (fun _ ↦ b1_supp) (fun _ ↦ b0_supp) hk
  have hz200 := prod3Raw_zero_of_coord_gt (fun _ ↦ b2_supp) (fun _ ↦ b0_supp) (fun _ ↦ b0_supp) hk
  fin_cases i <;>
    simp only [fin3_mk0, fin3_mk1, fin3_mk2, vortexRingVorticity3D,
      vec3_zero, vec3_one, vec3_two,
      hz020, hz002, hz101, hz011, hz110, hz200] <;>
    ring

/-- Spatial `L²(ℝ³)` initial kinetic energy `∫_{ℝ³} ∑_{i=0}^2 |u_{0,i}(x)|² dx`
    (matching `ConcreteEnstrophyContinuation3D.hEu0_eq`). -/
noncomputable def initialKineticEnergy3D (u0 : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) : ℝ :=
  ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (u0 i x) ^ 2

/-- Spatial `L²(ℝ³)` initial enstrophy `∫_{ℝ³} ∑_{i=0}^2 |(∇ × u_0)_i(x)|² dx`
    (matching `ConcreteEnstrophyContinuation3D.hEω0_eq`). -/
noncomputable def initialEnstrophy3D (u0 : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) : ℝ :=
  ∫ x : Fin 3 → ℝ, ∑ i : Fin 3, (curlVel (fun _ y k ↦ u0 k y) 0 x i) ^ 2

/-- Unit-amplitude (`A = 1`) 3D vortex-ring kinetic energy constant `E_* > 0`. -/
noncomputable def unitVortexEnergy3D : ℝ :=
  initialKineticEnergy3D (vortexRingVelocity3D 1)

/-- Unit-amplitude (`A = 1`) 3D vortex-ring enstrophy constant `Z_* > 0`. -/
noncomputable def unitVortexEnstrophy3D : ℝ :=
  initialEnstrophy3D (vortexRingVelocity3D 1)

/-- Integrability on `ℝ³` of both kinetic energy density and enstrophy density of `vortexRingVelocity3D A`. -/
theorem vortexRing_energy_and_enstrophy_integrable (A : ℝ) :
    MeasureTheory.Integrable
      (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVelocity3D A i x) ^ 2) MeasureTheory.volume ∧
    MeasureTheory.Integrable
      (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3,
        (curlVel (fun _ y k ↦ vortexRingVelocity3D A k y) 0 x i) ^ 2) MeasureTheory.volume := by
  have hcont_u : Continuous (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVelocity3D A i x) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (vortexRingVelocity3D A i).continuous.pow 2
  have hcpt_u : HasCompactSupport
      (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVelocity3D A i x) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin 3 → ℝ) 2) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
    intro k
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    by_contra hgt
    push Not at hgt
    apply hx
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [vortexRingVelocity3D_zero_outside_cube A hgt i, sq, zero_mul]
  have hfn_ω : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3,
      (curlVel (fun _ y k ↦ vortexRingVelocity3D A k y) 0 x i) ^ 2) =
      fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVorticity3D A x i) ^ 2 := by
    ext x
    simp only [curlVel_vortexRingVelocity3D]
  have hcont_ω : Continuous (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVorticity3D A x i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (vortexRingVorticity3D_continuous A i).pow 2
  have hcpt_ω : HasCompactSupport
      (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVorticity3D A x i) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin 3 → ℝ) 2) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
    intro k
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    by_contra hgt
    push Not at hgt
    apply hx
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [vortexRingVorticity3D_zero_outside_cube A hgt i, sq, zero_mul]
  refine ⟨hcont_u.integrable_of_hasCompactSupport hcpt_u, ?_⟩
  rw [hfn_ω]
  exact hcont_ω.integrable_of_hasCompactSupport hcpt_ω

/-- **Exact Quadratic Amplitude Scaling (`vortexRing_energy_and_enstrophy_scaling`):**
    `Eu(u_A) = A² * E_*` and `Eω(u_A) = A² * Z_*` hold identically for every `A ∈ ℝ`! -/
theorem vortexRing_energy_and_enstrophy_scaling (A : ℝ) :
    initialKineticEnergy3D (vortexRingVelocity3D A) = A ^ 2 * unitVortexEnergy3D ∧
    initialEnstrophy3D (vortexRingVelocity3D A) = A ^ 2 * unitVortexEnstrophy3D := by
  refine ⟨?_, ?_⟩
  · unfold unitVortexEnergy3D initialKineticEnergy3D
    have hpt : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVelocity3D A i x) ^ 2) =
        fun x : Fin 3 → ℝ ↦ A ^ 2 * ∑ i : Fin 3, (vortexRingVelocity3D 1 i x) ^ 2 := by
      ext x
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        vortexRingVelocity3D_smul_one A 0 x,
        vortexRingVelocity3D_smul_one A 1 x,
        vortexRingVelocity3D_smul_one A 2 x]
      ring
    rw [hpt, MeasureTheory.integral_const_mul]
  · unfold unitVortexEnstrophy3D initialEnstrophy3D
    have hpt : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3,
        (curlVel (fun _ y k ↦ vortexRingVelocity3D A k y) 0 x i) ^ 2) =
        fun x : Fin 3 → ℝ ↦ A ^ 2 * ∑ i : Fin 3,
          (curlVel (fun _ y k ↦ vortexRingVelocity3D 1 k y) 0 x i) ^ 2 := by
      ext x
      simp only [curlVel_vortexRingVelocity3D, Fin.sum_univ_three]
      rw [vortexRingVorticity3D_smul_one A x 0,
          vortexRingVorticity3D_smul_one A x 1,
          vortexRingVorticity3D_smul_one A x 2]
      ring
    rw [hpt, MeasureTheory.integral_const_mul]

/-- **Strict Positivity of Unit Vortex-Ring Energy & Enstrophy (`unitVortex_energy_and_enstrophy_pos`):**
    Both `0 < unitVortexEnergy3D` (`E_* > 0`) AND `0 < unitVortexEnstrophy3D` (`Z_* > 0`) hold! -/
theorem unitVortex_energy_and_enstrophy_pos :
    0 < unitVortexEnergy3D ∧ 0 < unitVortexEnstrophy3D := by
  obtain ⟨s₀, _hs₀, hb1_eq, _hb1_ne⟩ := exists_b1_eq_neg_third
  obtain ⟨hint_u, hint_ω⟩ := vortexRing_energy_and_enstrophy_integrable 1
  refine ⟨?_, ?_⟩
  · unfold unitVortexEnergy3D initialKineticEnergy3D
    let p₀ : Fin 3 → ℝ := ![0, s₀, 0]
    refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := p₀) ?_ hint_u ?_ ?_
    · exact continuous_finsetSum Finset.univ fun i _ ↦ (vortexRingVelocity3D 1 i).continuous.pow 2
    · intro x
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    · have hp0 : vortexRingVelocity3D 1 0 p₀ = -1 / 3 := by
        simp only [vortexRingVelocity3D_zero_coord, prod3Raw, p₀,
          vec3_zero, vec3_one, vec3_two, b0_at_zero, hb1_eq]
        ring
      have hpos : 0 < ∑ i : Fin 3, (vortexRingVelocity3D 1 i p₀) ^ 2 := by
        rw [Fin.sum_univ_three, hp0]
        nlinarith [sq_nonneg (vortexRingVelocity3D 1 1 p₀),
                   sq_nonneg (vortexRingVelocity3D 1 2 p₀)]
      exact hpos.ne'
  · unfold unitVortexEnstrophy3D initialEnstrophy3D
    let q₀ : Fin 3 → ℝ := ![0, s₀, s₀]
    refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := q₀) ?_ hint_ω ?_ ?_
    · have hfn : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3,
          (curlVel (fun _ y k ↦ vortexRingVelocity3D 1 k y) 0 x i) ^ 2) =
          fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, (vortexRingVorticity3D 1 x i) ^ 2 := by
        ext x; simp only [curlVel_vortexRingVelocity3D]
      rw [hfn]
      exact continuous_finsetSum Finset.univ fun i _ ↦ (vortexRingVorticity3D_continuous 1 i).pow 2
    · intro x
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    · have hq1 : curlVel (fun _ y k ↦ vortexRingVelocity3D 1 k y) 0 q₀ 1 = 1 / 9 := by
        rw [curlVel_vortexRingVelocity3D]
        simp only [vortexRingVorticity3D, prod3Raw, q₀,
          vec3_zero, vec3_one, vec3_two, b0_at_zero, b1_at_zero, hb1_eq]
        ring
      have hpos : 0 < ∑ i : Fin 3,
          (curlVel (fun _ y k ↦ vortexRingVelocity3D 1 k y) 0 q₀ i) ^ 2 := by
        rw [Fin.sum_univ_three, hq1]
        nlinarith [sq_nonneg (curlVel (fun _ y k ↦ vortexRingVelocity3D 1 k y) 0 q₀ 0),
                   sq_nonneg (curlVel (fun _ y k ↦ vortexRingVelocity3D 1 k y) 0 q₀ 2)]
      exact hpos.ne'

/-- **Strict Positivity for Every Non-Zero Amplitude (`vortexRing_energy_and_enstrophy_pos`):**
    Whenever `A ≠ 0`, BOTH initial kinetic energy `Eu(u_A) > 0` AND initial enstrophy `Eω(u_A) > 0`! -/
theorem vortexRing_energy_and_enstrophy_pos {A : ℝ} (hA : A ≠ 0) :
    0 < initialKineticEnergy3D (vortexRingVelocity3D A) ∧
    0 < initialEnstrophy3D (vortexRingVelocity3D A) := by
  obtain ⟨hEu_sc, hEω_sc⟩ := vortexRing_energy_and_enstrophy_scaling A
  obtain ⟨hE1_pos, hZ1_pos⟩ := unitVortex_energy_and_enstrophy_pos
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  rw [hEu_sc, hEω_sc]
  exact ⟨mul_pos hA2_pos hE1_pos, mul_pos hA2_pos hZ1_pos⟩

/-! ## Section 4. Constructive Inhabitation of BOTH Non-Zero Subcritical Small-Data AND
    Supercritical Compact-Window Regimes on Genuine Divergence-Free 3D Schwartz Data -/

/-- Explicit rational-formula positive amplitude `A_small(ν, C_str, K) ∈ (0, 1/2)` placing
    `vortexRingDatum` strictly inside BOTH the scale-invariant subcritical gate and
    `T_ev < (3/4) * T_loc`. -/
noncomputable def subcriticalVortexAmplitude (ν C_str K : ℝ) : ℝ :=
  1 / (2 +
    strictEventualHorizon ν C_str unitVortexEnergy3D /
      ((3 / 4 : ℝ) * localEnstrophyHorizon K unitVortexEnstrophy3D) +
    (4 * C_str ^ 2 * Real.sqrt (unitVortexEnergy3D * unitVortexEnstrophy3D)) / ν ^ 2)

/-- Explicit rational-formula amplitude `A_large(ν, C_str, K) > 1` placing `vortexRingDatum`
    strictly inside the supercritical compact-window regime `(3/4) * T_loc < T_loc < T_ev` and
    `ν² < 4 C_str² √(Eu_0 Eω_0)`. -/
noncomputable def supercriticalVortexAmplitude (ν C_str K : ℝ) : ℝ :=
  1 +
    localEnstrophyHorizon K unitVortexEnstrophy3D /
      strictEventualHorizon ν C_str unitVortexEnergy3D +
    ν ^ 2 / (4 * C_str ^ 2 * Real.sqrt (unitVortexEnergy3D * unitVortexEnstrophy3D))

private lemma vortex_horizons_and_gate_at_pos_amp
    {ν C_str K A : ℝ} (hA : 0 < A) :
    strictEventualHorizon ν C_str (initialKineticEnergy3D (vortexRingVelocity3D A)) =
      A ^ 4 * strictEventualHorizon ν C_str unitVortexEnergy3D ∧
    localEnstrophyHorizon K (initialEnstrophy3D (vortexRingVelocity3D A)) =
      localEnstrophyHorizon K unitVortexEnstrophy3D / A ^ 4 ∧
    4 * C_str ^ 2 * Real.sqrt
        (initialKineticEnergy3D (vortexRingVelocity3D A) *
         initialEnstrophy3D (vortexRingVelocity3D A)) =
      A ^ 2 * (4 * C_str ^ 2 * Real.sqrt (unitVortexEnergy3D * unitVortexEnstrophy3D)) := by
  obtain ⟨hEu_sc, hEω_sc⟩ := vortexRing_energy_and_enstrophy_scaling A
  obtain ⟨hE1_pos, hZ1_pos⟩ := unitVortex_energy_and_enstrophy_pos
  rw [hEu_sc, hEω_sc]
  refine ⟨?_, ?_, ?_⟩
  · unfold strictEventualHorizon
    ring
  · unfold localEnstrophyHorizon
    field_simp [hA.ne']
  · have hprod : (A ^ 2 * unitVortexEnergy3D) * (A ^ 2 * unitVortexEnstrophy3D) =
        (A ^ 2) ^ 2 * (unitVortexEnergy3D * unitVortexEnstrophy3D) := by ring
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring

/-- **Explicit Non-Zero Subcritical Witness (`subcriticalVortexAmplitude_spec`):**
    For ANY `ν > 0`, `C_str > 0`, `K > 0`, setting `A_s := subcriticalVortexAmplitude ν C_str K` and
    `I_s := vortexRingDatum ν hν A_s : IncompressibleSchwartzDatum3D` yields a strictly non-zero
    divergence-free 3D Schwartz datum (`0 < Eu_0`, `0 < Eω_0`) satisfying BOTH
    `4 C_str² √(Eu_0 Eω_0) < ν²` AND `strictEventualHorizon ν C_str Eu_0 < (3/4) * localEnstrophyHorizon K Eω_0`! -/
theorem subcriticalVortexAmplitude_spec
    {ν C_str K : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (hK : 0 < K) :
    let A_s := subcriticalVortexAmplitude ν C_str K
    let I_s := vortexRingDatum ν hν A_s
    0 < A_s ∧
    A_s ≠ 0 ∧
    0 < initialKineticEnergy3D I_s.D.u0 ∧
    0 < initialEnstrophy3D I_s.D.u0 ∧
    4 * C_str ^ 2 * Real.sqrt
      (initialKineticEnergy3D I_s.D.u0 * initialEnstrophy3D I_s.D.u0) < ν ^ 2 ∧
    strictEventualHorizon ν C_str (initialKineticEnergy3D I_s.D.u0) <
      (3 / 4 : ℝ) * localEnstrophyHorizon K (initialEnstrophy3D I_s.D.u0) ∧
    strictEventualHorizon ν C_str (initialKineticEnergy3D I_s.D.u0) ≤
      (3 / 4 : ℝ) * localEnstrophyHorizon K (initialEnstrophy3D I_s.D.u0) := by
  intro A_s I_s
  obtain ⟨hE1_pos, hZ1_pos⟩ := unitVortex_energy_and_enstrophy_pos
  let Tev1 := strictEventualHorizon ν C_str unitVortexEnergy3D
  let Tloc1 := localEnstrophyHorizon K unitVortexEnstrophy3D
  let S1 := 4 * C_str ^ 2 * Real.sqrt (unitVortexEnergy3D * unitVortexEnstrophy3D)
  have hTev1_pos : 0 < Tev1 := strictEventualHorizon_pos hν hC hE1_pos
  have hTloc1_pos : 0 < Tloc1 := localEnstrophyHorizon_pos hK hZ1_pos
  have h34Tloc1_pos : 0 < (3 / 4 : ℝ) * Tloc1 := by positivity
  have hS1_pos : 0 < S1 := by
    dsimp [S1]
    have hsqrt_pos : 0 < Real.sqrt (unitVortexEnergy3D * unitVortexEnstrophy3D) :=
      Real.sqrt_pos.mpr (mul_pos hE1_pos hZ1_pos)
    positivity
  let den := 2 + Tev1 / ((3 / 4 : ℝ) * Tloc1) + S1 / ν ^ 2
  have hq1_pos : 0 < Tev1 / ((3 / 4 : ℝ) * Tloc1) := div_pos hTev1_pos h34Tloc1_pos
  have hq2_pos : 0 < S1 / ν ^ 2 := div_pos hS1_pos (sq_pos_of_pos hν)
  have hden_gt2 : 2 < den := by dsimp [den]; linarith
  have hden_pos : 0 < den := by linarith
  have hAs_eq : A_s = 1 / den := rfl
  have hAs_pos : 0 < A_s := by rw [hAs_eq]; exact one_div_pos.mpr hden_pos
  have hAs_lt_one : A_s < 1 := by
    rw [hAs_eq]
    exact (div_lt_one hden_pos).mpr (by linarith)
  have hAs2_le : A_s ^ 2 ≤ A_s := by nlinarith
  have hAs4_le : A_s ^ 4 ≤ A_s ^ 2 := by nlinarith [sq_pos_of_pos hAs_pos]
  have hAs8_le : A_s ^ 8 ≤ A_s := by
    have h4_lt1 : A_s ^ 4 ≤ 1 := by linarith
    have h8_le4 : (A_s ^ 4) ^ 2 ≤ A_s ^ 4 := by nlinarith [pow_pos hAs_pos 4]
    calc A_s ^ 8 = (A_s ^ 4) ^ 2 := by ring
      _ ≤ A_s := le_trans h8_le4 (le_trans hAs4_le hAs2_le)
  obtain ⟨hEu_pos, hEω_pos⟩ := vortexRing_energy_and_enstrophy_pos hAs_pos.ne'
  obtain ⟨hTev_sc, hTloc_sc, hGate_sc⟩ :=
    vortex_horizons_and_gate_at_pos_amp (ν := ν) (C_str := C_str) (K := K) hAs_pos
  have hgate_lt : A_s ^ 2 * S1 < ν ^ 2 := by
    have h1 : A_s * den = 1 := by rw [hAs_eq]; exact one_div_mul_cancel hden_pos.ne'
    have h2 : A_s * (S1 / ν ^ 2) < 1 := by
      have hm : A_s * (S1 / ν ^ 2) < A_s * den :=
        mul_lt_mul_of_pos_left (by dsimp [den]; linarith) hAs_pos
      linarith
    have h3 : A_s * S1 < ν ^ 2 := by
      have hm := mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hν)
      have hl : A_s * (S1 / ν ^ 2) * ν ^ 2 = A_s * S1 := by field_simp [hν.ne']
      linarith
    nlinarith
  have hhor_lt : A_s ^ 4 * Tev1 < (3 / 4 : ℝ) * (Tloc1 / A_s ^ 4) := by
    have h1 : A_s * den = 1 := by rw [hAs_eq]; exact one_div_mul_cancel hden_pos.ne'
    have h2 : A_s * (Tev1 / ((3 / 4 : ℝ) * Tloc1)) < 1 := by
      have hm : A_s * (Tev1 / ((3 / 4 : ℝ) * Tloc1)) < A_s * den :=
        mul_lt_mul_of_pos_left (by dsimp [den]; linarith) hAs_pos
      linarith
    have h3 : A_s * Tev1 < (3 / 4 : ℝ) * Tloc1 := by
      have hm := mul_lt_mul_of_pos_right h2 h34Tloc1_pos
      have hl : A_s * (Tev1 / ((3 / 4 : ℝ) * Tloc1)) * ((3 / 4 : ℝ) * Tloc1) = A_s * Tev1 := by
        field_simp [h34Tloc1_pos.ne']
      linarith
    have h8 : A_s ^ 8 * Tev1 < (3 / 4 : ℝ) * Tloc1 := by nlinarith
    have hA4_pos : 0 < A_s ^ 4 := pow_pos hAs_pos 4
    have hdiv := (lt_div_iff₀ hA4_pos).mpr (show A_s ^ 4 * Tev1 * A_s ^ 4 < (3 / 4 : ℝ) * Tloc1 by
      calc A_s ^ 4 * Tev1 * A_s ^ 4 = A_s ^ 8 * Tev1 := by ring
        _ < (3 / 4 : ℝ) * Tloc1 := h8)
    simpa [mul_div_assoc] using hdiv
  have hIu : I_s.D.u0 = vortexRingVelocity3D A_s := rfl
  rw [hIu, hGate_sc, hTev_sc, hTloc_sc]
  exact ⟨hAs_pos, hAs_pos.ne', hEu_pos, hEω_pos, hgate_lt, hhor_lt, hhor_lt.le⟩

/-- **Deliverable 3a (`exists_nonzero_subcritical_vortexRingDatum`):**
    For ANY `ν > 0`, `C_str > 0`, `K > 0`, there exists `A_small ≠ 0` such that
    `vortexRingDatum ν hν A_small : IncompressibleSchwartzDatum3D` is strictly non-zero
    (`0 < Eu_0`, `0 < Eω_0`) AND satisfies `strictEventualHorizon ν C_str Eu_0 ≤ (3/4) * localEnstrophyHorizon K Eω_0`
    and `4 C_str² √(Eu_0 Eω_0) < ν²`. -/
theorem exists_nonzero_subcritical_vortexRingDatum
    {ν C_str K : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (hK : 0 < K) :
    ∃ A_small : ℝ,
      A_small ≠ 0 ∧
      let I := vortexRingDatum ν hν A_small
      0 < initialKineticEnergy3D I.D.u0 ∧
      0 < initialEnstrophy3D I.D.u0 ∧
      4 * C_str ^ 2 * Real.sqrt
        (initialKineticEnergy3D I.D.u0 * initialEnstrophy3D I.D.u0) < ν ^ 2 ∧
      strictEventualHorizon ν C_str (initialKineticEnergy3D I.D.u0) ≤
        (3 / 4 : ℝ) * localEnstrophyHorizon K (initialEnstrophy3D I.D.u0) := by
  have hs := subcriticalVortexAmplitude_spec hν hC hK
  exact ⟨subcriticalVortexAmplitude ν C_str K, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩

/-- **Explicit Supercritical Compact-Window Witness (`supercriticalVortexAmplitude_spec`):**
    For ANY `ν > 0`, `C_str > 0`, `K > 0`, setting `A_L := supercriticalVortexAmplitude ν C_str K`
    and `I_L := vortexRingDatum ν hν A_L : IncompressibleSchwartzDatum3D` yields a divergence-free
    3D Schwartz datum satisfying BOTH `(3/4) * T_loc < T_loc < T_ev` AND `ν² < 4 C_str² √(Eu_0 Eω_0)`! -/
theorem supercriticalVortexAmplitude_spec
    {ν C_str K : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (hK : 0 < K) :
    let A_L := supercriticalVortexAmplitude ν C_str K
    let I_L := vortexRingDatum ν hν A_L
    1 < A_L ∧
    0 < initialKineticEnergy3D I_L.D.u0 ∧
    0 < initialEnstrophy3D I_L.D.u0 ∧
    localEnstrophyHorizon K (initialEnstrophy3D I_L.D.u0) <
      strictEventualHorizon ν C_str (initialKineticEnergy3D I_L.D.u0) ∧
    (3 / 4 : ℝ) * localEnstrophyHorizon K (initialEnstrophy3D I_L.D.u0) <
      strictEventualHorizon ν C_str (initialKineticEnergy3D I_L.D.u0) ∧
    ν ^ 2 < 4 * C_str ^ 2 * Real.sqrt
      (initialKineticEnergy3D I_L.D.u0 * initialEnstrophy3D I_L.D.u0) := by
  intro A_L I_L
  obtain ⟨hE1_pos, hZ1_pos⟩ := unitVortex_energy_and_enstrophy_pos
  let Tev1 := strictEventualHorizon ν C_str unitVortexEnergy3D
  let Tloc1 := localEnstrophyHorizon K unitVortexEnstrophy3D
  let S1 := 4 * C_str ^ 2 * Real.sqrt (unitVortexEnergy3D * unitVortexEnstrophy3D)
  have hTev1_pos : 0 < Tev1 := strictEventualHorizon_pos hν hC hE1_pos
  have hTloc1_pos : 0 < Tloc1 := localEnstrophyHorizon_pos hK hZ1_pos
  have hS1_pos : 0 < S1 := by
    dsimp [S1]
    have hsqrt_pos : 0 < Real.sqrt (unitVortexEnergy3D * unitVortexEnstrophy3D) :=
      Real.sqrt_pos.mpr (mul_pos hE1_pos hZ1_pos)
    positivity
  have hR1_pos : 0 < Tloc1 / Tev1 := div_pos hTloc1_pos hTev1_pos
  have hR2_pos : 0 < ν ^ 2 / S1 := div_pos (sq_pos_of_pos hν) hS1_pos
  have hAL_eq : A_L = 1 + Tloc1 / Tev1 + ν ^ 2 / S1 := rfl
  have hAL_gt1 : 1 < A_L := by rw [hAL_eq]; linarith
  have hAL_pos : 0 < A_L := by linarith
  have hAL_gt_R1 : Tloc1 / Tev1 < A_L := by rw [hAL_eq]; linarith
  have hAL_gt_R2 : ν ^ 2 / S1 < A_L := by rw [hAL_eq]; linarith
  have hAL_le2 : A_L ≤ A_L ^ 2 := by nlinarith
  have hAL2_le4 : A_L ^ 2 ≤ A_L ^ 4 := by nlinarith
  have hAL_le8 : A_L ≤ A_L ^ 8 := by
    have h4_ge1 : 1 ≤ A_L ^ 4 := by linarith
    have h4_le8 : A_L ^ 4 ≤ (A_L ^ 4) ^ 2 := by nlinarith
    calc A_L ≤ A_L ^ 4 := le_trans hAL_le2 hAL2_le4
      _ ≤ (A_L ^ 4) ^ 2 := h4_le8
      _ = A_L ^ 8 := by ring
  obtain ⟨hEu_pos, hEω_pos⟩ := vortexRing_energy_and_enstrophy_pos hAL_pos.ne'
  obtain ⟨hTev_sc, hTloc_sc, hGate_sc⟩ :=
    vortex_horizons_and_gate_at_pos_amp (ν := ν) (C_str := C_str) (K := K) hAL_pos
  have hTloc_lt_Tev : Tloc1 / A_L ^ 4 < A_L ^ 4 * Tev1 := by
    have h1 : Tloc1 < A_L * Tev1 := (div_lt_iff₀ hTev1_pos).mp hAL_gt_R1
    have h8 : Tloc1 < A_L ^ 8 * Tev1 := by nlinarith
    have hA4_pos : 0 < A_L ^ 4 := pow_pos hAL_pos 4
    exact (div_lt_iff₀ hA4_pos).mpr (by
      calc Tloc1 < A_L ^ 8 * Tev1 := h8
        _ = A_L ^ 4 * Tev1 * A_L ^ 4 := by ring)
  have h34_lt_Tev : (3 / 4 : ℝ) * (Tloc1 / A_L ^ 4) < A_L ^ 4 * Tev1 := by
    have hpos_loc : 0 < Tloc1 / A_L ^ 4 := div_pos hTloc1_pos (pow_pos hAL_pos 4)
    linarith
  have hgate_gt : ν ^ 2 < A_L ^ 2 * S1 := by
    have h1 : ν ^ 2 < A_L * S1 := (div_lt_iff₀ hS1_pos).mp hAL_gt_R2
    nlinarith
  have hIu : I_L.D.u0 = vortexRingVelocity3D A_L := rfl
  rw [hIu, hGate_sc, hTev_sc, hTloc_sc]
  exact ⟨hAL_gt1, hEu_pos, hEω_pos, hTloc_lt_Tev, h34_lt_Tev, hgate_gt⟩

/-- **Deliverable 3b (`exists_supercritical_window_vortexRingDatum`):**
    For ANY `ν > 0`, `C_str > 0`, `K > 0`, there exists `A_large : ℝ` such that
    `vortexRingDatum ν hν A_large : IncompressibleSchwartzDatum3D` satisfies BOTH
    `(3/4) * localEnstrophyHorizon K Eω_0 < strictEventualHorizon ν C_str Eu_0` AND
    `ν ^ 2 < 4 * C_str ^ 2 * Real.sqrt (Eu_0 * Eω_0)`. -/
theorem exists_supercritical_window_vortexRingDatum
    {ν C_str K : ℝ} (hν : 0 < ν) (hC : 0 < C_str) (hK : 0 < K) :
    ∃ A_large : ℝ,
      A_large ≠ 0 ∧
      let I := vortexRingDatum ν hν A_large
      0 < initialKineticEnergy3D I.D.u0 ∧
      0 < initialEnstrophy3D I.D.u0 ∧
      (3 / 4 : ℝ) * localEnstrophyHorizon K (initialEnstrophy3D I.D.u0) <
        strictEventualHorizon ν C_str (initialKineticEnergy3D I.D.u0) ∧
      ν ^ 2 < 4 * C_str ^ 2 * Real.sqrt
        (initialKineticEnergy3D I.D.u0 * initialEnstrophy3D I.D.u0) := by
  have hL := supercriticalVortexAmplitude_spec hν hC hK
  have hne : supercriticalVortexAmplitude ν C_str K ≠ 0 := by linarith [hL.1]
  exact ⟨supercriticalVortexAmplitude ν C_str K, hne,
    hL.2.1, hL.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2⟩

/-- **Direct Bridge into `NavierStokesCompactWindowResolution3D` (`vortexRing_activates_both_continuation_regimes`):**
    1. On `subcriticalVortexAmplitude ν sys.C_str sys.K`, `small_data_fefferman_global_smooth_3d`
       fires on its **strictly positive (`0 < sys.Eu 0`, `0 < sys.Eω 0`)** branch with ZERO
       `CompactWindowBKMWitness3D` input, producing a global `FeffermanGlobalSmoothSolution3D`!
    2. On `supercriticalVortexAmplitude ν sys.C_str sys.K`, ALL THREE antecedents of
       `CompactWindowBKMWitness3D.h_window` hold simultaneously, forcing every
       `W : CompactWindowBKMWitness3D sys` to satisfy `0 ≤ W.M_BKM` and genuine BKM control on a
       strictly non-degenerate compact window `[t₁, t₂]` (`t₁ < t₂`)! -/
theorem vortexRing_activates_both_continuation_regimes {ν : ℝ} (hν : 0 < ν) :
    (∀ {C_str K : ℝ}, 0 < C_str → 0 < K →
       ∀ (sys : ConcreteEnstrophyContinuation3D
         (vortexRingDatum ν hν (subcriticalVortexAmplitude ν C_str K)).D),
       sys.C_str = C_str → sys.K = K →
       0 < sys.Eu 0 ∧ 0 < sys.Eω 0 ∧
       Nonempty (FeffermanGlobalSmoothSolution3D
         (vortexRingDatum ν hν (subcriticalVortexAmplitude ν C_str K)).D)) ∧
    (∀ {C_str K : ℝ}, 0 < C_str → 0 < K →
       ∀ (sys : ConcreteEnstrophyContinuation3D
         (vortexRingDatum ν hν (supercriticalVortexAmplitude ν C_str K)).D),
       sys.C_str = C_str → sys.K = K →
       (W : CompactWindowBKMWitness3D sys) →
       let t₁ := (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0)
       let t₂ := strictEventualHorizon ν sys.C_str (sys.Eu 0)
       t₁ < t₂ ∧ 0 ≤ W.M_BKM ∧ W.Ω_int t₁ = 0 ∧ W.Ω_int t₂ ≤ W.M_BKM) := by
  refine ⟨fun {C_str K} hC hK sys hCs hKs ↦ ?_,
          fun {C_str K} hC hK sys hCs hKs W ↦ ?_⟩
  · have hs := subcriticalVortexAmplitude_spec hν hC hK
    have hEu0 : sys.Eu 0 =
        initialKineticEnergy3D (vortexRingDatum ν hν (subcriticalVortexAmplitude ν C_str K)).D.u0 :=
      sys.hEu0_eq
    have hEω0 : sys.Eω 0 =
        initialEnstrophy3D (vortexRingDatum ν hν (subcriticalVortexAmplitude ν C_str K)).D.u0 :=
      sys.hEω0_eq
    have hEu_pos : 0 < sys.Eu 0 := by rw [hEu0]; exact hs.2.2.1
    have hEω_pos : 0 < sys.Eω 0 := by rw [hEω0]; exact hs.2.2.2.1
    have hsmall : strictEventualHorizon
        (vortexRingDatum ν hν (subcriticalVortexAmplitude ν C_str K)).D.ν sys.C_str (sys.Eu 0) ≤
        (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0) := by
      change strictEventualHorizon ν sys.C_str (sys.Eu 0) ≤
        (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0)
      rw [hCs, hKs, hEu0, hEω0]
      exact hs.2.2.2.2.2.2
    exact ⟨hEu_pos, hEω_pos,
      ⟨small_data_fefferman_global_smooth_3d sys (fun _ _ ↦ hsmall)⟩⟩
  · have hL := supercriticalVortexAmplitude_spec hν hC hK
    have hEu0 : sys.Eu 0 =
        initialKineticEnergy3D (vortexRingDatum ν hν (supercriticalVortexAmplitude ν C_str K)).D.u0 :=
      sys.hEu0_eq
    have hEω0 : sys.Eω 0 =
        initialEnstrophy3D (vortexRingDatum ν hν (supercriticalVortexAmplitude ν C_str K)).D.u0 :=
      sys.hEω0_eq
    have hEu_pos : 0 < sys.Eu 0 := by rw [hEu0]; exact hL.2.1
    have hEω_pos : 0 < sys.Eω 0 := by rw [hEω0]; exact hL.2.2.1
    have hlt : (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0) <
        strictEventualHorizon ν sys.C_str (sys.Eu 0) := by
      rw [hCs, hKs, hEu0, hEω0]
      exact hL.2.2.2.2.1
    obtain ⟨hΩ1, hΩ2, hΩ_der, hω_nn, hE_bkm⟩ := W.h_window hEu_pos hEω_pos hlt
    let t₁ := (3 / 4 : ℝ) * localEnstrophyHorizon sys.K (sys.Eω 0)
    let t₂ := strictEventualHorizon ν sys.C_str (sys.Eu 0)
    have ht₁_pos : 0 < t₁ := by
      dsimp [t₁]
      exact mul_pos (by norm_num) (localEnstrophyHorizon_pos sys.hK_pos hEω_pos)
    have hbkm := bkm_gronwall_enstrophy_bridge hlt.le hΩ1 hΩ2 hΩ_der hω_nn
      (fun t ht ↦ sys.hEω_nn t (le_trans ht₁_pos.le ht.1))
      (fun t ht ↦ ⟨sys.hEω_deriv t (le_trans ht₁_pos.le ht.1), hE_bkm t ht⟩)
    have ht₂_mem : t₂ ∈ Set.Icc t₁ t₂ := ⟨hlt.le, le_rfl⟩
    have hM_nn : 0 ≤ W.M_BKM := le_trans (hbkm t₂ ht₂_mem).1 (hbkm t₂ ht₂_mem).2.1
    exact ⟨hlt, hM_nn, hΩ1, hΩ2⟩

/-- Irrotational compressible Schwartz gradient bump `∇ ψ = (∂₀ ψ, ∂₁ ψ, ∂₂ ψ) ∈ 𝓢(ℝ³, ℝ³)`
    inhabiting raw `ClayNavierStokesInitialData3D`. -/
noncomputable def irrotationalBumpDatum3D (ν : ℝ) (hν : 0 < ν) :
    ClayNavierStokesInitialData3D where
  u0 := ![mode100, mode010, mode001]
  ν := ν
  hν_pos := hν
  h_div_free_fourier := fun ξ v hξ hdiv ↦ (lerayFourierProjector_properties ξ v hξ).2.2.2 hdiv

/-- **Anti-§50 Necessity of `IncompressibleSchwartzDatum3D` (`clayInitialData_universal_continuation_isEmpty`):**
    On `irrotationalBumpDatum3D ν hν` (`u₀ = ∇ ψ`), `∇ × u₀ = 0` identically (`Eω(0) = 0`) while
    `∇ · u₀ = Δ ψ ≠ 0`, so `ConcreteEnstrophyContinuation3D (irrotationalBumpDatum3D ν hν)` and
    `(D : ClayNavierStokesInitialData3D) → ConcreteEnstrophyContinuation3D D` are unconditionally
    `IsEmpty`! Restricting to `IncompressibleSchwartzDatum3D` eliminates this compressible obstruction. -/
theorem clayInitialData_universal_continuation_isEmpty {ν : ℝ} (hν : 0 < ν) :
    IsEmpty (ConcreteEnstrophyContinuation3D (irrotationalBumpDatum3D ν hν)) ∧
    IsEmpty ((D : ClayNavierStokesInitialData3D) → ConcreteEnstrophyContinuation3D D) := by
  have hb1_ball : ∀ {s : ℝ}, |s| < 1 → b1 s = 0 := by
    intro s hs
    unfold b1
    have hopen : IsOpen {v : ℝ | |v| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : b0 =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hs] with v hv
      exact b0_one_of_abs_le_one hv.le
    rw [hev.deriv_eq, deriv_const]
  have hb2_zero : b2 0 = 0 := by
    unfold b2
    have hopen : IsOpen {v : ℝ | |v| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : b1 =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (by norm_num : |(0 : ℝ)| < 1)] with v hv
      exact hb1_ball hv
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨s₀, hs₀, hb1_s0, _⟩ := exists_b1_eq_neg_third
  obtain ⟨s₁, _hs₁, hd_b1⟩ := exists_deriv_eq_slope b1 hs₀.1
    b1_differentiable.continuous.continuousOn b1_differentiable.differentiableOn
  have hb2_s1_ne : b2 s₁ ≠ 0 := by
    change deriv b1 s₁ ≠ 0
    rw [hd_b1, hb1_s0, b1_at_zero, sub_zero, sub_zero]
    exact div_ne_zero (by norm_num) hs₀.1.ne'
  let x₁ : Fin 3 → ℝ := ![s₁, 0, 0]
  have hdiv_ne : divVel (fun _ y i ↦ (irrotationalBumpDatum3D ν hν).u0 i y) 0 x₁ ≠ 0 := by
    unfold divVel dxVel irrotationalBumpDatum3D
    rw [Fin.sum_univ_three]
    have hd0 : deriv (fun s : ℝ ↦ (![mode100, mode010, mode001] : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) 0
        (Function.update x₁ 0 s)) (x₁ 0) = b2 s₁ := by
      simp only [vec3_zero, mode100, prod3Schwartz_apply]
      rw [deriv_prod3Raw_0 b1_differentiable x₁]
      simp only [x₁, prod3Raw, vec3_zero, vec3_one, vec3_two, b0_at_zero, mul_one]
      rfl
    have hd1 : deriv (fun s : ℝ ↦ (![mode100, mode010, mode001] : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) 1
        (Function.update x₁ 1 s)) (x₁ 1) = 0 := by
      simp only [vec3_one, mode010, prod3Schwartz_apply]
      rw [deriv_prod3Raw_1 b1_differentiable x₁]
      change prod3Raw b0 b2 b0 x₁ = 0
      simp only [x₁, prod3Raw, vec3_one, hb2_zero, mul_zero, zero_mul]
    have hd2 : deriv (fun s : ℝ ↦ (![mode100, mode010, mode001] : Fin 3 → SchwartzMap (Fin 3 → ℝ) ℝ) 2
        (Function.update x₁ 2 s)) (x₁ 2) = 0 := by
      simp only [vec3_two, mode001, prod3Schwartz_apply]
      rw [deriv_prod3Raw_2 b1_differentiable x₁]
      change prod3Raw b0 b0 b2 x₁ = 0
      simp only [x₁, prod3Raw, vec3_two, hb2_zero, mul_zero]
    rw [hd0, hd1, hd2, add_zero, add_zero]
    exact hb2_s1_ne
  have hg_emp := (compressibleDatum_has_no_fefferman_solution
    (irrotationalBumpDatum3D ν hν) hdiv_ne).1
  have hcurl_zero : ∀ (x : Fin 3 → ℝ) (i : Fin 3),
      curlVel (fun _ y k ↦ (irrotationalBumpDatum3D ν hν).u0 k y) 0 x i = 0 := by
    intro x i
    fin_cases i <;>
      simp only [fin3_mk0, fin3_mk1, fin3_mk2, curlVel, dxVel, irrotationalBumpDatum3D,
        vec3_zero, vec3_one, vec3_two, mode100, mode010, mode001, prod3Schwartz_apply]
    · rw [deriv_prod3Raw_1 b0_differentiable x, deriv_prod3Raw_2 b0_differentiable x]
      dsimp [prod3Raw, b1]; rw [sub_self]
    · rw [deriv_prod3Raw_2 b0_differentiable x, deriv_prod3Raw_0 b0_differentiable x]
      dsimp [prod3Raw, b1]; rw [sub_self]
    · rw [deriv_prod3Raw_0 b0_differentiable x, deriv_prod3Raw_1 b0_differentiable x]
      dsimp [prod3Raw, b1]; rw [sub_self]
  have hsys_emp : IsEmpty (ConcreteEnstrophyContinuation3D (irrotationalBumpDatum3D ν hν)) := by
    refine ⟨fun sys ↦ ?_⟩
    have hEω0_zero : sys.Eω 0 = 0 := by
      rw [sys.hEω0_eq]
      have hfn : (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3,
          (curlVel (fun _ y k ↦ (irrotationalBumpDatum3D ν hν).u0 k y) 0 x i) ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext x; simp [hcurl_zero]
      rw [hfn, MeasureTheory.integral_zero]
    let S := small_data_fefferman_global_smooth_3d sys
      (fun _ hpos ↦ by linarith)
    exact hg_emp.false S
  exact ⟨hsys_emp, ⟨fun hall ↦ hsys_emp.false (hall (irrotationalBumpDatum3D ν hν))⟩⟩

/-- Constructive `PSum` compact-window resolution restricted to genuine divergence-free Fefferman
    data `IncompressibleSchwartzDatum3D` (`incompressible_fefferman_compact_window_psum_resolution`). -/
noncomputable def incompressible_fefferman_compact_window_psum_resolution
    (sys : (I : IncompressibleSchwartzDatum3D) → ConcreteEnstrophyContinuation3D I.D)
    (input : PSum
      ((I : IncompressibleSchwartzDatum3D) → CompactWindowBKMWitness3D (sys I))
      (Σ I₀ : IncompressibleSchwartzDatum3D, RawFiniteTimeBlowupCandidate3D I₀.D)) :
    PSum
      ((I : IncompressibleSchwartzDatum3D) → FeffermanGlobalSmoothSolution3D I.D)
      (Σ I₀ : IncompressibleSchwartzDatum3D, LocalizedCompactWindowPinch3D I₀.D) :=
  match input with
  | PSum.inl h_all_win =>
      PSum.inl (fun I ↦ compact_window_bkm_to_fefferman_global_smooth_3d (sys I) (h_all_win I))
  | PSum.inr ⟨I₀, cand⟩ =>
      PSum.inr ⟨I₀, localize_raw_blowup_candidate_3d I₀.D cand⟩

end Aperanton.DivFreeSchwartzVortexRingDatum3D

#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.quiescentIncompressibleDatum3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.compressibleDatum_has_no_fefferman_solution
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b0_contDiff
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b0_differentiable
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b1_contDiff
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b1_differentiable
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b2_contDiff
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b2_differentiable
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b0_one_of_abs_le_one
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b0_zero_of_two_le_abs
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b0_at_zero
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b0_at_three
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b1_at_zero
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.exists_b1_eq_neg_third
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b0_supp
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b1_supp
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.b2_supp
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.prod3Raw_contDiff
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.prod3Raw_hasCompactSupport
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.prod3Schwartz
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.prod3Schwartz_apply
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.streamBump3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.compressibleBumpDatum3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.clayNavierStokesInitialData3D_admits_unsolvable_compressible_bump
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexVectorPotential3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D_zero_coord
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D_one_coord
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D_two_coord
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D_smul_one
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D_zero_outside_cube
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D_eq_curl_potential
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.dxVel_vortexRingVelocity3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.divVel_vortexRingVelocity3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingDatum
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVelocity3D_all_components_ne_zero
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.curlVel_vortexRingVelocity3D
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRingVorticity3D_smul_one
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRing_energy_and_enstrophy_integrable
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRing_energy_and_enstrophy_scaling
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.unitVortex_energy_and_enstrophy_pos
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRing_energy_and_enstrophy_pos
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.subcriticalVortexAmplitude_spec
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.exists_nonzero_subcritical_vortexRingDatum
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.supercriticalVortexAmplitude_spec
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.exists_supercritical_window_vortexRingDatum
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.vortexRing_activates_both_continuation_regimes
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.clayInitialData_universal_continuation_isEmpty
#print axioms Aperanton.DivFreeSchwartzVortexRingDatum3D.incompressible_fefferman_compact_window_psum_resolution
