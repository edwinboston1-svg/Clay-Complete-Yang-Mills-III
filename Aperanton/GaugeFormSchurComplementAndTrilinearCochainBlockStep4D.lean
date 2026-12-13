/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointConvexityOnAverageMarginalDefect4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.SharpNonTreeCombesThomas4D

/-!
# Arbitrary Gauge-Form Roots 853–854 Schur Complement and 4D Trilinear Cochain Block Lift
# (`GaugeFormSchurComplementAndTrilinearCochainBlockStep4D`)

## What this file proves

This module formalizes two foundational components of the quadratic-form block ladder step
(`HOFFB_LADDER_PROOF_LINE_2026-12-07.md` §10(a), §10(b), §12 Acts 2–3), proved **with zero open
analytic, moment, Herbst, or log-Sobolev premises**:

1. **`GFSC1` (`maurey_box_gaugeForm_subgaussian_mgf`,
   `boxMarginalNegLog_midpoint_defect_ge_of_gaugeForm`,
   `boxMarginalNegLog_midpoint_defect_ge_on_average_of_gaugeForm`):**
   - Generalizes `PLHJ2` (`maurey_box_strong_midpoint_convex_subgaussian_mgf`), Root 853 (`MBLD1`,
     `boxMarginalNegLog_midpoint_defect_ge`), and Root 854 (`MCOA2`,
     `boxMarginalNegLog_midpoint_defect_ge_on_average`) from the scalar Euclidean modulus
     `κ * ∑_i (dx_i)^2` to an **arbitrary non-negative gauge functional**
     `q_fib : (Fin D → ℝ) → ℝ` (`∀ dx, 0 ≤ q_fib dx`), **degenerate zero-curl gauge
     directions
     `q_fib dx = 0` included**, with cross/envelope oscillation measured directly in the fibre's
     own form (`(f x - f x') ^ 2 ≤ V_f * q_fib (x - x')`, no division by `κ`!).

2. **`GFSC2` (`psd_bilinear_cauchy_schwarz`,
   `quadraticTwoBlock_exact_matrix_schur_marginal_defect`):**
   - Proves Cauchy–Schwarz for every symmetric positive-semidefinite matrix `A` on `ℝ^D`
     (`ker A ≠ 0` allowed) and shows that on **every** multi-dimensional two-block quadratic
     potential `Φ(x, y) = (1 / 2) ⟨x, A x⟩ - ⟨x, B y⟩ + (1 / 2) ⟨y, C y⟩` (`A ≥ 0`),
     `GFSC1`
     certifies the **exact matrix Schur complement** `(1 / 8) * (⟨dy, C dy⟩ - ⟨w, B dy⟩)`
     whenever
     `A w = B dy`, with **zero scalar factor loss** in every dimension `(D₁, D₂)`.

3. **`GFSC3` (`shiftSiteByMask`, `trilinearSiteInterp4D`, `trilinearHalfLinkLift4D`,
   `transversePlaqAvg4D`, `trilinearHalfLinkLift4D_coarseGrad_eq_fineGrad`,
   `trilinearHalfLinkLift4D_cochain_plaqCurl_eq`,
   `trilinearHalfLinkLift4D_plaqCurl_sum_sq_le_one`,
   `trilinearHalfLinkLift4D_link_sum_sq_le_four`,
   `linLongTwoStep_trilinearHalfLinkLift4D_dblSite4D`,
   `linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl`):**
   - Constructs the 4D trilinear half-link cochain subdivision lift `S_trilin` (`PoC-23` `K2`)
     across `Nf = 2 * Nc` in arbitrary normed spaces `E`, proving:
     - Exact gradient cochain property `S_trilin (d_c g) = d_f (I_site g)` (so pure coarse gauge
       gradients lift to exact zero-curl fine gradients with `linStapledAvg (S_trilin (d_c g)) =
       d_c g`);
     - Exact pointwise plaquette cochain identity
       `linPlaqCurl (S_trilin Y) (blockSite4D z ξ, pq) =
         (1 / 4) • transversePlaqAvg4D (linPlaqCurl Y) z ξ pq`;
     - **Factor-`1` curl preservation**
       `∑_{p : Plaquette4D Nf} ‖linPlaqCurl (S_trilin Y) p‖ ^ 2 ≤
         ∑_{P : Plaquette4D Nc} ‖linPlaqCurl Y P‖ ^ 2` (attained on spatially constant curls!)
       and **factor-`4` link bound**
       `∑_{e : Link4D Nf} ‖S_trilin Y e‖ ^ 2 ≤ 4 * ∑_{ℓ : Link4D Nc} ‖Y ℓ‖ ^ 2`
       (attained on spatially constant link fields!);
     - Exact corner two-step recovery `linLongTwoStep (S_trilin Y) (dblSite4D ℓ.1) ℓ.2 = Y ℓ`
       and
       pure-curl stapled defect bound
       `∑_{ℓ : Link4D Nc} ‖linStapledAvg (S_trilin Y) ℓ - Y ℓ‖ ^ 2 ≤
         256 * ∑_{P : Plaquette4D Nc} ‖linPlaqCurl Y P‖ ^ 2` (**zero `‖Y‖^2` mass
         term!**).

4. **`GFSC4` (`cellTreePotential4D`, `projectNonTreeGauge4D`,
   `projectNonTreeGauge4D_preserves_curl_and_stapledAvg`,
   `projectNonTreeGauge4D_trilinear_norm_sq_le`,
   `quadraticBlockStep_trilinear_upper_and_schur_form`):**
   - Constructs the cell-root tree gauge projection `Π_nt = projectNonTreeGauge4D` via
     `Multiplicative E` and `CovariantStapledBlockGauge4D.intraBlockTreeGauge`, proving it lands
     strictly on `NonTreeLink4D Nc Nf`, preserves **every** fine plaquette curl and **every**
     `linStapledAvg` value identically, satisfies
     `∑_{w : NonTreeLink4D Nc Nf} ‖Π_nt (S_trilin Y) w‖ ^ 2 ≤
       68 * ∑_{ℓ : Link4D Nc} ‖Y ℓ‖ ^ 2`,
     and bounds the two-level quadratic Wilson + soft-block variational energy at
     `Z = extendTreeZero (Π_nt (S_trilin Y))` by `β * (1 + 256 * a_0) * ∑_P ‖linPlaqCurl Y
     P‖ ^ 2`
     (vanishing identically on coarse gauge modes!).

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hmgf` and `hoffB` are NOT PROVED.
- This file proves the general gauge-form Roots 853–854 theorems (§10(a)) and the linear 4D
  trilinear cochain subdivision lift + cell-tree projection (§10(b)); it does not yet weld the
  covariant non-abelian curved Wilson background commutator `<F, [d ∧ d]>` mean bound
  (§10(b)–(c)),
  the 4-axis joint plaquette chessboard polymer sum, or the schedule tie (§11).
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.
GRADE AT ENTRY (2026-12-07, the desk; root 864).

WHAT IT PROVES, WITH NO ANALYTIC PREMISE. The linear algebra of one rung of the ladder with no
factor lost: quadratic forms on boxes of R^D and linear fields on the two lattices Nf = 2 Nc.
(1) GFSC1 (maurey_box_gaugeForm_subgaussian_mgf,
    boxMarginalNegLog_midpoint_defect_ge_of_gaugeForm, ..._on_average_of_gaugeForm): the
    library's Maurey bound and roots 853 and 854 with an ARBITRARY nonnegative functional q_fib
    in the place of kappa |dx|^2, directions with q_fib = 0 included; the cross term is
    measured in the fibre's own form, (s x - s x')^2 <= V_s q_fib (x - x'), and the marginal
    has the midpoint defect d_0 - V_s / 2.
(2) GFSC2 (psd_bilinear_cauchy_schwarz, quadraticTwoBlock_exact_matrix_schur_marginal_defect):
    on every two-block quadratic potential (1/2)<x, A x> - <x, B y> + (1/2)<y, C y> with A
    symmetric and positive semidefinite (a kernel allowed), (1) returns the EXACT matrix Schur
    complement (1/8)(<dy, C dy> - <w, B dy>) whenever A w = B dy, in every dimension.
(3) GFSC3, the trilinear half-link lift S of a coarse linear field to the fine lattice:
    S (d_c g) = d_f (I g); the curl of S Y at a fine plaquette is a quarter of a transverse
    average of the coarse curl; sum |curl S Y|^2 <= sum |curl Y|^2 (the factor 1);
    sum |S Y|^2 <= 4 sum |Y|^2, an equality on constant fields; the long two-step of S Y at a
    doubled site is Y; sum |stapledAvg (S Y) - Y|^2 <= 256 sum |curl Y|^2, with no term in
    |Y|^2.
(4) GFSC4 (projectNonTreeGauge4D_preserves_curl_and_stapledAvg,
    quadraticBlockStep_trilinear_upper_and_zero_on_grad): the cell-root tree gauge projection
    lands on the non-tree links and keeps every fine plaquette curl and every stapled average;
    at the lifted and projected field
      beta sum |curl|^2 + beta a_0 sum |stapledAvg - Y|^2 <= beta (1 + 256 a_0) sum |curl Y|^2,
    and for a coarse gradient Y = d g the fine curl is zero and the stapled average is d g.
It is the form asked by the constraints (a) and (b) of section 10 of the proof line.

THE DOMAIN OF ITS THEOREMS. Linear fields with values in a normed space, and quadratic forms.
The statements name no lattice measure and not the tower's kernel; the curved Wilson action
and its commutator term are the subject of the next module of that session.

TWO NAMES OF THE HEADER HAVE NO DECLARATION IN THE TEXT. The header's row GFSC4 names
projectNonTreeGauge4D_trilinear_norm_sq_le with the bound 68 sum |Y|^2: no declaration states
that bound. It names quadraticBlockStep_trilinear_upper_and_schur_form: the declaration is
quadraticBlockStep_trilinear_upper_and_zero_on_grad. Rows (1) to (4) above are read from the
declarations.

THE FORGED CONTROL fails on its claim (the link bound claimed with the factor 2, where the
factor 4 is an equality on a constant field).
-/

set_option autoImplicit false

namespace Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.MidpointBrascampLiebMarginalDefect4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.OneLoopBackgroundDetShift4D

noncomputable section

/-!
## Section 1 (`GFSC1`): Arbitrary Non-Negative Gauge-Form Maurey MGF and Roots 853–854
-/

/-- **`GFSC1a` (`maurey_box_gaugeForm_subgaussian_mgf`).**
    Arbitrary non-negative gauge-form (`∀ d, 0 ≤ q_fib d`, degenerate zero-modulus directions
    `q_fib d = 0` included!) generalization of `PLHJ2`
    (`maurey_box_strong_midpoint_convex_subgaussian_mgf`): if `W` has midpoint defect at least
    `q_fib (x - y) / 8` on `[a, b]^D` and `(f x - f y) ^ 2 ≤ V_f * q_fib (x - y)` (`0 ≤ V_f`),
    then:
    1. `E_K (exp (t * f)) * E_K (exp (-(t * f))) ≤ exp (V_f * t ^ 2)`,
    2. `E_K (exp (t * (f - E_K f))) ≤ exp (V_f * t ^ 2)`. -/
theorem maurey_box_gaugeForm_subgaussian_mgf
    (D : ℕ) {a b V_f : ℝ} (hlt : a < b) (hVf : 0 ≤ V_f)
    {q_fib : (Fin D → ℝ) → ℝ} (hq_nn : ∀ d : Fin D → ℝ, 0 ≤ q_fib d)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - q_fib (fun i ↦ x i - y i) / 8)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      (f x - f y) ^ 2 ≤ V_f * q_fib (fun i ↦ x i - y i))
    (t : ℝ) :
    let E_K := boxProbExpect D a b W
    E_K (fun x ↦ Real.exp (t * f x)) * E_K (fun y ↦ Real.exp (-(t * f y))) ≤
      Real.exp (V_f * t ^ 2) ∧
    E_K (fun x ↦ Real.exp (t * (f x - E_K f))) ≤
      Real.exp (V_f * t ^ 2) := by
  intro E_K
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_c : Continuous w0 := Real.continuous_exp.comp hW_cont.neg
  have hZ_pos : 0 < boxIterIntegral D a b w0 :=
    boxIterIntegral_pos_of_continuous_pos hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
  let g₁ : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (t * f x) * w0 x
  let g₂ : (Fin D → ℝ) → ℝ := fun y ↦ Real.exp (-(t * f y)) * w0 y
  set C_t : ℝ := Real.exp (V_f * t ^ 2 / 2)
  let h : (Fin D → ℝ) → ℝ := fun u ↦ C_t * w0 u
  have hg₁_c : Continuous g₁ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_cont)).mul hw0_c
  have hg₂_c : Continuous g₂ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_cont).neg).mul hw0_c
  have hh_c : Continuous h := continuous_const.mul hw0_c
  have hmid : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      Real.sqrt (g₁ x * g₂ y) ≤ h (fun i ↦ (x i + y i) / 2) := by
    intro x y hx hy
    set Q : ℝ := q_fib (fun i ↦ x i - y i)
    set Δ : ℝ := f x - f y
    have hQ : 0 ≤ Q := hq_nn _
    have hΔ : Δ ^ 2 ≤ V_f * Q := hf_lip x y hx hy
    have hsq : (4 * t * Δ) ^ 2 ≤ (Q + 4 * V_f * t ^ 2) ^ 2 := by
      have h1 : (4 * t * Δ) ^ 2 ≤ 16 * t ^ 2 * (V_f * Q) := by
        calc (4 * t * Δ) ^ 2 = 16 * t ^ 2 * Δ ^ 2 := by ring
          _ ≤ 16 * t ^ 2 * (V_f * Q) := mul_le_mul_of_nonneg_left hΔ (by positivity)
      have h2 : 16 * t ^ 2 * (V_f * Q) ≤ (Q + 4 * V_f * t ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg (Q - 4 * V_f * t ^ 2)]
      exact h1.trans h2
    have hlin : 4 * t * Δ ≤ Q + 4 * V_f * t ^ 2 :=
      (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hw_mid := hW_sc x y hx hy
    have hexp_le : (t * Δ - (W x + W y)) / 2 ≤
        V_f * t ^ 2 / 2 - W (fun i ↦ (x i + y i) / 2) := by
      dsimp only [Q, Δ] at hlin ⊢
      linarith
    have hprod : g₁ x * g₂ y = (Real.exp ((t * Δ - (W x + W y)) / 2)) ^ 2 := by
      dsimp only [g₁, g₂, w0, Δ]
      calc Real.exp (t * f x) * Real.exp (-W x) *
            (Real.exp (-(t * f y)) * Real.exp (-W y))
          = Real.exp (t * (f x - f y) - (W x + W y)) := by
              rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
        _ = (Real.exp ((t * (f x - f y) - (W x + W y)) / 2)) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
    have hrhs : h (fun i ↦ (x i + y i) / 2) =
        Real.exp (V_f * t ^ 2 / 2 - W (fun i ↦ (x i + y i) / 2)) := by
      dsimp only [h, C_t, w0]
      rw [← Real.exp_add, ← sub_eq_add_neg]
    rw [hprod, Real.sqrt_sq (Real.exp_pos _).le, hrhs]
    exact Real.exp_le_exp.mpr hexp_le
  have hpl := prekopa_leindler_box_pos_midpoint hlt D hg₁_c hg₂_c hh_c
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmid
  have hh_int : boxIterIntegral D a b h = C_t * boxIterIntegral D a b w0 :=
    boxIterIntegral_const_mul_left D a b C_t hw0_c
  rw [hh_int] at hpl
  have hI₁_pos : 0 < boxIterIntegral D a b g₁ :=
    boxIterIntegral_pos_of_continuous_pos hlt D hg₁_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hI₂_pos : 0 < boxIterIntegral D a b g₂ :=
    boxIterIntegral_pos_of_continuous_pos hlt D hg₂_c
      (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hpl_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpl 2
  rw [Real.sq_sqrt (mul_nonneg hI₁_pos.le hI₂_pos.le), mul_pow] at hpl_sq
  have hC_sq : C_t ^ 2 = Real.exp (V_f * t ^ 2) := by
    dsimp only [C_t]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hC_sq] at hpl_sq
  have hpart1 : E_K (fun x ↦ Real.exp (t * f x)) * E_K (fun y ↦ Real.exp (-(t * f y))) ≤
      Real.exp (V_f * t ^ 2) := by
    dsimp only [E_K, boxProbExpect]
    change (boxIterIntegral D a b g₁ / boxIterIntegral D a b w0) *
        (boxIterIntegral D a b g₂ / boxIterIntegral D a b w0) ≤ _
    rw [div_mul_div_comm, ← sq, div_le_iff₀ (pow_pos hZ_pos 2)]
    exact hpl_sq
  refine ⟨hpart1, ?_⟩
  set μ : ℝ := E_K f
  have hμZ : boxIterIntegral D a b (fun y ↦ f y * w0 y) = μ * boxIterIntegral D a b w0 := by
    dsimp only [μ, E_K, boxProbExpect]
    exact (div_mul_cancel₀ _ hZ_pos.ne').symm
  have hlin_le : ∀ y : Fin D → ℝ, (∀ i, y i ∈ Set.Icc a b) →
      ((1 + t * μ) * w0 y + (-t) * (f y * w0 y)) ≤
        Real.exp (t * μ) * g₂ y := fun y _ ↦ by
    have h1 : 1 - t * (f y - μ) ≤ Real.exp (-(t * (f y - μ))) := by
      have he := Real.add_one_le_exp (-(t * (f y - μ)))
      linarith
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-W y)).le
    have hl : (1 - t * (f y - μ)) * Real.exp (-W y) =
        (1 + t * μ) * w0 y + (-t) * (f y * w0 y) := by dsimp only [w0]; ring
    have hr : Real.exp (-(t * (f y - μ))) * Real.exp (-W y) =
        Real.exp (t * μ) * g₂ y := by
      dsimp only [g₂, w0]
      rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rwa [hl, hr] at hm
  have hfw_c : Continuous fun y : Fin D → ℝ ↦ f y * w0 y := hf_cont.mul hw0_c
  have hcl1 : Continuous fun y : Fin D → ℝ ↦ (1 + t * μ) * w0 y :=
    continuous_const.mul hw0_c
  have hcl2 : Continuous fun y : Fin D → ℝ ↦ (-t) * (f y * w0 y) :=
    continuous_const.mul hfw_c
  have hint_l : boxIterIntegral D a b
        (fun y ↦ (1 + t * μ) * w0 y + (-t) * (f y * w0 y)) =
      boxIterIntegral D a b w0 := by
    rw [boxIterIntegral_add_cont D hcl1 hcl2,
      boxIterIntegral_const_mul_left D a b (1 + t * μ) hw0_c,
      boxIterIntegral_const_mul_left D a b (-t) hfw_c, hμZ]
    ring
  have hint_r : boxIterIntegral D a b (fun y ↦ Real.exp (t * μ) * g₂ y) =
      Real.exp (t * μ) * boxIterIntegral D a b g₂ :=
    boxIterIntegral_const_mul_left D a b (Real.exp (t * μ)) hg₂_c
  have hmono := boxIterIntegral_mono_on_box hlt.le D
    (f := fun y ↦ (1 + t * μ) * w0 y + (-t) * (f y * w0 y))
    (g := fun y ↦ Real.exp (t * μ) * g₂ y)
    (hcl1.add hcl2) (continuous_const.mul hg₂_c) hlin_le
  rw [hint_l, hint_r] at hmono
  have hone_le : 1 ≤ Real.exp (t * μ) * E_K (fun y ↦ Real.exp (-(t * f y))) := by
    dsimp only [E_K, boxProbExpect]
    change 1 ≤ Real.exp (t * μ) * (boxIterIntegral D a b g₂ / boxIterIntegral D a b w0)
    rw [← mul_div_assoc, one_le_div hZ_pos]
    exact hmono
  have hshift : E_K (fun x ↦ Real.exp (t * (f x - μ))) =
      Real.exp (-(t * μ)) * E_K (fun x ↦ Real.exp (t * f x)) := by
    dsimp only [E_K, boxProbExpect]
    have hfn : (fun x : Fin D → ℝ ↦ Real.exp (t * (f x - μ)) * Real.exp (-W x)) =
        fun x ↦ Real.exp (-(t * μ)) * g₁ x := by
      funext x; dsimp only [g₁, w0]
      rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hfn, boxIterIntegral_const_mul_left D a b (Real.exp (-(t * μ))) hg₁_c,
      mul_div_assoc]
  have hE1_nn : 0 ≤ E_K (fun x ↦ Real.exp (t * f x)) :=
    div_nonneg hI₁_pos.le hZ_pos.le
  rw [hshift]
  calc Real.exp (-(t * μ)) * E_K (fun x ↦ Real.exp (t * f x))
      ≤ Real.exp (-(t * μ)) * E_K (fun x ↦ Real.exp (t * f x)) *
          (Real.exp (t * μ) * E_K (fun y ↦ Real.exp (-(t * f y)))) :=
        le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hE1_nn) hone_le
    _ = E_K (fun x ↦ Real.exp (t * f x)) * E_K (fun y ↦ Real.exp (-(t * f y))) := by
        have hexp1 : Real.exp (-(t * μ)) * Real.exp (t * μ) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc Real.exp (-(t * μ)) * E_K (fun x ↦ Real.exp (t * f x)) *
              (Real.exp (t * μ) * E_K (fun y ↦ Real.exp (-(t * f y))))
            = (Real.exp (-(t * μ)) * Real.exp (t * μ)) *
                (E_K (fun x ↦ Real.exp (t * f x)) *
                  E_K (fun y ↦ Real.exp (-(t * f y)))) := by ring
          _ = _ := by rw [hexp1, one_mul]
    _ ≤ Real.exp (V_f * t ^ 2) := hpart1

/-- **`GFSC1b` (`boxMarginalNegLog_midpoint_defect_ge_of_gaugeForm` — Root 853 in `q_fib`).**
    Arbitrary non-negative gauge-form (`0 ≤ q_fib dx`, degenerate directions included!) version of
    Root 853 (`MBLD1`, `boxMarginalNegLog_midpoint_defect_ge`, §10(a)): if `Φ(·, ym)` has
    midpoint
    defect `q_fib (x - x') / 8`, the odd difference `s x = (Φ x y - Φ x y') / 2` satisfies
    `(s x - s x') ^ 2 ≤ V_s * q_fib (x - x')` (`0 ≤ V_s`), and `d₀ ≤ (Φ x y + Φ x y') / 2
    - Φ x ym`
    on `[a, b]^D`, then:
    `boxMarginalNegLog D a b Φ ym + (d₀ - V_s / 2) ≤
      (boxMarginalNegLog D a b Φ y + boxMarginalNegLog D a b Φ y') / 2`. -/
theorem boxMarginalNegLog_midpoint_defect_ge_of_gaugeForm
    {a b : ℝ} (hlt : a < b) (D : ℕ) {Y : Type*} {Φ : (Fin D → ℝ) → Y → ℝ} {y y' ym :
      Y}
    (hy : Continuous fun x ↦ Φ x y) (hy' : Continuous fun x ↦ Φ x y')
    (hym : Continuous fun x ↦ Φ x ym)
    {q_fib : (Fin D → ℝ) → ℝ} (hq_nn : ∀ dx : Fin D → ℝ, 0 ≤ q_fib dx)
    {V_s d₀ : ℝ} (hVs : 0 ≤ V_s)
    (hfib : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b)
      →
      Φ (fun i ↦ (x i + x' i) / 2) ym ≤
        (Φ x ym + Φ x' ym) / 2 - q_fib (fun i ↦ x i - x' i) / 8)
    (hs_lip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a
      b) →
      ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) ^ 2 ≤
        V_s * q_fib (fun i ↦ x i - x' i))
    (hdef : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      d₀ ≤ (Φ x y + Φ x y') / 2 - Φ x ym) :
    boxMarginalNegLog D a b Φ ym + (d₀ - V_s / 2) ≤
      (boxMarginalNegLog D a b Φ y + boxMarginalNegLog D a b Φ y') / 2 := by
  have hs_c : Continuous fun x : Fin D → ℝ ↦ (Φ x y - Φ x y') / 2 :=
    (hy.sub hy').div_const 2
  have hgm : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x ym) :=
    Real.continuous_exp.comp hym.neg
  have hgy : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x y) :=
    Real.continuous_exp.comp hy.neg
  have hgy' : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x y') :=
    Real.continuous_exp.comp hy'.neg
  have hZm := boxIterIntegral_pos_of_continuous_pos hlt D hgm (fun _ _ ↦ Real.exp_pos _)
  have hZy := boxIterIntegral_pos_of_continuous_pos hlt D hgy (fun _ _ ↦ Real.exp_pos _)
  have hZy' := boxIterIntegral_pos_of_continuous_pos hlt D hgy' (fun _ _ ↦ Real.exp_pos _)
  have hφm : Continuous fun x : Fin D → ℝ ↦
      Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym) :=
    (Real.continuous_exp.comp (continuous_const.mul hs_c).neg).mul hgm
  have hφp : Continuous fun x : Fin D → ℝ ↦
      Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym) :=
    (Real.continuous_exp.comp (continuous_const.mul hs_c)).mul hgm
  have hIm := boxIterIntegral_pos_of_continuous_pos hlt D hφm
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hIp := boxIterIntegral_pos_of_continuous_pos hlt D hφp
    (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hm1 : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y)) ≤
      Real.exp (-d₀) * boxIterIntegral D a b
        (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym)) := by
    refine (boxIterIntegral_mono_on_box hlt.le D
      (f := fun x ↦ Real.exp (-Φ x y))
      (g := fun x ↦ Real.exp (-d₀) *
        (Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym)))
      hgy (continuous_const.mul hφm)
      fun x hx ↦ ?_).trans_eq (boxIterIntegral_const_mul_left D a b (Real.exp (-d₀)) hφm)
    have hd := hdef x hx
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm2 : boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x y')) ≤
      Real.exp (-d₀) * boxIterIntegral D a b
        (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)) := by
    refine (boxIterIntegral_mono_on_box hlt.le D
      (f := fun x ↦ Real.exp (-Φ x y'))
      (g := fun x ↦ Real.exp (-d₀) *
        (Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)))
      hgy' (continuous_const.mul hφp)
      fun x hx ↦ ?_).trans_eq (boxIterIntegral_const_mul_left D a b (Real.exp (-d₀)) hφp)
    have hd := hdef x hx
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hM1 := (maurey_box_gaugeForm_subgaussian_mgf D hlt hVs hq_nn hym hs_c hfib hs_lip 1).1
  rw [one_pow, mul_one] at hM1
  dsimp only [boxProbExpect] at hM1
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hZm hZm)] at hM1
  have hprod := mul_le_mul hm1 hm2 hZy'.le
    (mul_nonneg (Real.exp_pos _).le hIm.le)
  have hrw : (Real.exp (-d₀) * boxIterIntegral D a b
        (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym))) *
      (Real.exp (-d₀) * boxIterIntegral D a b
        (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym))) =
      Real.exp (-d₀) * Real.exp (-d₀) *
        (boxIterIntegral D a b
          (fun x ↦ Real.exp (1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)) *
         boxIterIntegral D a b
          (fun x ↦ Real.exp (-(1 * ((Φ x y - Φ x y') / 2))) * Real.exp (-Φ x ym))) := by ring
  rw [hrw] at hprod
  have hfin := hprod.trans (mul_le_mul_of_nonneg_left hM1
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hC1 : Real.exp (-d₀) * Real.exp (-d₀) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  have hC2 : Real.exp V_s * (boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) *
      boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym))) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (mul_pos hZm hZm).ne'
  have hlog := Real.log_le_log (mul_pos hZy hZy') hfin
  rw [Real.log_mul hZy.ne' hZy'.ne', Real.log_mul hC1 hC2,
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos V_s).ne' (mul_pos hZm hZm).ne',
    Real.log_mul hZm.ne' hZm.ne', Real.log_exp, Real.log_exp] at hlog
  unfold boxMarginalNegLog
  linarith

/-- **`GFSC1c` (`boxMarginalNegLog_midpoint_defect_ge_on_average_of_gaugeForm` — Root 854 in
    `q_fib`).**
    Convexity on average in the fibre's own non-negative gauge form `q_fib` (`∀ dx, 0 ≤ q_fib
    dx`,
    degenerate directions included!): if `d + lam x ≤ (Φ x y + Φ x y') / 2 - Φ x ym` on `[a,
    b]^D`
    with `(lam x - lam x') ^ 2 ≤ V_lam * q_fib (x - x')` and
    `((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) ^ 2 ≤ V_s * q_fib (x - x')`, then:
    `boxMarginalNegLog D a b Φ ym +
      (d + E_ym[lam] - (Real.sqrt V_lam + Real.sqrt V_s) ^ 2) ≤
      (boxMarginalNegLog D a b Φ y + boxMarginalNegLog D a b Φ y') / 2`. -/
theorem boxMarginalNegLog_midpoint_defect_ge_on_average_of_gaugeForm
    {a b : ℝ} (hlt : a < b) (D : ℕ) {Y : Type*} {Φ : (Fin D → ℝ) → Y → ℝ} {y y' ym :
      Y}
    (hy : Continuous fun x ↦ Φ x y) (hy' : Continuous fun x ↦ Φ x y')
    (hym : Continuous fun x ↦ Φ x ym) {lam : (Fin D → ℝ) → ℝ} (hlam : Continuous lam)
    {q_fib : (Fin D → ℝ) → ℝ} (hq_nn : ∀ dx : Fin D → ℝ, 0 ≤ q_fib dx)
    {V_lam V_s d : ℝ} (hVlam : 0 ≤ V_lam) (hVs : 0 ≤ V_s)
    (hfib : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b)
      →
      Φ (fun i ↦ (x i + x' i) / 2) ym ≤
        (Φ x ym + Φ x' ym) / 2 - q_fib (fun i ↦ x i - x' i) / 8)
    (hs_lip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a
      b) →
      ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) ^ 2 ≤
        V_s * q_fib (fun i ↦ x i - x' i))
    (hlam_lip : ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc
      a b) →
      (lam x - lam x') ^ 2 ≤ V_lam * q_fib (fun i ↦ x i - x' i))
    (hdef : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      d + lam x ≤ (Φ x y + Φ x y') / 2 - Φ x ym) :
    boxMarginalNegLog D a b Φ ym +
        (d + boxProbExpect D a b (fun x ↦ Φ x ym) lam -
          (Real.sqrt V_lam + Real.sqrt V_s) ^ 2) ≤
      (boxMarginalNegLog D a b Φ y + boxMarginalNegLog D a b Φ y') / 2 := by
  have hs_c : Continuous fun x : Fin D → ℝ ↦ (Φ x y - Φ x y') / 2 :=
    (hy.sub hy').div_const 2
  set V_tot : ℝ := (Real.sqrt V_lam + Real.sqrt V_s) ^ 2
  have hVtot : 0 ≤ V_tot := sq_nonneg _
  have hsum_lip : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      ((lam x + sgn * ((Φ x y - Φ x y') / 2)) -
        (lam x' + sgn * ((Φ x' y - Φ x' y') / 2))) ^ 2 ≤
        V_tot * q_fib (fun i ↦ x i - x' i) := fun sgn hsgn x x' hx hx' ↦ by
    set Q := q_fib (fun i ↦ x i - x' i)
    have hQ : 0 ≤ Q := hq_nn _
    set dl := lam x - lam x'
    set ds := sgn * ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2)
    have hdl_sq : dl ^ 2 ≤ (Real.sqrt V_lam * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hVlam, Real.sq_sqrt hQ]
      exact hlam_lip x x' hx hx'
    have hds_sq : ds ^ 2 ≤ (Real.sqrt V_s * Real.sqrt Q) ^ 2 := by
      dsimp only [ds]
      rw [mul_pow, hsgn, one_mul, mul_pow, Real.sq_sqrt hVs, Real.sq_sqrt hQ]
      exact hs_lip x x' hx hx'
    have hdl_abs : |dl| ≤ Real.sqrt V_lam * Real.sqrt Q :=
      abs_le.mpr (abs_le_of_sq_le_sq' hdl_sq
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hds_abs : |ds| ≤ Real.sqrt V_s * Real.sqrt Q :=
      abs_le.mpr (abs_le_of_sq_le_sq' hds_sq
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hrew : (lam x + sgn * ((Φ x y - Φ x y') / 2)) -
        (lam x' + sgn * ((Φ x' y - Φ x' y') / 2)) = dl + ds := by
      dsimp only [dl, ds]; ring
    rw [hrew]
    have hab : |dl + ds| ≤ (Real.sqrt V_lam + Real.sqrt V_s) * Real.sqrt Q := by
      have ht := abs_add_le dl ds
      linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hQ] at hsq
    exact hsq
  have henv : ∀ {f Ψ : (Fin D → ℝ) → ℝ}, Continuous f → Continuous Ψ →
      (∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        (f x - f x') ^ 2 ≤ V_tot * q_fib (fun i ↦ x i - x' i)) →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → d + f x + Φ x ym ≤ Ψ x) →
      Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-Ψ x))) ≤
        -d - boxProbExpect D a b (fun x ↦ Φ x ym) f + V_tot +
          Real.log (boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym))) :=
    fun {f Ψ} hf hΨ hfl hpt ↦ by
      set μ := boxProbExpect D a b (fun x ↦ Φ x ym) f
      have hM2 := (maurey_box_gaugeForm_subgaussian_mgf D hlt hVtot hq_nn hym hf
        hfib hfl (-1)).2
      have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rw [h1, mul_one] at hM2
      have hgW : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x ym) :=
        Real.continuous_exp.comp hym.neg
      have hgΨ : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Ψ x) :=
        Real.continuous_exp.comp hΨ.neg
      have hg : Continuous fun x : Fin D → ℝ ↦
          Real.exp (-1 * (f x - μ)) * Real.exp (-Φ x ym) :=
        (Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))).mul hgW
      have hZm := boxIterIntegral_pos_of_continuous_pos hlt D hgW (fun _ _ ↦ Real.exp_pos _)
      have hZΨ := boxIterIntegral_pos_of_continuous_pos hlt D hgΨ (fun _ _ ↦ Real.exp_pos _)
      have hIg := boxIterIntegral_pos_of_continuous_pos hlt D hg
        (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
      have hmono : boxIterIntegral D a b (fun x ↦ Real.exp (-Ψ x)) ≤
          Real.exp (-d - μ) *
            (boxProbExpect D a b (fun x ↦ Φ x ym) (fun x ↦ Real.exp (-1 * (f x - μ))) *
              boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym))) := by
        have hE : boxProbExpect D a b (fun x ↦ Φ x ym)
              (fun x ↦ Real.exp (-1 * (f x - μ))) *
            boxIterIntegral D a b (fun x ↦ Real.exp (-Φ x ym)) =
            boxIterIntegral D a b
              (fun x ↦ Real.exp (-1 * (f x - μ)) * Real.exp (-Φ x ym)) :=
          div_mul_cancel₀ _ hZm.ne'
        rw [hE, ← boxIterIntegral_const_mul_left D a b (Real.exp (-d - μ)) hg]
        refine boxIterIntegral_mono_on_box hlt.le D
          (f := fun x ↦ Real.exp (-Ψ x))
          (g := fun x ↦ Real.exp (-d - μ) *
            (Real.exp (-1 * (f x - μ)) * Real.exp (-Φ x ym)))
          hgΨ (continuous_const.mul hg) fun x hx ↦ ?_
        have hp := hpt x hx
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hEp : 0 < boxProbExpect D a b (fun x ↦ Φ x ym)
          (fun x ↦ Real.exp (-1 * (f x - μ))) := div_pos hIg hZm
      have hlog := Real.log_le_log hZΨ hmono
      rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hEp hZm).ne',
        Real.log_mul hEp.ne' hZm.ne', Real.log_exp] at hlog
      have hlogE := Real.log_le_log hEp hM2
      rw [Real.log_exp] at hlogE
      dsimp only [μ] at hlog
      linarith
  have hf1 : Continuous fun x : Fin D → ℝ ↦ lam x + 1 * ((Φ x y - Φ x y') / 2) :=
    hlam.add (continuous_const.mul hs_c)
  have hf2 : Continuous fun x : Fin D → ℝ ↦ lam x + (-1) * ((Φ x y - Φ x y') / 2) :=
    hlam.add (continuous_const.mul hs_c)
  have hA := henv hf1 hy (hsum_lip 1 (by norm_num))
    (fun x hx ↦ by linarith [hdef x hx])
  have hB := henv hf2 hy' (hsum_lip (-1) (by norm_num))
    (fun x hx ↦ by linarith [hdef x hx])
  have hgm : Continuous fun x : Fin D → ℝ ↦ Real.exp (-Φ x ym) :=
    Real.continuous_exp.comp hym.neg
  have hZm := boxIterIntegral_pos_of_continuous_pos hlt D hgm (fun _ _ ↦ Real.exp_pos _)
  have hmean_sum :
      boxProbExpect D a b (fun x ↦ Φ x ym)
          (fun x ↦ lam x + 1 * ((Φ x y - Φ x y') / 2)) +
        boxProbExpect D a b (fun x ↦ Φ x ym)
          (fun x ↦ lam x + (-1) * ((Φ x y - Φ x y') / 2)) =
      2 * boxProbExpect D a b (fun x ↦ Φ x ym) lam := by
    dsimp only [boxProbExpect]
    rw [← add_div]
    have hfg1 : Continuous fun x : Fin D → ℝ ↦
        (lam x + 1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym) := hf1.mul hgm
    have hfg2 : Continuous fun x : Fin D → ℝ ↦
        (lam x + (-1) * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym) := hf2.mul hgm
    have hlg : Continuous fun x : Fin D → ℝ ↦ lam x * Real.exp (-Φ x ym) := hlam.mul hgm
    rw [← boxIterIntegral_add_cont D hfg1 hfg2]
    have hfn : (fun x : Fin D → ℝ ↦
          (lam x + 1 * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym) +
            (lam x + (-1) * ((Φ x y - Φ x y') / 2)) * Real.exp (-Φ x ym)) =
        fun x ↦ 2 * (lam x * Real.exp (-Φ x ym)) := by
      funext x; ring
    rw [hfn, boxIterIntegral_const_mul_left D a b 2 hlg, mul_div_assoc]
  unfold boxMarginalNegLog
  linarith

/-!
## Section 2 (`GFSC2`): Exact Multi-Dimensional PSD Matrix Schur Complement (Degenerate Directions
   Included, Zero Scalar Loss)
-/

/-- **`GFSC2a` (`psd_bilinear_cauchy_schwarz`).**
    Cauchy–Schwarz inequality for **every** symmetric positive-semidefinite matrix `A` on `ℝ^D`
    (`ker A ≠ 0` allowed, zero spectral theorem):
    `(dotProduct u (A.mulVec v)) ^ 2 ≤ dotProduct u (A.mulVec u) * dotProduct v (A.mulVec v)`. -/
theorem psd_bilinear_cauchy_schwarz {D : ℕ}
    {A : Matrix (Fin D) (Fin D) ℝ} (hA_sym : A.transpose = A)
    (hA_psd : ∀ w : Fin D → ℝ, 0 ≤ dotProduct w (A.mulVec w))
    (u v : Fin D → ℝ) :
    (dotProduct u (A.mulVec v)) ^ 2 ≤
      dotProduct u (A.mulVec u) * dotProduct v (A.mulVec v) := by
  have hsym_uv : dotProduct v (A.mulVec u) = dotProduct u (A.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_sym, dotProduct_comm]
  have hquad : ∀ s : ℝ,
      0 ≤ dotProduct u (A.mulVec u) + 2 * s * dotProduct u (A.mulVec v) +
        s ^ 2 * dotProduct v (A.mulVec v) := fun s ↦ by
    have hp := hA_psd (u + s • v)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, hsym_uv, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hp
    nlinarith only [hp]
  have hu_nn : 0 ≤ dotProduct u (A.mulVec u) := hA_psd u
  have hv_nn : 0 ≤ dotProduct v (A.mulVec v) := hA_psd v
  by_cases hv0 : dotProduct v (A.mulVec v) = 0
  · have hb0 : dotProduct u (A.mulVec v) = 0 := by
      by_contra hne
      have hq := hquad (-(dotProduct u (A.mulVec u) + 1) / dotProduct u (A.mulVec v))
      rw [hv0, mul_zero, add_zero] at hq
      have hmul : 2 * (-(dotProduct u (A.mulVec u) + 1) / dotProduct u (A.mulVec v)) *
            dotProduct u (A.mulVec v) = -2 * (dotProduct u (A.mulVec u) + 1) := by
        field_simp [hne]
      rw [hmul] at hq
      linarith
    rw [hb0, hv0]; norm_num
  · have hvp : 0 < dotProduct v (A.mulVec v) := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    have hq := hquad (-dotProduct u (A.mulVec v) / dotProduct v (A.mulVec v))
    have hmul := mul_nonneg hq hvp.le
    have hident : (dotProduct u (A.mulVec u) +
          2 * (-dotProduct u (A.mulVec v) / dotProduct v (A.mulVec v)) *
            dotProduct u (A.mulVec v) +
          (-dotProduct u (A.mulVec v) / dotProduct v (A.mulVec v)) ^ 2 *
            dotProduct v (A.mulVec v)) * dotProduct v (A.mulVec v) =
        dotProduct u (A.mulVec u) * dotProduct v (A.mulVec v) -
          (dotProduct u (A.mulVec v)) ^ 2 := by
      field_simp [hvp.ne']; ring
    linarith

/-- **`GFSC2b` (`quadraticTwoBlock_exact_matrix_schur_marginal_defect` — §10(a) Multi-D KAT).**
    For **every** multi-dimensional two-block quadratic density
    `Φ(x, y) = (1 / 2) ⟨x, A x⟩ - ⟨x, B y⟩ + (1 / 2) ⟨y, C y⟩` on `[a, b]^{D₁} ×
    ℝ^{D₂}` with
    symmetric PSD `A` (`ker A ≠ 0` allowed!) and symmetric `C`, whenever `A.mulVec w = B.mulVec
    dy`
    (`dy = y - y'`), `GFSC1b` certifies the **exact matrix Schur complement**
    `(1 / 8) * (⟨dy, C dy⟩ - ⟨w, B dy⟩)` on `boxMarginalNegLog` with zero scalar loss. -/
theorem quadraticTwoBlock_exact_matrix_schur_marginal_defect
    {a b : ℝ} (hlt : a < b) (D₁ D₂ : ℕ)
    {A : Matrix (Fin D₁) (Fin D₁) ℝ} (hA_sym : A.transpose = A)
    (hA_psd : ∀ u : Fin D₁ → ℝ, 0 ≤ dotProduct u (A.mulVec u))
    (B : Matrix (Fin D₁) (Fin D₂) ℝ)
    {C : Matrix (Fin D₂) (Fin D₂) ℝ} (hC_sym : C.transpose = C)
    (y y' : Fin D₂ → ℝ) (w : Fin D₁ → ℝ)
    (hw : A.mulVec w = B.mulVec (fun j ↦ y j - y' j)) :
    let Φ : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ := fun x y_v ↦
      (1 / 2 : ℝ) * dotProduct x (A.mulVec x) -
        dotProduct x (B.mulVec y_v) +
        (1 / 2 : ℝ) * dotProduct y_v (C.mulVec y_v)
    let ym : Fin D₂ → ℝ := fun j ↦ (y j + y' j) / 2
    let dy : Fin D₂ → ℝ := fun j ↦ y j - y' j
    boxMarginalNegLog D₁ a b Φ ym +
        (1 / 8 : ℝ) * (dotProduct dy (C.mulVec dy) - dotProduct w (B.mulVec dy)) ≤
      (boxMarginalNegLog D₁ a b Φ y + boxMarginalNegLog D₁ a b Φ y') / 2 := by
  intro Φ ym dy
  have hΦ_cont : ∀ y_v : Fin D₂ → ℝ, Continuous fun x : Fin D₁ → ℝ ↦ Φ x y_v :=
    fun y_v ↦ by
      dsimp only [Φ, dotProduct, Matrix.mulVec]
      refine ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_apply j)))).sub
        (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)).add
        continuous_const
  have hpar_M : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), M.transpose = M →
      ∀ u u' : Fin n → ℝ,
        ((1 / 2 : ℝ) * dotProduct u (M.mulVec u) +
          (1 / 2 : ℝ) * dotProduct u' (M.mulVec u')) / 2 -
          (1 / 2 : ℝ) * dotProduct (fun i ↦ (u i + u' i) / 2)
            (M.mulVec (fun i ↦ (u i + u' i) / 2)) =
        (1 / 8 : ℝ) * dotProduct (fun i ↦ u i - u' i)
          (M.mulVec (fun i ↦ u i - u' i)) := fun {n} M hMs u u' ↦ by
    have hmid_v : (fun i : Fin n ↦ (u i + u' i) / 2) = (1 / 2 : ℝ) • (u + u') := by
      funext i; dsimp; ring
    have hsub_v : (fun i : Fin n ↦ u i - u' i) = u - u' := rfl
    have hsym_uu' : dotProduct u' (M.mulVec u) = dotProduct u (M.mulVec u') := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs, dotProduct_comm]
    rw [hmid_v, hsub_v, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
      dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym_uu',
      smul_eq_mul, smul_eq_mul]
    ring
  let q_fib : (Fin D₁ → ℝ) → ℝ := fun dx ↦ dotProduct dx (A.mulVec dx)
  set V_s : ℝ := (1 / 4 : ℝ) * dotProduct w (A.mulVec w)
  have hVs_nn : 0 ≤ V_s := mul_nonneg (by norm_num) (hA_psd w)
  have hfib : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc
    a b) →
      Φ (fun i ↦ (x i + x' i) / 2) ym ≤
        (Φ x ym + Φ x' ym) / 2 - q_fib (fun i ↦ x i - x' i) / 8 :=
    fun x x' _ _ ↦ by
      have hp := hpar_M A hA_sym x x'
      have hlin_b : dotProduct (fun i ↦ (x i + x' i) / 2) (B.mulVec ym) =
          (dotProduct x (B.mulVec ym) + dotProduct x' (B.mulVec ym)) / 2 := by
        have hm : (fun i : Fin D₁ ↦ (x i + x' i) / 2) = (1 / 2 : ℝ) • (x + x') := by
          funext i; dsimp; ring
        rw [hm, smul_dotProduct, add_dotProduct, smul_eq_mul]; ring
      dsimp only [Φ, q_fib]
      linarith
  have hdef : ∀ x : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      (1 / 8 : ℝ) * dotProduct dy (C.mulVec dy) ≤
        (Φ x y + Φ x y') / 2 - Φ x ym := fun x _ ↦ by
    have hp := hpar_M C hC_sym y y'
    have hlin_y : dotProduct x (B.mulVec ym) =
        (dotProduct x (B.mulVec y) + dotProduct x (B.mulVec y')) / 2 := by
      have hm : ym = (1 / 2 : ℝ) • (y + y') := by funext j; dsimp [ym]; ring
      rw [hm, Matrix.mulVec_smul, Matrix.mulVec_add, dotProduct_smul, dotProduct_add,
        smul_eq_mul]
      ring
    dsimp only [Φ, dy] at hp ⊢
    linarith
  have hs_lip : ∀ x x' : Fin D₁ → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈
    Set.Icc a b) →
      ((Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2) ^ 2 ≤
        V_s * q_fib (fun i ↦ x i - x' i) := fun x x' _ _ ↦ by
    set dx : Fin D₁ → ℝ := fun i ↦ x i - x' i
    have hs_eq : (Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2 =
        -(1 / 2 : ℝ) * dotProduct dx (A.mulVec w) := by
      have hdy_eq : B.mulVec y - B.mulVec y' = A.mulVec w := by
        rw [← Matrix.mulVec_sub]; exact hw.symm
      have h1 : (Φ x y - Φ x y') / 2 - (Φ x' y - Φ x' y') / 2 =
          -(1 / 2 : ℝ) * (dotProduct x (B.mulVec y - B.mulVec y') -
            dotProduct x' (B.mulVec y - B.mulVec y')) := by
        dsimp only [Φ]
        simp only [dotProduct_sub]
        ring
      rw [h1, hdy_eq, ← sub_dotProduct]; rfl
    rw [hs_eq, mul_pow]
    have hcs := psd_bilinear_cauchy_schwarz hA_sym hA_psd dx w
    dsimp only [V_s, q_fib, dx] at hcs ⊢
    nlinarith only [hcs]
  have hmain := boxMarginalNegLog_midpoint_defect_ge_of_gaugeForm hlt D₁
    (hΦ_cont y) (hΦ_cont y') (hΦ_cont ym) hA_psd hVs_nn hfib hs_lip hdef
  have hV_eq : V_s / 2 = (1 / 8 : ℝ) * dotProduct w (B.mulVec dy) := by
    dsimp only [V_s, dy]; rw [hw]; ring
  linarith

/-!
## Section 3 (`GFSC3`): 4D Trilinear Half-Link Cochain Subdivision Lift `trilinearHalfLinkLift4D`
   (§10(b) Factor-`1` Plaquette Curl Transfer & Pure-Curl Stapled Defect)
-/

private abbrev PlaqPlane4D : Type := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- Componentwise Boolean AND on `Fin 4 → Bool`. -/
def maskAnd4D (ξ ζ : Fin 4 → Bool) : Fin 4 → Bool :=
  fun ρ ↦ ξ ρ && ζ ρ

/-- Shifts a coarse site `z : Site4D Nc` by `boolStep (m ρ) ∈ {0, 1}` along each axis `ρ`. -/
def shiftSiteByMask {Nc : Fin 4 → ℕ} (z : Site4D Nc) (m : Fin 4 → Bool) : Site4D Nc :=
  z + fineOffset (Nf := Nc) m

/-- 4D multilinear (`16`-vertex hypercube) site interpolation `I_site g` across `Nf = 2 * Nc`. -/
def trilinearSiteInterp4D {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nc → E) (y : Site4D Nf) : E :=
  let q := (blockSiteEquiv hNf).symm y
  (1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool, g (shiftSiteByMask q.1 (maskAnd4D q.2 ζ))

/-- 4D trilinear half-link cochain subdivision lift `S_trilin Y` (`PoC-23` `K2`, §10(b)):
    places `(1 / 2)` along `e.2` and averages multilinearly over the `3` transverse axes. -/
def trilinearHalfLinkLift4D {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (e : Link4D Nf) : E :=
  let q := (blockSiteEquiv hNf).symm e.1
  let ξ_p := Function.update q.2 e.2 false
  (1 / 32 : ℝ) • ∑ ζ : Fin 4 → Bool, Y (shiftSiteByMask q.1 (maskAnd4D ξ_p ζ), e.2)

/-- Transverse `2`-axis bilinear average of a coarse plaquette field `C : Plaquette4D Nc → E`
    at fine sub-cell parity `ξ` in plane `pq`. -/
def transversePlaqAvg4D {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Nc : Fin 4 → ℕ}
    (C : Plaquette4D Nc → E) (z : Site4D Nc) (ξ : Fin 4 → Bool) (pq : PlaqPlane4D) : E :=
  let ξ_pp := Function.update (Function.update ξ pq.1.1 false) pq.1.2 false
  (1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool, C (shiftSiteByMask z (maskAnd4D ξ_pp ζ), pq)

/-- Discrete lattice gradient `(d g)(x, μ) = g (shiftSite4D x μ) - g x`. -/
def latticeGrad4D {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (g : Site4D N → E) : Link4D N → E :=
  fun e ↦ g (shiftSite4D e.1 e.2) - g e.1

section TrilinearCochainHelpers

private lemma shiftSite4D_eq_add_single_gfsc {N : Fin 4 → ℕ} (z : Site4D N) (μ : Fin 4) :
    shiftSite4D z μ = z + Pi.single μ 1 := by
  funext ρ
  by_cases h : ρ = μ
  · subst h; simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private lemma shiftSiteByMask_comm_shiftSite4D {Nc : Fin 4 → ℕ}
    (z : Site4D Nc) (m : Fin 4 → Bool) (μ : Fin 4) :
    shiftSiteByMask (shiftSite4D z μ) m = shiftSite4D (shiftSiteByMask z m) μ := by
  unfold shiftSiteByMask
  rw [shiftSite4D_eq_add_single_gfsc, shiftSite4D_eq_add_single_gfsc]
  abel

private lemma shiftSiteByMask_update_true {Nc : Fin 4 → ℕ}
    (z : Site4D Nc) {m : Fin 4 → Bool} {μ : Fin 4} (hm : m μ = false) :
    shiftSiteByMask z (Function.update m μ true) = shiftSite4D (shiftSiteByMask z m) μ := by
  unfold shiftSiteByMask
  rw [shiftSite4D_eq_add_single_gfsc]
  funext ρ
  by_cases h : ρ = μ
  · subst h; simp [fineOffset, boolStep, hm]
  · simp [fineOffset, h]

private lemma shiftSiteByMask_sum_eq {α : Type*} [AddCommMonoid α]
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (m : Fin 4 → Bool) (f : Site4D Nc → α) :
    (∑ z : Site4D Nc, f (shiftSiteByMask z m)) = ∑ z : Site4D Nc, f z :=
  Equiv.sum_comp (Equiv.addRight (fineOffset (Nf := Nc) m)) f

private lemma shiftSite4D_blockSite4D_false_gfsc {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma shiftSite4D_blockSite4D_true_gfsc {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = true) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) (shiftSite4D z ν) (Function.update ξ ν false) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp only [shiftSite4D, blockSite4D, dblSite4D, fineOffset, boolStep, hξ,
      Bool.cond_true, Function.update_self, Bool.cond_false, Pi.add_apply,
      Nat.cast_zero, add_zero]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, blockSite4D, fineOffset, dblSite4D, h]

/-- Splits `Fin 4 → Bool` along one axis `μ : Fin 4` into `Bool × { ζ // ζ μ = false }`. -/
private def splitOneAxisEquiv (μ : Fin 4) :
    (Bool × { ζ : Fin 4 → Bool // ζ μ = false }) ≃ (Fin 4 → Bool) where
  toFun p := Function.update p.2.1 μ p.1
  invFun ζ := (ζ μ, ⟨Function.update ζ μ false, by simp⟩)
  left_inv := fun ⟨b, ⟨ζ₀, h0⟩⟩ ↦ by
    apply Prod.ext
    · simp
    · apply Subtype.ext; funext ρ
      by_cases h : ρ = μ
      · subst h; simp [h0]
      · simp [h]
  right_inv ζ := by
    funext ρ
    by_cases h : ρ = μ
    · subst h; simp
    · simp [h]

/-- Splits `Fin 4 → Bool` along two distinct axes `μ ≠ ν` into
    `(Bool × Bool) × { ζ // ζ μ = false ∧ ζ ν = false }`. -/
private def splitTwoAxesEquiv {μ ν : Fin 4} (hne : μ ≠ ν) :
    ((Bool × Bool) × { ζ : Fin 4 → Bool // ζ μ = false ∧ ζ ν = false }) ≃
      (Fin 4 → Bool) where
  toFun p := Function.update (Function.update p.2.1 μ p.1.1) ν p.1.2
  invFun ζ := ((ζ μ, ζ ν),
    ⟨Function.update (Function.update ζ μ false) ν false, by
      refine ⟨?_, by simp⟩
      rw [Function.update_of_ne hne, Function.update_self]⟩)
  left_inv := fun ⟨⟨b₁, b₂⟩, ⟨ζ₀, hμ0, hν0⟩⟩ ↦ by
    apply Prod.ext
    · apply Prod.ext
      · simp [hne]
      · simp
    · apply Subtype.ext; funext ρ
      by_cases h1 : ρ = ν
      · subst h1; simp [hν0]
      · by_cases h2 : ρ = μ
        · subst h2; simp [h1, hμ0]
        · simp [h1, h2]
  right_inv ζ := by
    funext ρ
    by_cases h1 : ρ = ν
    · subst h1; simp
    · by_cases h2 : ρ = μ
      · subst h2; simp [h1]
      · simp [h1, h2]

private lemma norm_avg16_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : (Fin 4 → Bool) → E) :
    ‖(1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool, v ζ‖ ^ 2 ≤
      (1 / 16 : ℝ) * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hn : ‖(1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool, v ζ‖ ≤
      (1 / 16 : ℝ) * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcs : (∑ ζ : Fin 4 → Bool, ‖v ζ‖) ^ 2 ≤
      16 * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ ^ 2 := by
    have hdiff : 16 * (∑ ζ : Fin 4 → Bool, ‖v ζ‖ ^ 2) -
        (∑ ζ : Fin 4 → Bool, ‖v ζ‖) ^ 2 =
        (1 / 2 : ℝ) * ∑ ζ₁ : Fin 4 → Bool, ∑ ζ₂ : Fin 4 → Bool,
          (‖v ζ₁‖ - ‖v ζ₂‖) ^ 2 := by
      have hpt : ∀ ζ₁ ζ₂ : Fin 4 → Bool,
          (‖v ζ₁‖ - ‖v ζ₂‖) ^ 2 = ‖v ζ₁‖ ^ 2 - 2 * (‖v ζ₁‖ * ‖v
            ζ₂‖) + ‖v ζ₂‖ ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ ζ₁ : Fin 4 → Bool, ∑ ζ₂ : Fin 4 → Bool,
        (‖v ζ₁‖ - ‖v ζ₂‖) ^ 2 :=
      mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  calc ‖(1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool, v ζ‖ ^ 2
      ≤ ((1 / 16 : ℝ) * ∑ ζ : Fin 4 → Bool, ‖v ζ‖) ^ 2 := hsq
    _ = (1 / 256 : ℝ) * (∑ ζ : Fin 4 → Bool, ‖v ζ‖) ^ 2 := by ring
    _ ≤ (1 / 256 : ℝ) * (16 * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ = (1 / 16 : ℝ) * ∑ ζ : Fin 4 → Bool, ‖v ζ‖ ^ 2 := by ring

end TrilinearCochainHelpers

/-- **`GFSC3a` (`trilinearHalfLinkLift4D_coarseGrad_eq_fineGrad` — `PoC-23` `K2-grad`).**
    Exact 0-to-1 cochain property: `S_trilin (d_c g) = d_f (I_site g)` on every fine link
    `e : Link4D Nf`, whence pure coarse gauge gradients lift to exact zero-curl fine gradients! -/
theorem trilinearHalfLinkLift4D_coarseGrad_eq_fineGrad
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nc → E) :
    trilinearHalfLinkLift4D hNf (latticeGrad4D g) =
      latticeGrad4D (trilinearSiteInterp4D hNf g) := by
  funext e
  let q := (blockSiteEquiv hNf).symm e.1
  have hq_def : q = (blockSiteEquiv hNf).symm e.1 := rfl
  rcases q with ⟨z, ξ⟩
  have he1 : e.1 = blockSite4D (Nf := Nf) z ξ := by
    change e.1 = blockSiteEquiv hNf (z, ξ)
    rw [hq_def, (blockSiteEquiv hNf).apply_symm_apply]
  have he : e = (blockSite4D (Nf := Nf) z ξ, e.2) := Prod.ext he1 rfl
  set μ := e.2
  rw [he]
  have hsymm_any : ∀ (w : Site4D Nc) (η : Fin 4 → Bool),
      (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) w η) = (w, η) :=
    fun w η ↦ (blockSiteEquiv hNf).symm_apply_apply (w, η)
  set ξ_p := Function.update ξ μ false
  have hm0 : ∀ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false },
      (maskAnd4D ξ_p ζ₀.1) μ = false := fun _ ↦ by
    dsimp [maskAnd4D, ξ_p]; simp
  have hmask_indep : ∀ (b : Bool) (ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false }),
      maskAnd4D (Function.update ξ μ false) (splitOneAxisEquiv μ (b, ζ₀)) =
        maskAnd4D ξ_p ζ₀.1 :=
    fun b ζ₀ ↦ by
      funext ρ; dsimp [maskAnd4D, splitOneAxisEquiv, ξ_p]
      by_cases h : ρ = μ
      · subst h; simp
      · simp [h]
  unfold trilinearHalfLinkLift4D latticeGrad4D trilinearSiteInterp4D
  dsimp only
  rw [hsymm_any z ξ]
  dsimp only
  rw [← Equiv.sum_comp (splitOneAxisEquiv μ), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hmask_indep]
  cases hξ : ξ μ
  · rw [shiftSite4D_blockSite4D_false_gfsc z hξ, hsymm_any z (Function.update ξ μ true)]
    dsimp only
    rw [← smul_sub, ← Equiv.sum_comp (splitOneAxisEquiv μ)
      (fun ζ ↦ g (shiftSiteByMask z (maskAnd4D (Function.update ξ μ true) ζ))),
      ← Equiv.sum_comp (splitOneAxisEquiv μ)
      (fun ζ ↦ g (shiftSiteByMask z (maskAnd4D ξ ζ))),
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hmf : ∀ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false },
        maskAnd4D (Function.update ξ μ true) (splitOneAxisEquiv μ (false, ζ₀)) =
          maskAnd4D ξ_p ζ₀.1 ∧
        maskAnd4D ξ (splitOneAxisEquiv μ (false, ζ₀)) = maskAnd4D ξ_p ζ₀.1 ∧
        maskAnd4D ξ (splitOneAxisEquiv μ (true, ζ₀)) = maskAnd4D ξ_p ζ₀.1 ∧
        maskAnd4D (Function.update ξ μ true) (splitOneAxisEquiv μ (true, ζ₀)) =
          Function.update (maskAnd4D ξ_p ζ₀.1) μ true := fun ζ₀ ↦ by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (
        funext ρ; dsimp [maskAnd4D, splitOneAxisEquiv, ξ_p]
        by_cases h : ρ = μ
        · subst h; simp [hξ]
        · simp [maskAnd4D, h])
    have hsum_eq :
        ((∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSiteByMask z (maskAnd4D (Function.update ξ μ true)
              (splitOneAxisEquiv μ (true, x))))) +
          ∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSiteByMask z (maskAnd4D (Function.update ξ μ true)
              (splitOneAxisEquiv μ (false, x))))) -
        ((∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSiteByMask z (maskAnd4D ξ (splitOneAxisEquiv μ (true, x))))) +
          ∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSiteByMask z (maskAnd4D ξ (splitOneAxisEquiv μ (false, x))))) =
        ∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
          (g (shiftSite4D (shiftSiteByMask z (maskAnd4D ξ_p x.1)) μ) -
            g (shiftSiteByMask z (maskAnd4D ξ_p x.1))) := by
      simp_rw [(hmf _).1, (hmf _).2.1, (hmf _).2.2.1, (hmf _).2.2.2,
        shiftSiteByMask_update_true z (hm0 _), Finset.sum_sub_distrib]
      abel
    rw [hsum_eq, ← two_smul ℝ (∑ x : { ζ : Fin 4 → Bool // ζ μ = false }, _), smul_smul]
    norm_num
  · rw [shiftSite4D_blockSite4D_true_gfsc hNf z hξ,
      hsymm_any (shiftSite4D z μ) (Function.update ξ μ false)]
    dsimp only
    rw [← smul_sub, ← Equiv.sum_comp (splitOneAxisEquiv μ)
      (fun ζ ↦ g (shiftSiteByMask (shiftSite4D z μ)
        (maskAnd4D (Function.update ξ μ false) ζ))),
      ← Equiv.sum_comp (splitOneAxisEquiv μ)
      (fun ζ ↦ g (shiftSiteByMask z (maskAnd4D ξ ζ))),
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hmt : ∀ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false },
        maskAnd4D ξ (splitOneAxisEquiv μ (false, ζ₀)) = maskAnd4D ξ_p ζ₀.1 ∧
        maskAnd4D ξ (splitOneAxisEquiv μ (true, ζ₀)) =
          Function.update (maskAnd4D ξ_p ζ₀.1) μ true := fun ζ₀ ↦ by
      refine ⟨?_, ?_⟩ <;> (
        funext ρ; dsimp [maskAnd4D, splitOneAxisEquiv, ξ_p]
        by_cases h : ρ = μ
        · subst h; simp [hξ]
        · simp [maskAnd4D, h])
    simp only [hmask_indep, (hmt _).1, (hmt _).2,
      shiftSiteByMask_update_true z (hm0 _), shiftSiteByMask_comm_shiftSite4D z _ μ]
    have hsum_eq :
        ((∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSite4D (shiftSiteByMask z (maskAnd4D ξ_p x.1)) μ)) +
          ∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSite4D (shiftSiteByMask z (maskAnd4D ξ_p x.1)) μ)) -
        ((∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSite4D (shiftSiteByMask z (maskAnd4D ξ_p x.1)) μ)) +
          ∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
            g (shiftSiteByMask z (maskAnd4D ξ_p x.1))) =
        ∑ x : { ζ : Fin 4 → Bool // ζ μ = false },
          (g (shiftSite4D (shiftSiteByMask z (maskAnd4D ξ_p x.1)) μ) -
            g (shiftSiteByMask z (maskAnd4D ξ_p x.1))) := by
      rw [Finset.sum_sub_distrib]; abel
    rw [hsum_eq, ← two_smul ℝ (∑ x : { ζ : Fin 4 → Bool // ζ μ = false }, _), smul_smul]
    norm_num

/-- **`GFSC3b` (`trilinearHalfLinkLift4D_cochain_plaqCurl_eq` — `PoC-23` `K2a`).**
    Exact pointwise 1-to-2 plaquette cochain identity: on **every** fine plaquette
    `(blockSite4D z ξ, pq)`,
    `linPlaqCurl (S_trilin Y) (blockSite4D z ξ, pq) =
      (1 / 4) • transversePlaqAvg4D (linPlaqCurl Y) z ξ pq`. -/
theorem trilinearHalfLinkLift4D_cochain_plaqCurl_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) (z : Site4D Nc) (ξ : Fin 4 → Bool) (pq : PlaqPlane4D) :
    linPlaqCurl (trilinearHalfLinkLift4D hNf Y) (blockSite4D (Nf := Nf) z ξ, pq) =
      (1 / 4 : ℝ) • transversePlaqAvg4D (linPlaqCurl Y) z ξ pq := by
  rcases pq with ⟨⟨μ, ν⟩, hlt⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  set ξ_pp := Function.update (Function.update ξ μ false) ν false
  have hsymm_any : ∀ (w : Site4D Nc) (η : Fin 4 → Bool),
      (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) w η) = (w, η) :=
    fun w η ↦ (blockSiteEquiv hNf).symm_apply_apply (w, η)
  have hm_μ0 : ∀ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false ∧ ζ ν = false },
      (maskAnd4D ξ_pp ζ₀.1) μ = false := fun _ ↦ by
    dsimp [maskAnd4D, ξ_pp]; rw [Function.update_of_ne hne, Function.update_self]; rfl
  have hm_ν0 : ∀ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false ∧ ζ ν = false },
      (maskAnd4D ξ_pp ζ₀.1) ν = false := fun _ ↦ by
    dsimp [maskAnd4D, ξ_pp]; simp
  -- Evaluate `(S_trilin Y) (blockSite4D w η, α)` split over `(b_μ, b_ν)` for `α ∈ {μ, ν}`:
  have hval_μ : ∀ (w : Site4D Nc) (η : Fin 4 → Bool),
      (∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → η ρ = ξ ρ) →
      trilinearHalfLinkLift4D hNf Y (blockSite4D (Nf := Nf) w η, μ) =
        (1 / 32 : ℝ) • ∑ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false ∧ ζ ν = false },
          (2 : ℝ) • (Y (shiftSiteByMask w (maskAnd4D ξ_pp ζ₀.1), μ) +
            bif η ν then
              Y (shiftSite4D (shiftSiteByMask w (maskAnd4D ξ_pp ζ₀.1)) ν, μ)
            else
              Y (shiftSiteByMask w (maskAnd4D ξ_pp ζ₀.1), μ)) := fun w η hη_eq ↦ by
    unfold trilinearHalfLinkLift4D; dsimp only
    rw [hsymm_any w η]; dsimp only
    rw [← Equiv.sum_comp (splitTwoAxesEquiv hne), Fintype.sum_prod_type,
      Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hm_b : ∀ (b₁ b₂ : Bool),
        maskAnd4D (Function.update η μ false)
          (splitTwoAxesEquiv hne ((b₁, b₂), ζ₀)) =
        bif (η ν && b₂) then Function.update (maskAnd4D ξ_pp ζ₀.1) ν true
        else maskAnd4D ξ_pp ζ₀.1 := fun b₁ b₂ ↦ by
      funext ρ
      by_cases h1 : ρ = ν
      · subst h1
        cases hην : η ρ <;> cases b₂ <;>
          simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, hne.symm, hην, ζ₀.2.2]
      · by_cases h2 : ρ = μ
        · subst h2
          cases hην : η ν <;> cases b₂ <;>
            simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, hne, ζ₀.2.1]
        · have heq := hη_eq ρ h2 h1
          cases hην : η ν <;> cases b₂ <;>
            simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, h1, h2, heq]
    simp only [hm_b]
    cases η ν
    · simp only [Bool.false_and, Bool.cond_false, two_smul]
    · simp only [Bool.true_and, Bool.cond_true, Bool.cond_false,
        shiftSiteByMask_update_true w (hm_ν0 ζ₀), two_smul]
      abel
  have hval_ν : ∀ (w : Site4D Nc) (η : Fin 4 → Bool),
      (∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → η ρ = ξ ρ) →
      trilinearHalfLinkLift4D hNf Y (blockSite4D (Nf := Nf) w η, ν) =
        (1 / 32 : ℝ) • ∑ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false ∧ ζ ν = false },
          (2 : ℝ) • (Y (shiftSiteByMask w (maskAnd4D ξ_pp ζ₀.1), ν) +
            bif η μ then
              Y (shiftSite4D (shiftSiteByMask w (maskAnd4D ξ_pp ζ₀.1)) μ, ν)
            else
              Y (shiftSiteByMask w (maskAnd4D ξ_pp ζ₀.1), ν)) := fun w η hη_eq ↦ by
    unfold trilinearHalfLinkLift4D; dsimp only
    rw [hsymm_any w η]; dsimp only
    rw [← Equiv.sum_comp (splitTwoAxesEquiv hne), Fintype.sum_prod_type,
      Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hm_b : ∀ (b₁ b₂ : Bool),
        maskAnd4D (Function.update η ν false)
          (splitTwoAxesEquiv hne ((b₁, b₂), ζ₀)) =
        bif (η μ && b₁) then Function.update (maskAnd4D ξ_pp ζ₀.1) μ true
        else maskAnd4D ξ_pp ζ₀.1 := fun b₁ b₂ ↦ by
      funext ρ
      by_cases h2 : ρ = μ
      · subst h2
        cases hημ : η ρ <;> cases b₁ <;>
          simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, hne, hημ, ζ₀.2.1]
      · by_cases h1 : ρ = ν
        · subst h1
          cases hημ : η μ <;> cases b₁ <;>
            simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, hne.symm, ζ₀.2.2]
        · have heq := hη_eq ρ h2 h1
          cases hημ : η μ <;> cases b₁ <;>
            simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, h1, h2, heq]
    simp only [hm_b]
    cases η μ
    · simp only [Bool.false_and, Bool.cond_false, two_smul]
    · simp only [Bool.true_and, Bool.cond_true, Bool.cond_false,
        shiftSiteByMask_update_true w (hm_μ0 ζ₀), two_smul]
      abel
  -- Evaluate the RHS `(1 / 4) • transversePlaqAvg4D (linPlaqCurl Y) z ξ ⟨(μ, ν), hlt⟩`:
  have hrhs_eq : (1 / 4 : ℝ) • transversePlaqAvg4D (linPlaqCurl Y) z ξ ⟨(μ, ν), hlt⟩ =
      (1 / 32 : ℝ) • ∑ ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false ∧ ζ ν = false },
        (2 : ℝ) • linPlaqCurl Y
          (shiftSiteByMask z (maskAnd4D ξ_pp ζ₀.1), ⟨(μ, ν), hlt⟩) := by
    unfold transversePlaqAvg4D; dsimp only
    rw [← Equiv.sum_comp (splitTwoAxesEquiv hne), Fintype.sum_prod_type,
      Finset.sum_comm]
    have hquad_indep : ∀ (p : Bool × Bool)
        (ζ₀ : { ζ : Fin 4 → Bool // ζ μ = false ∧ ζ ν = false }),
        maskAnd4D (Function.update (Function.update ξ μ false) ν false)
          (splitTwoAxesEquiv hne (p, ζ₀)) = maskAnd4D ξ_pp ζ₀.1 :=
      fun ⟨b₁, b₂⟩ ζ₀ ↦ by
        funext ρ
        by_cases h1 : ρ = ν
        · subst h1; simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp]
        · by_cases h2 : ρ = μ
          · subst h2; simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, h1]
          · simp [maskAnd4D, splitTwoAxesEquiv, ξ_pp, h1, h2]
    simp_rw [hquad_indep]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_smul]
    norm_num
  rw [hrhs_eq]
  unfold linPlaqCurl; dsimp only
  have hid_eq : ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → ξ ρ = ξ ρ := fun _ _ _ ↦ rfl
  have hup_μ_eq : ∀ (b : Bool) (ρ : Fin 4), ρ ≠ μ → ρ ≠ ν →
      Function.update ξ μ b ρ = ξ ρ := fun b ρ h1 _ ↦ Function.update_of_ne h1 b ξ
  have hup_ν_eq : ∀ (b : Bool) (ρ : Fin 4), ρ ≠ μ → ρ ≠ ν →
      Function.update ξ ν b ρ = ξ ρ := fun b ρ _ h2 ↦ Function.update_of_ne h2 b ξ
  rw [hval_μ z ξ hid_eq, hval_ν z ξ hid_eq]
  cases hξμ : ξ μ <;> cases hξν : ξ ν
  · rw [shiftSite4D_blockSite4D_false_gfsc z hξμ,
      shiftSite4D_blockSite4D_false_gfsc z hξν,
      hval_ν z (Function.update ξ μ true) (hup_μ_eq true),
      hval_μ z (Function.update ξ ν true) (hup_ν_eq true)]
    simp only [Function.update_self, Bool.cond_true, Bool.cond_false,
      ← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
    simp only [two_smul]; abel
  · rw [shiftSite4D_blockSite4D_false_gfsc z hξμ,
      shiftSite4D_blockSite4D_true_gfsc hNf z hξν,
      hval_ν z (Function.update ξ μ true) (hup_μ_eq true),
      hval_μ (shiftSite4D z ν) (Function.update ξ ν false) (hup_ν_eq false)]
    simp only [Function.update_self, Bool.cond_true, Bool.cond_false,
      shiftSiteByMask_comm_shiftSite4D z _ ν,
      ← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
    simp only [two_smul]; abel
  · rw [shiftSite4D_blockSite4D_true_gfsc hNf z hξμ,
      shiftSite4D_blockSite4D_false_gfsc z hξν,
      hval_ν (shiftSite4D z μ) (Function.update ξ μ false) (hup_μ_eq false),
      hval_μ z (Function.update ξ ν true) (hup_ν_eq true)]
    simp only [Function.update_self, Bool.cond_true, Bool.cond_false,
      shiftSiteByMask_comm_shiftSite4D z _ μ,
      ← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
    simp only [two_smul]; abel
  · rw [shiftSite4D_blockSite4D_true_gfsc hNf z hξμ,
      shiftSite4D_blockSite4D_true_gfsc hNf z hξν,
      hval_ν (shiftSite4D z μ) (Function.update ξ μ false) (hup_μ_eq false),
      hval_μ (shiftSite4D z ν) (Function.update ξ ν false) (hup_ν_eq false)]
    simp only [Function.update_self, Bool.cond_true, Bool.cond_false,
      shiftSiteByMask_comm_shiftSite4D z _ μ,
      shiftSiteByMask_comm_shiftSite4D z _ ν,
      ← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
    simp only [two_smul]; abel

/-- **`GFSC3c` (`trilinearHalfLinkLift4D_plaqCurl_sum_sq_le_one` &
    `trilinearHalfLinkLift4D_link_sum_sq_le_four` — `PoC-23` `K2b`, §10(b)).**
    For **every** normed space `E` and every coarse field `Y : Link4D Nc → E`:
    1. **Factor-`1` curl bound**:
       `∑_{p : Plaquette4D Nf} ‖linPlaqCurl (S_trilin Y) p‖ ^ 2 ≤
         ∑_{P : Plaquette4D Nc} ‖linPlaqCurl Y P‖ ^ 2`;
    2. **Factor-`4` link bound** (with equality on spatially constant link fields!):
       `∑_{e : Link4D Nf} ‖S_trilin Y e‖ ^ 2 ≤ 4 * ∑_{ℓ : Link4D Nc} ‖Y ℓ‖ ^ 2`
       and `∑_{e : Link4D Nf} ‖S_trilin (fun e_c ↦ v e_c.2) e‖ ^ 2 =
         4 * ∑_{ℓ : Link4D Nc} ‖v ℓ.2‖ ^ 2`. -/
theorem trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Y : Link4D Nc → E) :
    (∑ p : Plaquette4D Nf, ‖linPlaqCurl (trilinearHalfLinkLift4D hNf Y) p‖ ^ 2) ≤
      ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 ∧
    (∑ e : Link4D Nf, ‖trilinearHalfLinkLift4D hNf Y e‖ ^ 2) ≤
      4 * ∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  refine ⟨?_, ?_⟩
  · let eqvP : (Site4D Nc × (Fin 4 → Bool)) × PlaqPlane4D ≃ Plaquette4D Nf :=
      (blockSiteEquiv hNf).prodCongr (Equiv.refl PlaqPlane4D)
    rw [← Equiv.sum_comp eqvP, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hpt : ∀ (z : Site4D Nc) (ξ : Fin 4 → Bool) (pq : PlaqPlane4D),
        ‖linPlaqCurl (trilinearHalfLinkLift4D hNf Y) (eqvP ((z, ξ), pq))‖ ^ 2 ≤
          (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
            ‖linPlaqCurl Y
              (shiftSiteByMask z
                (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ),
                pq)‖ ^ 2 := fun z ξ pq ↦ by
      change ‖linPlaqCurl (trilinearHalfLinkLift4D hNf Y)
        (blockSite4D (Nf := Nf) z ξ, pq)‖ ^ 2 ≤ _
      rw [trilinearHalfLinkLift4D_cochain_plaqCurl_eq hNf Y z ξ pq,
        norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      unfold transversePlaqAvg4D; dsimp only
      have hj := norm_avg16_sq_le fun ζ ↦
        linPlaqCurl Y
          (shiftSiteByMask z
            (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false) ζ), pq)
      linarith
    calc ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : PlaqPlane4D,
          ‖linPlaqCurl (trilinearHalfLinkLift4D hNf Y) (eqvP ((z, ξ), pq))‖ ^ 2
        ≤ ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : PlaqPlane4D,
            (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool,
              ‖linPlaqCurl Y
                (shiftSiteByMask z
                  (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false)
                    ζ), pq)‖ ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun ξ _ ↦
            Finset.sum_le_sum fun pq _ ↦ hpt z ξ pq
      _ = ∑ ξ : Fin 4 → Bool, ∑ pq : PlaqPlane4D,
            (1 / 256 : ℝ) * ∑ ζ : Fin 4 → Bool, ∑ z : Site4D Nc,
              ‖linPlaqCurl Y
                (shiftSiteByMask z
                  (maskAnd4D (Function.update (Function.update ξ pq.1.1 false) pq.1.2 false)
                    ζ), pq)‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pq _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = ∑ _ξ : Fin 4 → Bool, ∑ pq : PlaqPlane4D,
            (1 / 256 : ℝ) * ∑ _ζ : Fin 4 → Bool, ∑ z : Site4D Nc,
              ‖linPlaqCurl Y (z, pq)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
          exact shiftSiteByMask_sum_eq _ (fun z ↦ ‖linPlaqCurl Y (z, pq)‖ ^ 2)
      _ = ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          ring
  · let eqvL : (Site4D Nc × (Fin 4 → Bool)) × Fin 4 ≃ Link4D Nf :=
      (blockSiteEquiv hNf).prodCongr (Equiv.refl (Fin 4))
    have hsymm_any : ∀ (w : Site4D Nc) (η : Fin 4 → Bool),
        (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) w η) = (w, η) :=
      fun w η ↦ (blockSiteEquiv hNf).symm_apply_apply (w, η)
    rw [← Equiv.sum_comp eqvL, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hpt : ∀ (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4),
        ‖trilinearHalfLinkLift4D hNf Y (eqvL ((z, ξ), μ))‖ ^ 2 ≤
          (1 / 64 : ℝ) * ∑ ζ : Fin 4 → Bool,
            ‖Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ)‖ ^ 2 :=
      fun z ξ μ ↦ by
        change ‖trilinearHalfLinkLift4D hNf Y (blockSite4D (Nf := Nf) z ξ, μ)‖ ^ 2 ≤ _
        unfold trilinearHalfLinkLift4D; dsimp only
        rw [hsymm_any z ξ]; dsimp only
        have h32 : (1 / 32 : ℝ) • (∑ ζ : Fin 4 → Bool,
              Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ)) =
            (1 / 2 : ℝ) • ((1 / 16 : ℝ) • ∑ ζ : Fin 4 → Bool,
              Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ)) := by
          rw [smul_smul]; norm_num
        rw [h32, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
        have hj := norm_avg16_sq_le fun ζ ↦
          Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ)
        linarith
    calc ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          ‖trilinearHalfLinkLift4D hNf Y (eqvL ((z, ξ), μ))‖ ^ 2
        ≤ ∑ z : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
            (1 / 64 : ℝ) * ∑ ζ : Fin 4 → Bool,
              ‖Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ)‖ ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun ξ _ ↦
            Finset.sum_le_sum fun μ _ ↦ hpt z ξ μ
      _ = ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
            (1 / 64 : ℝ) * ∑ ζ : Fin 4 → Bool, ∑ z : Site4D Nc,
              ‖Y (shiftSiteByMask z (maskAnd4D (Function.update ξ μ false) ζ), μ)‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = ∑ _ξ : Fin 4 → Bool, ∑ μ : Fin 4,
            (1 / 64 : ℝ) * ∑ _ζ : Fin 4 → Bool, ∑ z : Site4D Nc,
              ‖Y (z, μ)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
          exact shiftSiteByMask_sum_eq _ (fun z ↦ ‖Y (z, μ)‖ ^ 2)
      _ = 4 * ∑ ℓ : Link4D Nc, ‖Y ℓ‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          ring

/-- Constant-field attainment check (`2026-11-28` rule & Forged1 anchor):
    on any spatially constant coarse link field `Y(z, μ) = v μ`, `S_trilin Y` equals
    `(1 / 2) • v e.2` at every fine link and attains `∑_e ‖S_trilin Y e‖^2 = 4 * ∑_ℓ
    ‖Y ℓ‖^2`! -/
theorem trilinearHalfLinkLift4D_const_link_sum_sq_eq_four
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Fin 4 → E) :
    (∀ e : Link4D Nf,
      trilinearHalfLinkLift4D hNf (fun ℓ : Link4D Nc ↦ v ℓ.2) e = (1 / 2 : ℝ) • v e.2) ∧
    (∑ e : Link4D Nf,
      ‖trilinearHalfLinkLift4D hNf (fun ℓ : Link4D Nc ↦ v ℓ.2) e‖ ^ 2) =
      4 * ∑ ℓ : Link4D Nc, ‖v ℓ.2‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hpt : ∀ e : Link4D Nf,
      trilinearHalfLinkLift4D hNf (fun ℓ : Link4D Nc ↦ v ℓ.2) e = (1 / 2 : ℝ) • v e.2 :=
    fun e ↦ by
      unfold trilinearHalfLinkLift4D; dsimp only
      rw [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
  refine ⟨hpt, ?_⟩
  simp_rw [hpt, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
  let eqvL : (Site4D Nc × (Fin 4 → Bool)) × Fin 4 ≃ Link4D Nf :=
    (blockSiteEquiv hNf).prodCongr (Equiv.refl (Fin 4))
  rw [← Equiv.sum_comp eqvL (fun e : Link4D Nf ↦ (1 / 2 : ℝ) ^ 2 * ‖v e.2‖ ^ 2),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsimpl : ∀ (z : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4),
      (eqvL ((z, ξ), μ)).2 = μ := fun _ _ _ ↦ rfl
  simp_rw [hsimpl]
  simp only [Finset.sum_const, Finset.card_univ, hc16, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- General opaque-`A` ribbon telescoping bound (`‖linStapledAvg A - linLongTwoStep A‖^2`
    controlled purely by `256 * ∑_p ‖linPlaqCurl A p‖^2`). -/
private lemma linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (A : Link4D Nf → E) :
    (∑ ℓ : Link4D Nc,
      ‖linStapledAvg (Nc := Nc) A ℓ -
        linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) ≤
      256 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
  have hnorm_pt : ∀ (x : Site4D Nc) {p : Plaquette4D Nf},
      p ∈ blockPlaqFinset hNf x →
      ‖linPlaqCurl A p‖ ≤
        Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) :=
    fun x {p} hp ↦ Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖linPlaqCurl A q‖) hp)
  have hcs_false : ∀ (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool),
      (b = true → ξ ν = false) →
      condStepSite (blockSite4D (Nf := Nf) x ξ) ν b =
        blockSite4D (Nf := Nf) x (Function.update ξ ν (b || ξ ν)) :=
    fun x {ξ ν} b hξ ↦ by
      cases b
      · simp [condStepSite]
      · simp only [condStepSite, Bool.cond_true, Bool.true_or]
        exact shiftSite4D_blockSite4D_false_gfsc x (hξ rfl)
  have hshift2 : ∀ (x : Site4D Nc) (μ : Fin 4),
      shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
        dblSite4D (Nf := Nf) (shiftSite4D x μ) := fun x μ ↦ by
    have h0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x (fun _ ↦ false) :=
      (blockSite4D_zeroParity x).symm
    rw [h0, shiftSite4D_blockSite4D_false_gfsc x rfl,
      shiftSite4D_blockSite4D_true_gfsc hNf x (by simp)]
    have hclr : Function.update (Function.update (fun _ : Fin 4 ↦ false) μ true) μ false =
        fun _ ↦ false := by funext ρ; by_cases h : ρ = μ <;> simp [h]
    rw [hclr, blockSite4D_zeroParity]
  have hfour_step : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      condStepSite (condStepSite (condStepSite
        (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
        (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) =
      blockSite4D (Nf := Nf) x η := fun x η σ ↦ by
    have hcs : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
      cases b <;> simp [condStepSite, boolStep, shiftSite4D_eq_add_single_gfsc]
    simp only [hcs]
    have hsum : (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
        fineOffset (Nf := Nf) η := by
      rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
      funext ρ; simp only [Finset.sum_apply, fineOffset]
      rw [Finset.sum_eq_single ρ]
      · simp
      · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
      · intro h; exact absurd (Finset.mem_univ ρ) h
    unfold blockSite4D; rw [← hsum, Fin.sum_univ_four]; abel
  have hrib : ∀ (x : Site4D Nc) {ζ : Fin 4 → Bool} {μ ν : Fin 4} (b : Bool),
      ζ μ = false → (b = true → ν ≠ μ) → (b = true → ζ ν = false) →
      let y := blockSite4D (Nf := Nf) x ζ
      let y' := condStepSite y ν b
      let z := shiftSite4D (shiftSite4D y μ) μ
      (Function.update ζ ν (b || ζ ν)) μ = false ∧
      y' = blockSite4D (Nf := Nf) x (Function.update ζ ν (b || ζ ν)) ∧
      condStepSite z ν b = shiftSite4D (shiftSite4D y' μ) μ ∧
      ‖(linCondStep A y ν b + linLongTwoStep A y' μ - linCondStep A z ν b) -
          linLongTwoStep A y μ‖ ≤
        2 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) := by
    intro x ζ μ ν b hζμ hb_ne hb_ζ y y' z
    refine ⟨by
      cases b
      · simp [hζμ]
      · have hne : ν ≠ μ := hb_ne rfl
        simp [hne.symm, hζμ],
      hcs_false x b hb_ζ, ?_, ?_⟩
    · cases b
      · rfl
      · have hne : μ ≠ ν := (hb_ne rfl).symm
        dsimp only [y', z, condStepSite, Bool.cond_true]
        rw [shiftSite4D_comm (shiftSite4D y μ) hne, shiftSite4D_comm y hne]
    · cases b
      · dsimp only [y', z, condStepSite, linCondStep, Bool.cond_false]
        have hz0 : (0 : E) + linLongTwoStep A y μ - 0 - linLongTwoStep A y μ = 0 := by abel
        rw [hz0, norm_zero]; positivity
      · have hne : μ ≠ ν := (hb_ne rfl).symm
        dsimp only [y', z, condStepSite, linCondStep, Bool.cond_true, linLongTwoStep]
        have hc1 : shiftSite4D (shiftSite4D y ν) μ = shiftSite4D (shiftSite4D y μ) ν :=
          shiftSite4D_comm y hne.symm
        let o1 := A (y, μ) + A (shiftSite4D y μ, ν) - A (shiftSite4D y ν, μ) - A (y, ν)
        let o2 := A (shiftSite4D y μ, μ) + A (shiftSite4D (shiftSite4D y μ) μ, ν) -
          A (shiftSite4D (shiftSite4D y μ) ν, μ) - A (shiftSite4D y μ, ν)
        have hid : (A (y, ν) +
              (A (shiftSite4D y ν, μ) + A (shiftSite4D (shiftSite4D y ν) μ, μ)) -
              A (shiftSite4D (shiftSite4D y μ) μ, ν)) -
            (A (y, μ) + A (shiftSite4D y μ, μ)) = -(o1 + o2) := by
          dsimp only [o1, o2]; rw [hc1]; abel
        rw [hid, norm_neg]
        have ho_bd : ∀ (ξ_s : Fin 4 → Bool),
            ‖A (blockSite4D (Nf := Nf) x ξ_s, μ) +
                A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) μ, ν) -
                A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) ν, μ) -
                A (blockSite4D (Nf := Nf) x ξ_s, ν)‖ ≤
              Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) :=
          fun ξ_s ↦ by
            by_cases hlt : μ < ν
            · let p : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ_s, ⟨(μ, ν), hlt⟩)
              have hp : p ∈ blockPlaqFinset hNf x := by
                unfold blockPlaqFinset; rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _,
                  congrArg Prod.fst ((blockSiteEquiv hNf).symm_apply_apply (x, ξ_s))⟩
              exact hnorm_pt x hp
            · have hgt : ν < μ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
              let p : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ_s, ⟨(ν, μ), hgt⟩)
              have hp : p ∈ blockPlaqFinset hNf x := by
                unfold blockPlaqFinset; rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _,
                  congrArg Prod.fst ((blockSiteEquiv hNf).symm_apply_apply (x, ξ_s))⟩
              have hneg : A (blockSite4D (Nf := Nf) x ξ_s, μ) +
                  A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) μ, ν) -
                  A (shiftSite4D (blockSite4D (Nf := Nf) x ξ_s) ν, μ) -
                  A (blockSite4D (Nf := Nf) x ξ_s, ν) = -linPlaqCurl A p := by
                unfold linPlaqCurl; dsimp only [p]; abel
              rw [hneg, norm_neg]; exact hnorm_pt x hp
        have hy_s : shiftSite4D y μ = blockSite4D (Nf := Nf) x (Function.update ζ μ true) :=
          shiftSite4D_blockSite4D_false_gfsc x hζμ
        have ho1 := ho_bd ζ
        have ho2 := ho_bd (Function.update ζ μ true)
        rw [← hy_s] at ho2
        linarith [norm_add_le o1 o2]
  have hpath_le : ∀ (x : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool},
      η ∈ faceOffsets4D μ → ∀ σ : Equiv.Perm (Fin 4),
      ‖linStapledPath A (x, μ) η σ - linLongTwoStep A (dblSite4D (Nf := Nf) x) μ‖ ≤
        8 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) := by
    intro x μ η hη σ
    have hημ : η μ = false := (Finset.mem_filter.mp hη).2
    have hb_ne : ∀ i : Fin 4, η (σ i) = true → σ i ≠ μ := fun i hi heq ↦ by
      rw [heq, hημ] at hi; exact Bool.false_ne_true hi
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have h1_ζ : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
      have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ1, ζ0, hne]
    have h2_ζ : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
      have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ2, ζ1, ζ0, hne21, hne20]
    have h3_ζ : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
      have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
      simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
    obtain ⟨hζ1μ, hy1, hz1, hd0⟩ := hrib x (ζ := ζ0) (μ := μ) (ν := σ 0) (η (σ 0))
      rfl (hb_ne 0) (fun _ ↦ rfl)
    obtain ⟨hζ2μ, hy2, hz2, hd1⟩ := hrib x (ζ := ζ1) (μ := μ) (ν := σ 1) (η (σ 1))
      hζ1μ (hb_ne 1) h1_ζ
    obtain ⟨hζ3μ, hy3, hz3, hd2⟩ := hrib x (ζ := ζ2) (μ := μ) (ν := σ 2) (η (σ 2))
      hζ2μ (hb_ne 2) h2_ζ
    obtain ⟨_, _, _, hd3⟩ := hrib x (ζ := ζ3) (μ := μ) (ν := σ 3) (η (σ 3))
      hζ3μ (hb_ne 3) h3_ζ
    let y0 := dblSite4D (Nf := Nf) x
    let y1 := condStepSite y0 (σ 0) (η (σ 0))
    let y2 := condStepSite y1 (σ 1) (η (σ 1))
    let y3 := condStepSite y2 (σ 2) (η (σ 2))
    let y4 := condStepSite y3 (σ 3) (η (σ 3))
    let z0 := dblSite4D (Nf := Nf) (shiftSite4D x μ)
    let z1 := condStepSite z0 (σ 0) (η (σ 0))
    let z2 := condStepSite z1 (σ 1) (η (σ 1))
    let z3 := condStepSite z2 (σ 2) (η (σ 2))
    have hy0_eq : blockSite4D (Nf := Nf) x ζ0 = y0 := blockSite4D_zeroParity x
    have hy1_eq : blockSite4D (Nf := Nf) x ζ1 = y1 := by
      dsimp [y1]; rw [← hy0_eq]; exact hy1.symm
    have hy2_eq : blockSite4D (Nf := Nf) x ζ2 = y2 := by
      dsimp [y2]; rw [← hy1_eq]; exact hy2.symm
    have hy3_eq : blockSite4D (Nf := Nf) x ζ3 = y3 := by
      dsimp [y3]; rw [← hy2_eq]; exact hy3.symm
    have hy4_end : y4 = blockSite4D (Nf := Nf) x η := hfour_step x η σ
    have hz0_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ0) μ) μ = z0 := by
      rw [hy0_eq]; exact hshift2 x μ
    have hz1_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ1) μ) μ = z1 := by
      dsimp [z1]; rw [← hz0_eq, hz1, hy1]
    have hz2_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ2) μ) μ = z2 := by
      dsimp [z2]; rw [← hz1_eq, hz2, hy2]
    have hz3_eq : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x ζ3) μ) μ = z3 := by
      dsimp [z3]; rw [← hz2_eq, hz3, hy3]
    have hy4_step : condStepSite (blockSite4D (Nf := Nf) x ζ3) (σ 3) (η (σ 3)) = y4 := by
      dsimp [y4]; rw [hy3_eq]
    rw [hz0_eq, hy1, hy0_eq, hy1_eq] at hd0
    rw [hz1_eq, hy2, hy1_eq, hy2_eq] at hd1
    rw [hz2_eq, hy3, hy2_eq, hy3_eq] at hd2
    rw [hz3_eq, hy4_step, hy3_eq, hy4_end] at hd3
    have htel : linStapledPath A (x, μ) η σ - linLongTwoStep A y0 μ =
        ((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
            linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ) +
        ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
            linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ) +
        ((linCondStep A y2 (σ 2) (η (σ 2)) + linLongTwoStep A y3 μ -
            linCondStep A z2 (σ 2) (η (σ 2))) - linLongTwoStep A y2 μ) +
        ((linCondStep A y3 (σ 3) (η (σ 3)) +
            linLongTwoStep A (blockSite4D (Nf := Nf) x η) μ -
            linCondStep A z3 (σ 3) (η (σ 3))) - linLongTwoStep A y3 μ) := by
      unfold linStapledPath linFwdTrans; dsimp only [y0, y1, y2, y3, z0, z1, z2, z3]; abel
    rw [htel]
    have t1 := norm_add_le
      (((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
          linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ) +
        ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
          linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ) +
        ((linCondStep A y2 (σ 2) (η (σ 2)) + linLongTwoStep A y3 μ -
          linCondStep A z2 (σ 2) (η (σ 2))) - linLongTwoStep A y2 μ))
      ((linCondStep A y3 (σ 3) (η (σ 3)) +
          linLongTwoStep A (blockSite4D (Nf := Nf) x η) μ -
          linCondStep A z3 (σ 3) (η (σ 3))) - linLongTwoStep A y3 μ)
    have t2 := norm_add_le
      (((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
          linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ) +
        ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
          linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ))
      ((linCondStep A y2 (σ 2) (η (σ 2)) + linLongTwoStep A y3 μ -
          linCondStep A z2 (σ 2) (η (σ 2))) - linLongTwoStep A y2 μ)
    have t3 := norm_add_le
      ((linCondStep A y0 (σ 0) (η (σ 0)) + linLongTwoStep A y1 μ -
          linCondStep A z0 (σ 0) (η (σ 0))) - linLongTwoStep A y0 μ)
      ((linCondStep A y1 (σ 1) (η (σ 1)) + linLongTwoStep A y2 μ -
          linCondStep A z1 (σ 1) (η (σ 1))) - linLongTwoStep A y1 μ)
    linarith only [t1, t2, t3, hd0, hd1, hd2, hd3]
  have havg_le : ∀ ℓ : Link4D Nc,
      ‖linStapledAvg (Nc := Nc) A ℓ -
          linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 ≤
        64 * ∑ q ∈ blockPlaqFinset hNf ℓ.1, ‖linPlaqCurl A q‖ ^ 2 :=
    fun ⟨x, μ⟩ ↦ by
    have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hcard_face : (faceOffsets4D μ).card = 8 := card_faceOffsets4D μ
    set c := linLongTwoStep A (dblSite4D (Nf := Nf) x) μ
    set B := 8 * Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2)
    have hc192 : (1 / 192 : ℝ) •
        (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), c) = c := by
      simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face,
        ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_smul, smul_smul]; norm_num
    have hdiff : linStapledAvg (Nc := Nc) A (x, μ) - c =
        (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (linStapledPath A (x, μ) η σ - c) := by
      unfold linStapledAvg; simp only [Finset.sum_sub_distrib, smul_sub, hc192]
    have hnorm : ‖linStapledAvg (Nc := Nc) A (x, μ) - c‖ ≤ B := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
      have h1 : ‖∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            (linStapledPath A (x, μ) η σ - c)‖ ≤ 192 * B := by
        refine (norm_sum_le _ _).trans ?_
        refine ((Finset.sum_le_sum fun η hη ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ ↦ hpath_le x μ hη σ)).trans ?_)
        simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face, nsmul_eq_mul]
        push_cast; dsimp only [B]; linarith
      linarith only [h1]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hB_sq : B ^ 2 = 64 * ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2 := by
      dsimp only [B]
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)]
      norm_num
    rwa [hB_sq] at hsq
  have hpart : (∑ x : Site4D Nc, ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) =
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by
    let eqvP : (Site4D Nc × (Fin 4 → Bool)) × PlaqPlane4D ≃ Plaquette4D Nf :=
      (blockSiteEquiv hNf).prodCongr (Equiv.refl PlaqPlane4D)
    have hblock : ∀ x : Site4D Nc,
        (∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2) =
          ∑ ξ : Fin 4 → Bool, ∑ pq : PlaqPlane4D,
            ‖linPlaqCurl A (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2 := fun x ↦ by
      rw [← Fintype.sum_prod_type']
      symm
      refine Finset.sum_bij
        (fun (r : (Fin 4 → Bool) × PlaqPlane4D) _ ↦ (blockSite4D (Nf := Nf) x r.1, r.2))
        (fun r _ ↦ by
          unfold blockPlaqFinset; rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _,
            congrArg Prod.fst ((blockSiteEquiv hNf).symm_apply_apply (x, r.1))⟩)
        (fun r₁ _ r₂ _ h ↦ by
          have h1 : blockSiteEquiv hNf (x, r₁.1) = blockSiteEquiv hNf (x, r₂.1) :=
            (Prod.mk.inj h).1
          exact Prod.ext (Prod.mk.inj ((blockSiteEquiv hNf).injective h1)).2 (Prod.mk.inj h).2)
        (fun q hq ↦ by
          have hqx : ((blockSiteEquiv hNf).symm q.1).1 = x := (Finset.mem_filter.mp hq).2
          refine ⟨(((blockSiteEquiv hNf).symm q.1).2, q.2), Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · change blockSiteEquiv hNf (x, ((blockSiteEquiv hNf).symm q.1).2) = q.1
            have hp : (x, ((blockSiteEquiv hNf).symm q.1).2) =
                (blockSiteEquiv hNf).symm q.1 := Prod.ext hqx.symm rfl
            rw [hp, (blockSiteEquiv hNf).apply_symm_apply]
          · rfl)
        (fun _ _ ↦ rfl)
    simp_rw [hblock]
    rw [← Equiv.sum_comp eqvP (fun p ↦ ‖linPlaqCurl A p‖ ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    rfl
  calc (∑ ℓ : Link4D Nc,
        ‖linStapledAvg (Nc := Nc) A ℓ -
          linLongTwoStep A (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2)
      ≤ ∑ ℓ : Link4D Nc,
          64 * ∑ q ∈ blockPlaqFinset hNf ℓ.1, ‖linPlaqCurl A q‖ ^ 2 :=
        Finset.sum_le_sum fun ℓ _ ↦ havg_le ℓ
    _ = 256 * ∑ x : Site4D Nc, ∑ q ∈ blockPlaqFinset hNf x, ‖linPlaqCurl A q‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ = 256 * ∑ p : Plaquette4D Nf, ‖linPlaqCurl A p‖ ^ 2 := by rw [hpart]

/-- **`GFSC3d` (`linLongTwoStep_trilinearHalfLinkLift4D_dblSite4D` &
    `linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl` — `PoC-23` `K2c`).**
    1. Exact corner two-step identity:
       `linLongTwoStep (S_trilin Y) (dblSite4D ℓ.1) ℓ.2 = Y ℓ`;
    2. Pure-curl stapled defect bound (**zero `‖Y‖^2` mass term!**):
       `∑_{ℓ : Link4D Nc} ‖linStapledAvg (S_trilin Y) ℓ - Y ℓ‖ ^ 2 ≤
         256 * ∑_{P : Plaquette4D Nc} ‖linPlaqCurl Y P‖ ^ 2`. -/
theorem linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Y : Link4D Nc → E) :
    (∀ ℓ : Link4D Nc,
      linLongTwoStep (trilinearHalfLinkLift4D hNf Y) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 = Y ℓ) ∧
    (∑ ℓ : Link4D Nc, ‖linStapledAvg (trilinearHalfLinkLift4D hNf Y) ℓ - Y ℓ‖ ^ 2) ≤
      256 * ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2 := by
  have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hsymm_any : ∀ (w : Site4D Nc) (η : Fin 4 → Bool),
      (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) w η) = (w, η) :=
    fun w η ↦ (blockSiteEquiv hNf).symm_apply_apply (w, η)
  have hmask0 : ∀ ζ : Fin 4 → Bool,
      shiftSiteByMask (Nc := Nc) (m := maskAnd4D (fun _ ↦ false) ζ) = id := by
    intro ζ; funext z ρ
    simp [shiftSiteByMask, fineOffset, maskAnd4D, boolStep]
  have hcorner : ∀ ℓ : Link4D Nc,
      linLongTwoStep (trilinearHalfLinkLift4D hNf Y) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 = Y ℓ :=
    fun ⟨z, μ⟩ ↦ by
      unfold linLongTwoStep; dsimp only
      have h0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
        (blockSite4D_zeroParity z).symm
      have h1 : shiftSite4D (dblSite4D (Nf := Nf) z) μ =
          blockSite4D (Nf := Nf) z (Function.update (fun _ ↦ false) μ true) := by
        rw [h0, shiftSite4D_blockSite4D_false_gfsc z rfl]
      have hclr0 : Function.update (fun _ : Fin 4 ↦ false) μ false = fun _ ↦ false := by
        funext ρ; by_cases h : ρ = μ <;> simp [h]
      have hclr1 : Function.update (Function.update (fun _ : Fin 4 ↦ false) μ true) μ false =
          fun _ ↦ false := by
        funext ρ; by_cases h : ρ = μ <;> simp [h]
      have hv0 : trilinearHalfLinkLift4D hNf Y (dblSite4D (Nf := Nf) z, μ) =
          (1 / 2 : ℝ) • Y (z, μ) := by
        rw [h0]; unfold trilinearHalfLinkLift4D; dsimp only
        rw [hsymm_any z (fun _ ↦ false)]; dsimp only
        simp_rw [hclr0, congrFun (hmask0 _) z]
        rw [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        norm_num
      have hv1 : trilinearHalfLinkLift4D hNf Y (shiftSite4D (dblSite4D (Nf := Nf) z) μ, μ) =
          (1 / 2 : ℝ) • Y (z, μ) := by
        rw [h1]; unfold trilinearHalfLinkLift4D; dsimp only
        rw [hsymm_any z (Function.update (fun _ ↦ false) μ true)]; dsimp only
        simp_rw [hclr1, congrFun (hmask0 _) z]
        rw [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        norm_num
      rw [hv0, hv1, ← add_smul]; norm_num
  refine ⟨hcorner, ?_⟩
  have hrib := linStapledAvg_sub_linLongTwoStep_sum_sq_le_curl hNf (trilinearHalfLinkLift4D hNf Y)
  simp_rw [hcorner] at hrib
  exact hrib.trans (mul_le_mul_of_nonneg_left
    (trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le hNf Y).1 (by norm_num))

/-!
## Section 4 (`GFSC4`): Non-Tree Cell-Tree Gauge Projection `projectNonTreeGauge4D` and
   Exact Quadratic Block-Step Schur Curl Preservation
-/

/-- Additive intra-cell spanning-tree potential `cellTreePotential4D hNf A` vanishing at every
    cell root `dblSite4D z` (obtained via `Multiplicative E` from `intraBlockTreeGauge`). -/
def cellTreePotential4D {E : Type*} [AddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) : Site4D Nf → E :=
  fun y ↦ Multiplicative.toAdd
    (intraBlockTreeGauge hNf (fun e ↦ Multiplicative.ofAdd (A e)) y)

/-- Projects any fine field `A : Link4D Nf → E` onto `NonTreeLink4D Nc Nf → E` by subtracting
    the cell-tree gradient `latticeGrad4D (cellTreePotential4D hNf A)`. -/
def projectNonTreeGauge4D {E : Type*} [AddCommGroup E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) : NonTreeLink4D Nc Nf → E :=
  fun w ↦ A w.1 - latticeGrad4D (cellTreePotential4D hNf A) w.1

/-- **`GFSC4a` (`projectNonTreeGauge4D_preserves_curl_and_stapledAvg` — `PoC-23` `K2d`).**
    1. `extendTreeZero (projectNonTreeGauge4D hNf A) = A - latticeGrad4D (cellTreePotential4D hNf
       A)`;
    2. `cellTreePotential4D hNf A (dblSite4D z) = 0` at every cell root `z : Site4D Nc`;
    3. `linPlaqCurl (extendTreeZero (projectNonTreeGauge4D hNf A)) = linPlaqCurl A` and
       `linStapledAvg (extendTreeZero (projectNonTreeGauge4D hNf A)) = linStapledAvg A`! -/
theorem projectNonTreeGauge4D_preserves_curl_and_stapledAvg
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (A : Link4D Nf → E) :
    extendTreeZero (projectNonTreeGauge4D hNf A) =
      A - latticeGrad4D (cellTreePotential4D hNf A) ∧
    (∀ z : Site4D Nc, cellTreePotential4D hNf A (dblSite4D (Nf := Nf) z) = 0) ∧
    linPlaqCurl (extendTreeZero (projectNonTreeGauge4D hNf A)) = linPlaqCurl A ∧
    linStapledAvg (Nc := Nc) (extendTreeZero (projectNonTreeGauge4D hNf A)) =
      linStapledAvg (Nc := Nc) A := by
  let U : Link4D Nf → Multiplicative E := fun e ↦ Multiplicative.ofAdd (A e)
  have hgt_eq : ∀ e : Link4D Nf,
      Multiplicative.toAdd (gaugeTransform4D (intraBlockTreeGauge hNf U) U e) =
        A e - latticeGrad4D (cellTreePotential4D hNf A) e := fun e ↦ by
    unfold gaugeTransform4D cellTreePotential4D latticeGrad4D
    dsimp only [U]
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    abel
  have hext : extendTreeZero (projectNonTreeGauge4D hNf A) =
      A - latticeGrad4D (cellTreePotential4D hNf A) := by
    funext e
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [extendTreeZero_mem_tree _ he]
      unfold treeLinkFinset at he
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      have hfix := congrArg Multiplicative.toAdd
        (intraBlockTreeGauge_fixes_tree hNf U t)
      rw [hgt_eq] at hfix
      exact hfix.symm
    · unfold extendTreeZero projectNonTreeGauge4D
      rw [dite_eq_left he]; rfl
  have hroot : ∀ z : Site4D Nc, cellTreePotential4D hNf A (dblSite4D (Nf := Nf) z) = 0 :=
    fun z ↦ congrArg Multiplicative.toAdd
      (congrFun (coarseGaugeOf_intraBlockTreeGauge hNf U) z)
  have hcurl : linPlaqCurl (extendTreeZero (projectNonTreeGauge4D hNf A)) = linPlaqCurl A := by
    rw [hext]
    funext ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    unfold linPlaqCurl latticeGrad4D; dsimp only [Pi.sub_apply]
    rw [shiftSite4D_comm y (ne_of_lt hlt).symm]
    abel
  have hstap : linStapledAvg (Nc := Nc) (extendTreeZero (projectNonTreeGauge4D hNf A)) =
      linStapledAvg (Nc := Nc) A := by
    rw [hext]
    set φ := cellTreePotential4D hNf A
    have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
        linCondStep (A - latticeGrad4D φ) y ν b =
          linCondStep A y ν b - (φ (condStepSite y ν b) - φ y) := fun y ν b ↦ by
      cases b <;> simp [linCondStep, condStepSite, latticeGrad4D]
    have hfwd : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        linFwdTrans (A - latticeGrad4D φ) y η σ =
          linFwdTrans A y η σ -
            (φ (condStepSite (condStepSite (condStepSite
              (condStepSite y (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
              (σ 2) (η (σ 2))) (σ 3) (η (σ 3))) - φ y) := fun y η σ ↦ by
      unfold linFwdTrans; simp only [hcond]; abel
    have hpath : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        linStapledPath (A - latticeGrad4D φ) ℓ η σ = linStapledPath A ℓ η σ :=
      fun ⟨x, μ⟩ η σ ↦ by
        have hf4 : ∀ w : Site4D Nc,
            condStepSite (condStepSite (condStepSite
              (condStepSite (dblSite4D (Nf := Nf) w) (σ 0) (η (σ 0)))
              (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) =
            blockSite4D (Nf := Nf) w η := fun w ↦ by
          have hcs : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
              condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) :=
            fun y ν b ↦ by
              cases b <;> simp [condStepSite, boolStep, shiftSite4D_eq_add_single_gfsc]
          simp only [hcs]
          have hsum : (∑ i : Fin 4,
              Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
              fineOffset (Nf := Nf) η := by
            rw [Equiv.sum_comp σ
              (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
            funext ρ; simp only [Finset.sum_apply, fineOffset]
            rw [Finset.sum_eq_single ρ]
            · simp
            · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
            · intro h; exact absurd (Finset.mem_univ ρ) h
          unfold blockSite4D; rw [← hsum, Fin.sum_univ_four]; abel
        have hs2 : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η) μ) μ =
            blockSite4D (Nf := Nf) (shiftSite4D x μ) η := by
          cases hη : η μ
          · rw [shiftSite4D_blockSite4D_false_gfsc x hη,
              shiftSite4D_blockSite4D_true_gfsc hNf x (by simp)]
            have hclr : Function.update (Function.update η μ true) μ false = η := by
              funext ρ; by_cases h : ρ = μ
              · subst h; simp [hη]
              · simp [h]
            rw [hclr]
          · rw [shiftSite4D_blockSite4D_true_gfsc hNf x hη,
              shiftSite4D_blockSite4D_false_gfsc (shiftSite4D x μ) (by simp)]
            have hset : Function.update (Function.update η μ false) μ true = η := by
              funext ρ; by_cases h : ρ = μ
              · subst h; simp [hη]
              · simp [h]
            rw [hset]
        unfold linStapledPath linLongTwoStep
        rw [hfwd, hfwd, hf4 x, hf4 (shiftSite4D x μ)]
        dsimp only [Pi.sub_apply, latticeGrad4D]
        rw [hs2, hroot x, hroot (shiftSite4D x μ)]
        abel
    funext ℓ; unfold linStapledAvg; simp_rw [hpath]
  exact ⟨hext, hroot, hcurl, hstap⟩

/-- **`GFSC4b` (`quadraticBlockStep_trilinear_upper_and_schur_form`).**
    At the non-tree projected trilinear cochain lift `X_lift := projectNonTreeGauge4D hNf
    (trilinearHalfLinkLift4D hNf Y)`, the fine curl + soft-block stapled quadratic form satisfies
    `β * ∑_p ‖linPlaqCurl (extendTreeZero X_lift) p‖ ^ 2 +
      β * a_0 * ∑_ℓ ‖linStapledAvg (extendTreeZero X_lift) ℓ - Y ℓ‖ ^ 2 ≤
      β * (1 + 256 * a_0) * ∑_P ‖linPlaqCurl Y P‖ ^ 2`
    (vanishing identically on **every** pure coarse gauge gradient `Y = latticeGrad4D g`!). -/
theorem quadraticBlockStep_trilinear_upper_and_zero_on_grad
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a_0 : ℝ} (hβ : 0 ≤ β) (ha0 : 0 ≤ a_0)
    (Y : Link4D Nc → E) :
    let X_lift := projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf Y)
    β * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X_lift) p‖ ^ 2) +
        β * a_0 *
          (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero X_lift) ℓ - Y ℓ‖ ^ 2) ≤
      β * (1 + 256 * a_0) * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ∧
    (∀ g : Site4D Nc → E,
      let X_g := projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf (latticeGrad4D g))
      (∀ p : Plaquette4D Nf, linPlaqCurl (extendTreeZero X_g) p = 0) ∧
      (∀ ℓ : Link4D Nc, linStapledAvg (extendTreeZero X_g) ℓ = latticeGrad4D g ℓ)) := by
  intro X_lift
  obtain ⟨_, _, hcurl, hstap⟩ :=
    projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf (trilinearHalfLinkLift4D hNf Y)
  refine ⟨?_, fun g ↦ ?_⟩
  · dsimp only [X_lift]; rw [hcurl, hstap]
    have h1 := (trilinearHalfLinkLift4D_plaqCurl_and_link_sum_sq_le hNf Y).1
    have h2 := (linStapledAvg_trilinearHalfLinkLift4D_sub_sq_le_curl hNf Y).2
    have hm1 := mul_le_mul_of_nonneg_left h1 hβ
    have hm2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ ha0)
    linarith
  · intro X_g
    obtain ⟨_, _, hc_g, hs_g⟩ :=
      projectNonTreeGauge4D_preserves_curl_and_stapledAvg hNf
        (trilinearHalfLinkLift4D hNf (latticeGrad4D g))
    have hco := trilinearHalfLinkLift4D_coarseGrad_eq_fineGrad hNf g
    refine ⟨fun p ↦ ?_, fun ℓ ↦ ?_⟩
    · dsimp only [X_g]; rw [hc_g, hco]
      rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
      unfold linPlaqCurl latticeGrad4D; dsimp only
      rw [shiftSite4D_comm y (ne_of_lt hlt).symm]
      abel
    · dsimp only [X_g]; rw [hs_g, hco]
      set Φ_g := trilinearSiteInterp4D hNf g
      have hroot_g : ∀ z : Site4D Nc, Φ_g (dblSite4D (Nf := Nf) z) = g z := fun z ↦ by
        have hsymm0 : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) z (fun _ ↦ false)) =
            (z, fun _ ↦ false) :=
          (blockSiteEquiv hNf).symm_apply_apply (z, fun _ ↦ false)
        dsimp only [Φ_g]
        rw [← blockSite4D_zeroParity z]
        unfold trilinearSiteInterp4D; dsimp only
        rw [hsymm0]; dsimp only
        have hm0 : ∀ ζ : Fin 4 → Bool,
            shiftSiteByMask z (maskAnd4D (fun _ ↦ false) ζ) = z := fun _ ↦ by
          funext ρ; simp [shiftSiteByMask, fineOffset, maskAnd4D, boolStep]
        simp_rw [hm0]
        have hc16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
        rw [Finset.sum_const, Finset.card_univ, hc16, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        norm_num
      have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
          linCondStep (latticeGrad4D Φ_g) y ν b =
            Φ_g (condStepSite y ν b) - Φ_g y := fun y ν b ↦ by
        cases b <;> simp [linCondStep, condStepSite, latticeGrad4D]
      have hfwd : ∀ (y : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
          linFwdTrans (latticeGrad4D Φ_g) y η σ =
            Φ_g (condStepSite (condStepSite (condStepSite
              (condStepSite y (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
              (σ 2) (η (σ 2))) (σ 3) (η (σ 3))) - Φ_g y := fun y η σ ↦ by
        unfold linFwdTrans; simp only [hcond]; abel
      have hf4 : ∀ (w : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
          condStepSite (condStepSite (condStepSite
            (condStepSite (dblSite4D (Nf := Nf) w) (σ 0) (η (σ 0)))
            (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) =
          blockSite4D (Nf := Nf) w η := fun w η σ ↦ by
        have hcs : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
            condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := fun y ν b ↦ by
          cases b <;> simp [condStepSite, boolStep, shiftSite4D_eq_add_single_gfsc]
        simp only [hcs]
        have hsum : (∑ i : Fin 4,
            Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
            fineOffset (Nf := Nf) η := by
          rw [Equiv.sum_comp σ
            (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
          funext ρ; simp only [Finset.sum_apply, fineOffset]
          rw [Finset.sum_eq_single ρ]
          · simp
          · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
          · intro h; exact absurd (Finset.mem_univ ρ) h
        unfold blockSite4D; rw [← hsum, Fin.sum_univ_four]; abel
      rcases ℓ with ⟨x, μ⟩
      have hpath_g : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
          linStapledPath (latticeGrad4D Φ_g) (x, μ) η σ = latticeGrad4D g (x, μ) :=
        fun η hη σ ↦ by
          have hημ : η μ = false := (Finset.mem_filter.mp hη).2
          have hs2 : shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η) μ) μ =
              blockSite4D (Nf := Nf) (shiftSite4D x μ) η := by
            rw [shiftSite4D_blockSite4D_false_gfsc x hημ,
              shiftSite4D_blockSite4D_true_gfsc hNf x (by simp)]
            have hclr : Function.update (Function.update η μ true) μ false = η := by
              funext ρ; by_cases h : ρ = μ
              · subst h; simp [hημ]
              · simp [h]
            rw [hclr]
          unfold linStapledPath linLongTwoStep
          rw [hfwd, hfwd, hf4 x η σ, hf4 (shiftSite4D x μ) η σ]
          dsimp only [latticeGrad4D]
          rw [hs2, hroot_g x, hroot_g (shiftSite4D x μ)]
          abel
      unfold linStapledAvg
      rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hpath_g η hη σ]
      have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      have hcard_face : (faceOffsets4D μ).card = 8 := card_faceOffsets4D μ
      simp only [Finset.sum_const, Finset.card_univ, hcard_perm, hcard_face,
        ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_smul, smul_smul]; norm_num

end

end Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
