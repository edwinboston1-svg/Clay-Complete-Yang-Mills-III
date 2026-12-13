/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
import Aperanton.IntraBlockFibreWeld4D

/-!
# Pin-by-Pin `2π`-Periodic Stiffness-to-Center-Twist Bridge & Universal `SU(2)` Axis Twist
(`Aperanton.PeriodicCirclePinByPinTwistBridge4D`, `PCPB1`–`PCPB4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 113
(`3fff53be23`) and Subsection 115.4 (`f63c1ee3a9`), staked strictly before any file of this module
existed on disk.

## What this file proves (`INVENTION-2026-11-24.md §6 (P1)–(P4)` & `Reading Log §53.2`)

1. **`PCPB1` (`periodic_twoPi_oscillation_le_half_pi_sq_of_secondDeriv_le`):**
   For **ANY** `2π`-periodic function `F : ℝ → ℝ` (`∀ t, F (t + 2 * π) = F t`) with derivatives
   `F', F'' : ℝ → ℝ` (`HasDerivAt F (F' t) t`, `HasDerivAt F' (F'' t) t`) satisfying ONLY the
   **upper** second-derivative bound `∀ t, F'' t ≤ h` (`0 ≤ h`) — with **zero** evenness
   `F(-t) = F(t)` and **zero** reflection-positivity assumed — at the global minimum `t₀` of `F`
   on `[0, 2 * π]`, `F' t₀ = 0` and every `t ∈ ℝ` has a `2π ℤ`-translate within distance `≤ π` of
   `t₀`, giving `∀ t₁ t₂ : ℝ, |F t₁ - F t₂| ≤ (Real.pi ^ 2 / 2) * h`.
2. **`PCPB2` (`pinByPin_defect_le_of_negLog_oscillation`):**
   Converts `|(-Real.log Z_π) - (-Real.log Z₀)| ≤ B` (`0 < Z₀`, `0 < Z_π`) into the pin-by-pin
   center-twist defect bound `1 - Z_π / Z₀ ≤ B`.
3. **`PCPB3` (`periodic_torus_twistDefect_le_of_pinByPin_goodWall`):**
   Disintegrates the unpinned periodic-torus twist defect `1 - ∫ r(ω) ∂ν` (`0 ≤ r(ω)`, instantiated
   on `linkHaar4D (SUNGroup 3)` in `Probe` and `Forged1`) over good walls `G_wall`
   (`1 - r(ω) ≤ (π² / 2) * h`) and rare bad walls `G_wallᶜ` (`(ν G_wallᶜ).toReal ≤ δ_bad`), proving
   `1 - ∫ r(ω) ∂ν ≤ (Real.pi ^ 2 / 2) * h + δ_bad` with zero Ginibre/FKG wall-order input.
4. **`PCPB4` (`su2PauliDot`, `su2AxisExp`, `su2AxisTwist_at_pi_eq_neg_one_and_periodic`):**
   Formalizes `INVENTION §6 (P1)` (`Pass 127B`): for EVERY unit axis `(n₁, n₂, n₃) ∈ S²`
   (`n₁² + n₂² + n₃² = 1`), the `SU(2)` Pauli curve `exp(i t (n · σ))` satisfies `(n · σ)² = 1`,
   `exp(i · 0 · (n · σ)) = 1`, `exp(i · π · (n · σ)) = -1` (**independent of `(n₁, n₂, n₃)`**,
   so twisting every straddling link along ANY wall-flowed axis field `n(x; ω)` lands on the exact
   center-twisted periodic sector `-I_2 · U_ℓ` at `t = π`!), `2π`-periodicity, `Uᴴ U = 1`, and
   `det U = 1`, together with the `¬ SimplyConnectedSpace (SONGroup 3)` guard.

## Attribution & Candor (`Law 51` & `Reading Log §§62.62, 62.65, 62.66`, `72f67a5520`)

* `W = 0` on periodic global-minimum Taylor calculus, `2 × 2` Pauli Euler exponentiation, and
  probability-measure indicator splitting.
* **`§62.65 (2)(a)–(b)` & `§62.66 (2)–(4)` (`72f67a5520`) Exact Reading of `PCPB3`'s `G_wall`:**
  1. In `(CW4)`, cells decouple ONLY given the complete **bare** boundary slice links `C`
     (`§62.65 (2)(a)`), and transfer-kernel positivity `K_T ≥ 0` implies `-1 ≤ R_T(C) ≤ 1` for
     every bare wall (`§62.66 (2)(a)`; e.g. anticommuting `(i, j)` is a twist eater with `R_T ≡ 1`).
  2. Along rotations of bare seam links on a rough wall, lack of a coherent parallel-transported
     axis keeps the second derivative large (`~ β L²` or `β L`, `§62.65 (2)(b)`).
  3. Therefore `PCPB3`'s `G_wall` event (`1 - r(ω) ≤ (π² / 2) h` with rare `G_wallᶜ`) **cannot be
     obtained from a second derivative along rotations of bare seam links (`§62.65 (2)(b)`); taken
     as a premise in its ratio form, it is equivalent to the periodic flux-half conclusion (`ρ → 1`)
     by Markov's inequality (`§62.66 (2)(b)` & `(4)`, withdrawing `§62.65 (2)(c)`).**
* **`§62.62 (3)(a)–(c)` (`3eff60072b`):** `52.8(3)` (`52.5`), `52.8(2)`, the per-octave drop
  (the crossover itself), `(UNB)`, and `CLAY_STATEMENT_4D` all remain `OPEN`.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**

## What this file does not prove
* `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
* `periodic_torus_twistDefect_le_of_pinByPin_goodWall` takes `hG`, `hr_int`, `hr_nn`, `hh_nn`,
  `hgood`, `hbad` and discharges none of them. `hgood` is the good-wall premise and `hbad` the
  bound on the measure of the other walls. As the section above says, that premise in its ratio
  form is equivalent to the conclusion it is used for: the theorem does not obtain it.
* `pinByPin_defect_le_of_negLog_oscillation` takes `hZ₀`, `hZ_π`, `hosc`;
  `periodic_twoPi_oscillation_le_half_pi_sq_of_secondDeriv_le` takes `hh_nn`, `hper`, `hdF`,
  `hdF'`, `hF''_le`; `su2AxisTwist_at_pi_eq_neg_one_and_periodic` takes `hunit`.
* No bound on a second derivative along a twist, and no bound on an oscillation of the logarithm
  of a partition function, is proved here for Wilson's measure: `hF''_le` and `hosc` are
  hypotheses.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicCirclePinByPinTwistBridge4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`PCPB1`): `2π`-Periodic Oscillation `≤ (π² / 2) * h` Without Symmetry -/

private lemma exists_int_shift_abs_le_pi (x t₀ : ℝ) :
    ∃ k : ℤ, |(x + (k : ℝ) * (2 * Real.pi)) - t₀| ≤ Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let q : ℝ := ((x - t₀) + Real.pi) / (2 * Real.pi)
  let m : ℤ := Int.floor q
  have hle_m : (m : ℝ) * (2 * Real.pi) ≤ (x - t₀) + Real.pi := by
    have h1 : (m : ℝ) ≤ q := Int.floor_le q
    have h2 := mul_le_mul_of_nonneg_right h1 h2pi.le
    dsimp only [q] at h2
    rwa [div_mul_cancel₀ _ h2pi.ne'] at h2
  have hlt_m : (x - t₀) + Real.pi ≤ (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
    have h1 : q ≤ (m : ℝ) + 1 := (Int.lt_floor_add_one q).le
    have h2 := mul_le_mul_of_nonneg_right h1 h2pi.le
    dsimp only [q] at h2
    rw [div_mul_cancel₀ _ h2pi.ne'] at h2
    linarith
  refine ⟨-m, abs_le.mpr ⟨?_, ?_⟩⟩
  · push_cast
    linarith
  · push_cast
    linarith

private lemma periodic_int_mul {F : ℝ → ℝ} (T : ℝ) (hper : ∀ t : ℝ, F (t + T) = F t) :
    ∀ (k : ℤ) (t : ℝ), F (t + (k : ℝ) * T) = F t := by
  have hnat : ∀ (n : ℕ) (t : ℝ), F (t + (n : ℝ) * T) = F t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
        intro t
        have heq : t + ((n + 1 : ℕ) : ℝ) * T = (t + (n : ℝ) * T) + T := by push_cast; ring
        rw [heq, hper, ih]
  intro k t
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact_mod_cast hnat n t
  · have hback : (t - (n : ℝ) * T) + (n : ℝ) * T = t := by ring
    have h1 := hnat n (t - (n : ℝ) * T)
    rw [hback] at h1
    push_cast
    have hneg : t + -(n : ℝ) * T = t - (n : ℝ) * T := by ring
    rw [hneg]
    exact h1.symm

private lemma taylor_quad_upper_of_deriv_zero_and_secondDeriv_le
    {F F' F'' : ℝ → ℝ} {t₀ h : ℝ}
    (hdF : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hdF' : ∀ t : ℝ, HasDerivAt F' (F'' t) t)
    (hF'0 : F' t₀ = 0)
    (hF''_le : ∀ t : ℝ, F'' t ≤ h) :
    ∀ y : ℝ, F y - F t₀ ≤ (h / 2) * (y - t₀) ^ 2 := by
  intro y
  let G : ℝ → ℝ := fun s ↦ F s - F t₀ - (h / 2) * (s - t₀) ^ 2
  let G' : ℝ → ℝ := fun s ↦ F' s - h * (s - t₀)
  have hdG : ∀ s : ℝ, HasDerivAt G (G' s) s := fun s ↦ by
    have hsq : HasDerivAt (fun s ↦ (h / 2) * (s - t₀) ^ 2) (h * (s - t₀)) s := by
      have h1 := ((hasDerivAt_id s).sub_const t₀).pow 2
      have h2 := h1.const_mul (h / 2)
      exact h2.congr_deriv (by dsimp only [id]; ring)
    exact ((hdF s).sub_const (F t₀)).sub hsq
  have hdG' : ∀ s : ℝ, HasDerivAt G' (F'' s - h) s := fun s ↦ by
    have h1 := ((hasDerivAt_id s).sub_const t₀).const_mul h
    simp only [mul_one] at h1
    exact (hdF' s).sub h1
  have hanti_G' : Antitone G' :=
    antitone_of_deriv_nonpos (fun s ↦ (hdG' s).differentiableAt) fun s ↦ by
      rw [(hdG' s).deriv]; linarith [hF''_le s]
  have hG'0 : G' t₀ = 0 := by dsimp only [G']; rw [hF'0, sub_self, mul_zero, sub_self]
  have hG0 : G t₀ = 0 := by dsimp only [G]; ring
  rcases le_total t₀ y with hle | hge
  · have hG_anti : AntitoneOn G (Set.Ici t₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ici t₀)
        (Differentiable.continuous (fun s ↦ (hdG s).differentiableAt)).continuousOn
        (fun s _ ↦ (hdG s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hdG s).deriv]
          exact (hanti_G' hs.le).trans_eq hG'0)
    have hGy := hG_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle) hle
    rw [hG0] at hGy
    dsimp only [G] at hGy
    linarith
  · have hG_mono : MonotoneOn G (Set.Iic t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Iic t₀)
        (Differentiable.continuous (fun s ↦ (hdG s).differentiableAt)).continuousOn
        (fun s _ ↦ (hdG s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Iic] at hs
          rw [(hdG s).deriv]
          exact hG'0.symm.le.trans (hanti_G' hs.le))
    have hGy := hG_mono (Set.mem_Iic.mpr hge) (Set.mem_Iic.mpr le_rfl) hge
    rw [hG0] at hGy
    dsimp only [G] at hGy
    linarith

/-- **`PCPB1` (`periodic_twoPi_oscillation_le_half_pi_sq_of_secondDeriv_le`):**
    Any `C²` `2π`-periodic real function `F` with `F''(t) ≤ h` (`0 ≤ h`) has global oscillation
    `|F t₁ - F t₂| ≤ (π² / 2) * h` across ALL `t₁, t₂ ∈ ℝ` without any reflection symmetry. -/
theorem periodic_twoPi_oscillation_le_half_pi_sq_of_secondDeriv_le
    {F F' F'' : ℝ → ℝ} {h : ℝ} (hh_nn : 0 ≤ h)
    (hper : ∀ t : ℝ, F (t + 2 * Real.pi) = F t)
    (hdF : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hdF' : ∀ t : ℝ, HasDerivAt F' (F'' t) t)
    (hF''_le : ∀ t : ℝ, F'' t ≤ h)
    (t₁ t₂ : ℝ) :
    |F t₁ - F t₂| ≤ (Real.pi ^ 2 / 2) * h := by
  have hcont : Continuous F := Differentiable.continuous (fun t ↦ (hdF t).differentiableAt)
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_rfl, (by positivity : (0 : ℝ) ≤ 2 * Real.pi)⟩
  obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hglob_min : IsMinOn F Set.univ t₀ := by
    intro x _
    change F t₀ ≤ F x
    obtain ⟨k, hk⟩ := exists_int_shift_abs_le_pi x Real.pi
    have hx_mem : x + (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      rw [abs_le] at hk
      exact ⟨by linarith, by linarith⟩
    have h1 : F t₀ ≤ F (x + (k : ℝ) * (2 * Real.pi)) := ht₀_min hx_mem
    rwa [periodic_int_mul (2 * Real.pi) hper k x] at h1
  have hloc_min : IsLocalMin F t₀ := hglob_min.isLocalMin Filter.univ_mem
  have hF'0 : F' t₀ = 0 := hloc_min.hasDerivAt_eq_zero (hdF t₀)
  have hbound : ∀ x : ℝ, 0 ≤ F x - F t₀ ∧ F x - F t₀ ≤ (Real.pi ^ 2 / 2) * h := fun x ↦ by
    refine ⟨sub_nonneg.mpr (hglob_min (Set.mem_univ x)), ?_⟩
    obtain ⟨k, hk⟩ := exists_int_shift_abs_le_pi x t₀
    set y := x + (k : ℝ) * (2 * Real.pi)
    have hFy : F y = F x := periodic_int_mul (2 * Real.pi) hper k x
    have htay := taylor_quad_upper_of_deriv_zero_and_secondDeriv_le hdF hdF' hF'0 hF''_le y
    have hsq : (y - t₀) ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    have hmul : (h / 2) * (y - t₀) ^ 2 ≤ (Real.pi ^ 2 / 2) * h := by
      have hm := mul_le_mul_of_nonneg_left hsq (div_nonneg hh_nn zero_le_two)
      linarith
    rw [← hFy]
    exact htay.trans hmul
  obtain ⟨h1_lo, h1_hi⟩ := hbound t₁
  obtain ⟨h2_lo, h2_hi⟩ := hbound t₂
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 2 (`PCPB2` & `PCPB3`): Pin-by-Pin Ratio & Periodic-Torus Center-Twist Defect -/

/-- **`PCPB2` (`pinByPin_defect_le_of_negLog_oscillation`):**
    If `0 < Z₀`, `0 < Z_π`, and `|(-log Z_π) - (-log Z₀)| ≤ B`, then `1 - Z_π / Z₀ ≤ B`. -/
theorem pinByPin_defect_le_of_negLog_oscillation
    {Z₀ Z_π B : ℝ} (hZ₀ : 0 < Z₀) (hZ_π : 0 < Z_π)
    (hosc : |(-Real.log Z_π) - (-Real.log Z₀)| ≤ B) :
    1 - Z_π / Z₀ ≤ B := by
  have hlog_le : Real.log Z₀ - Real.log Z_π ≤ B := (le_abs_self _).trans (by
    have heq : Real.log Z₀ - Real.log Z_π = (-Real.log Z_π) - (-Real.log Z₀) := by ring
    rwa [heq])
  have hneg : -B ≤ Real.log (Z_π / Z₀) := by
    rw [Real.log_div hZ_π.ne' hZ₀.ne']
    linarith
  have hexp : Real.exp (-B) ≤ Z_π / Z₀ := by
    have h1 := Real.exp_le_exp.mpr hneg
    rwa [Real.exp_log (div_pos hZ_π hZ₀)] at h1
  have hlin : 1 - B ≤ Real.exp (-B) := by linarith [Real.add_one_le_exp (-B)]
  linarith

/-- **`PCPB3` (`periodic_torus_twistDefect_le_of_pinByPin_goodWall`):**
    Disintegrating the periodic-torus twist ratio `ρ₁ = ∫ r(ω) ∂ν` (`0 ≤ r(ω)`) over bare walls in
    `G_wall` (`1 - r(ω) ≤ (π² / 2) * h`) and complement `G_wallᶜ` (`(ν G_wallᶜ).toReal ≤ δ_bad`)
    bounds `1 - ∫ r(ω) ∂ν ≤ (π² / 2) * h + δ_bad` (per `§62.66 (4)`: `G_wall` cannot be obtained
    from a second derivative along rotations of bare seam links, and taken as a premise in its ratio
    form is equivalent to `ρ₁ → 1` by Markov's inequality). -/
theorem periodic_torus_twistDefect_le_of_pinByPin_goodWall
    {Ω_w : Type*} [MeasurableSpace Ω_w] (ν : Measure Ω_w) [IsProbabilityMeasure ν]
    (G_wall : Set Ω_w) (hG : MeasurableSet G_wall)
    (r : Ω_w → ℝ) (hr_int : Integrable r ν)
    (hr_nn : ∀ ω : Ω_w, 0 ≤ r ω)
    {h δ_bad : ℝ} (hh_nn : 0 ≤ h)
    (hgood : ∀ ω ∈ G_wall, 1 - r ω ≤ (Real.pi ^ 2 / 2) * h)
    (hbad : (ν G_wallᶜ).toReal ≤ δ_bad) :
    1 - ∫ ω, r ω ∂ν ≤ (Real.pi ^ 2 / 2) * h + δ_bad := by
  set η : ℝ := (Real.pi ^ 2 / 2) * h
  have hη_nn : 0 ≤ η := by positivity
  have hi_def : Integrable (fun ω ↦ 1 - r ω) ν := (integrable_const 1).sub hr_int
  have h1 : 1 - ∫ ω, r ω ∂ν = ∫ ω, (1 - r ω) ∂ν := by
    rw [integral_sub (integrable_const 1) hr_int, integral_const, probReal_univ, one_smul]
  rw [h1]
  let maj : Ω_w → ℝ := fun ω ↦ η + G_wallᶜ.indicator (fun _ ↦ (1 : ℝ)) ω
  have hpt : ∀ ω : Ω_w, 1 - r ω ≤ maj ω := fun ω ↦ by
    by_cases hω : ω ∈ G_wall
    · have hnot : ω ∉ G_wallᶜ := fun hc ↦ hc hω
      simp only [maj, Set.indicator_of_notMem hnot, add_zero]
      exact hgood ω hω
    · have hmem : ω ∈ G_wallᶜ := hω
      simp only [maj, Set.indicator_of_mem hmem]
      linarith [hr_nn ω, hη_nn]
  have hi_ind : Integrable (G_wallᶜ.indicator (fun _ : Ω_w ↦ (1 : ℝ))) ν :=
    (integrable_const 1).indicator hG.compl
  have hi_maj : Integrable maj ν := (integrable_const η).add hi_ind
  have hint_le : ∫ ω, (1 - r ω) ∂ν ≤ ∫ ω, maj ω ∂ν := integral_mono hi_def hi_maj hpt
  have hmaj_eq : ∫ ω, maj ω ∂ν = η + (ν G_wallᶜ).toReal := by
    dsimp only [maj]
    rw [integral_add (integrable_const η) hi_ind, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hG.compl, smul_eq_mul, mul_one, measureReal_def]
  linarith

/-! ## Section 3 (`PCPB4`): Universal `SU(2)` Unit-Axis Twist `exp(i π (n · σ)) = -I_2` (`(P1)`) -/

/-- **`PCPB4a` (`su2PauliDot`):**
    Hermitian traceless `2 × 2` Pauli dot matrix `n · σ` for any colour axis `(n₁, n₂, n₃) ∈ ℝ³`. -/
def su2PauliDot (n₁ n₂ n₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(n₃ : ℂ), (n₁ : ℂ) - Complex.I * (n₂ : ℂ)],
    ![(n₁ : ℂ) + Complex.I * (n₂ : ℂ), -(n₃ : ℂ)]]

/-- **`PCPB4b` (`su2AxisExp`):**
    Exact `SU(2)` axis-twist curve `exp(i t (n · σ)) = (cos t) I_2 + (i sin t) (n · σ)`. -/
def su2AxisExp (n₁ n₂ n₃ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sin t : ℂ)) • su2PauliDot n₁ n₂ n₃

/-- **`PCPB4c` (`su2AxisTwist_at_pi_eq_neg_one_and_periodic` — `INVENTION §6 (P1)`):**
    For EVERY unit axis `(n₁, n₂, n₃) ∈ S²` (`n₁² + n₂² + n₃² = 1`):
    1. `(n · σ) ^ 2 = 1`;
    2. `su2AxisExp n₁ n₂ n₃ 0 = 1`;
    3. `su2AxisExp n₁ n₂ n₃ Real.pi = -1` (**independent of `(n₁, n₂, n₃)`**, hitting the exact
       center-twisted periodic sector `-I_2` at `t = π` for ANY wall-flowed axis field `n(x; ω)`!);
    4. Exact `2π`-periodicity `su2AxisExp n₁ n₂ n₃ (t + 2 * Real.pi) = su2AxisExp n₁ n₂ n₃ t`;
    5. Unitarity `(su2AxisExp n₁ n₂ n₃ t)ᴴ * su2AxisExp n₁ n₂ n₃ t = 1` and `det = 1`;
    6. Explicit `¬ SimplyConnectedSpace (SONGroup 3)` guard. -/
theorem su2AxisTwist_at_pi_eq_neg_one_and_periodic
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    let P := su2PauliDot n₁ n₂ n₃
    P ^ 2 = 1 ∧
    su2AxisExp n₁ n₂ n₃ 0 = 1 ∧
    su2AxisExp n₁ n₂ n₃ Real.pi = -1 ∧
    (∀ t : ℝ, su2AxisExp n₁ n₂ n₃ (t + 2 * Real.pi) = su2AxisExp n₁ n₂ n₃ t) ∧
    (∀ t : ℝ, (su2AxisExp n₁ n₂ n₃ t)ᴴ * su2AxisExp n₁ n₂ n₃ t = 1 ∧
      Matrix.det (su2AxisExp n₁ n₂ n₃ t) = 1) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  dsimp only
  set P := su2PauliDot n₁ n₂ n₃
  have fin2_cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hunitC : (n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2 + (n₃ : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  have e00 : P 0 0 = (n₃ : ℂ) := rfl
  have e01 : P 0 1 = (n₁ : ℂ) - Complex.I * (n₂ : ℂ) := rfl
  have e10 : P 1 0 = (n₁ : ℂ) + Complex.I * (n₂ : ℂ) := rfl
  have e11 : P 1 1 = -(n₃ : ℂ) := rfl
  have h01ne : (0 : Fin 2) ≠ 1 := by decide
  have h10ne : (1 : Fin 2) ≠ 0 := by decide
  have hP_sq : P ^ 2 = 1 := by
    rw [sq]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rw [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, Matrix.one_apply_eq]
      linear_combination hunitC - (n₂ : ℂ) ^ 2 * Complex.I_sq
    · rw [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e11, Matrix.one_apply_ne h01ne]
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, e10, e00, e11, Matrix.one_apply_ne h10ne]
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, e10, e01, e11, Matrix.one_apply_eq]
      linear_combination hunitC - (n₂ : ℂ) ^ 2 * Complex.I_sq
  have h0 : su2AxisExp n₁ n₂ n₃ 0 = 1 := by
    unfold su2AxisExp
    simp
  have hpi : su2AxisExp n₁ n₂ n₃ Real.pi = -1 := by
    unfold su2AxisExp
    rw [Real.cos_pi, Real.sin_pi]
    simp
  have hper : ∀ t : ℝ, su2AxisExp n₁ n₂ n₃ (t + 2 * Real.pi) = su2AxisExp n₁ n₂ n₃ t := by
    intro t
    unfold su2AxisExp
    rw [Real.cos_add, Real.sin_add, Real.cos_two_pi, Real.sin_two_pi]
    simp
  have hstar : ∀ z : ℂ, star z = (starRingEnd ℂ) z := fun _ ↦ rfl
  have hP_herm : Pᴴ = P := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rw [Matrix.conjTranspose_apply, e00, hstar, Complex.conj_ofReal]
    · rw [Matrix.conjTranspose_apply, e10, e01, hstar, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · rw [Matrix.conjTranspose_apply, e01, e10, hstar, map_sub, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · rw [Matrix.conjTranspose_apply, e11, hstar, map_neg, Complex.conj_ofReal]
  have hsu2 : ∀ t : ℝ, (su2AxisExp n₁ n₂ n₃ t)ᴴ * su2AxisExp n₁ n₂ n₃ t = 1 ∧
      Matrix.det (su2AxisExp n₁ n₂ n₃ t) = 1 := by
    intro t
    have hcs : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    have hU_unit : (su2AxisExp n₁ n₂ n₃ t)ᴴ * su2AxisExp n₁ n₂ n₃ t = 1 := by
      have hconj : (su2AxisExp n₁ n₂ n₃ t)ᴴ =
          (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (Complex.I * (Real.sin t : ℂ)) • P := by
        unfold su2AxisExp
        change ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin t : ℂ)) • P)ᴴ = _
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hP_herm]
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul,
          neg_smul, sub_eq_add_neg]
      unfold su2AxisExp
      change (su2AxisExp n₁ n₂ n₃ t)ᴴ *
        ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin t : ℂ)) • P) = 1
      rw [hconj]
      set c : ℂ := (Real.cos t : ℂ)
      set a : ℂ := Complex.I * (Real.sin t : ℂ)
      have hP2 : P * P = 1 := by rwa [← sq]
      calc (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - a • P) *
              (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) + a • P)
          = (c * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (c * a) • P -
              (a * c) • P - (a * a) • (P * P) := by
            simp only [mul_add, sub_mul, smul_mul_smul_comm, mul_one, one_mul]
            abel
        _ = (c ^ 2 - a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [hP2, show c * a = a * c by ring, add_sub_cancel_right, ← sq, ← sq, sub_smul]
        _ = 1 := by
            have hca : c ^ 2 - a ^ 2 = 1 := by
              dsimp only [c, a]
              calc (Real.cos t : ℂ) ^ 2 - (Complex.I * (Real.sin t : ℂ)) ^ 2
                  = ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) -
                      (Real.sin t : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
                _ = 1 := by rw [Complex.I_sq, hcs]; ring
            rw [hca, one_smul]
    have hdet : Matrix.det (su2AxisExp n₁ n₂ n₃ t) = 1 := by
      set M := su2AxisExp n₁ n₂ n₃ t
      have hM : ∀ i j : Fin 2, M i j =
          (Real.cos t : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
            Complex.I * (Real.sin t : ℂ) * P i j := fun i j ↦ by
        change ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin t : ℂ)) • P) i j = _
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      have h00 : M 0 0 = (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) * (n₃ : ℂ) := by
        rw [hM, Matrix.one_apply_eq, e00]
        ring
      have h11 : M 1 1 = (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) * (n₃ : ℂ) := by
        rw [hM, Matrix.one_apply_eq, e11]
        ring
      have h01 : M 0 1 =
          Complex.I * (Real.sin t : ℂ) * ((n₁ : ℂ) - Complex.I * (n₂ : ℂ)) := by
        rw [hM, Matrix.one_apply_ne h01ne, e01]
        ring
      have h10 : M 1 0 =
          Complex.I * (Real.sin t : ℂ) * ((n₁ : ℂ) + Complex.I * (n₂ : ℂ)) := by
        rw [hM, Matrix.one_apply_ne h10ne, e10]
        ring
      rw [Matrix.det_fin_two, h00, h11, h01, h10]
      calc ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) * (n₃ : ℂ)) *
              ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) * (n₃ : ℂ)) -
              Complex.I * (Real.sin t : ℂ) * ((n₁ : ℂ) - Complex.I * (n₂ : ℂ)) *
                (Complex.I * (Real.sin t : ℂ) * ((n₁ : ℂ) + Complex.I * (n₂ : ℂ)))
          = ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 *
              ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2 + (n₃ : ℂ) ^ 2)) -
              (Real.sin t : ℂ) ^ 2 * (Complex.I ^ 2 + 1) *
                ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2 * (1 - Complex.I ^ 2) + (n₃ : ℂ) ^ 2) := by ring
        _ = 1 := by rw [Complex.I_sq, hunitC, mul_one, hcs]; ring
    exact ⟨hU_unit, hdet⟩
  exact ⟨hP_sq, h0, hpi, hper, hsu2, so3_not_simplyConnectedSpace_and_guard_refusal.1⟩

end

end Aperanton.PeriodicCirclePinByPinTwistBridge4D
