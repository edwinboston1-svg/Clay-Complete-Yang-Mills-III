/-
  Aperanton/OSEnergyMeasure4D.lean -- THE ENERGY MEASURE OF AN OSTERWALDER-SCHRADER DATUM: THE
  TWO-POINT FUNCTIONS IN EUCLIDEAN TIME ARE LAPLACE TRANSFORMS OF POSITIVE MEASURES, AND THE GAP
  IS A HOLE IN THEIR SUPPORT.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 41
  (staked alone; this file was written before that commit and first elaborated after it).

  The pieces are lane A7's `hpow A z = cfc (powFn z) A` at `A = osGen D` with `0 ≤ A`, `‖A‖ ≤ 1`
  (`OSRealTimeReconstruction`), and Mathlib's continuous functional calculus on a set that
  contains the spectrum (`cfcHomSuperset`) and Riesz-Markov-Kakutani theorem for positive
  functionals on `C_c(X, ℝ)` (`RealRMK.rieszMeasure`, `RealRMK.integral_rieszMeasure`).
  The classical statement is Bernstein-Widder's in its operator form; `W = 0`.

  What is proved, for EVERY datum `D`, with `A = osGen D`.
   M1  `osGen_spectrum_subset`: the spectrum of `A` over `ℝ` lies in `[0, 1]`.
   M2  `energyMeasure D v`, a finite measure on `[0, 1]`; `integral_energyMeasure`:
       `∫ g dμ_v = Re⟪v, g(A) v⟫` for every continuous `g : [0, 1] → ℝ`;
       `energyMeasure_real_univ`: its total mass is `‖v‖²`.
   M3  `energyCalc_pow`, `integral_pow_energyMeasure`, `integral_pow_energyMeasure_real`,
       `integral_pow_energyMeasure_embed`: `∫ λ^t dμ = Re⟪v, A^t v⟫`, the two-point function at
       the Euclidean time `t > 0`.
   M4  `energyMeasure_gap`: with the gap `Δ`, the measure of a vector orthogonal to the vacuum
       gives no mass to `λ > e^{-Δ}`.
   M5  `carrier_cube_energyMeasure_ball`: on the hypotheses of A3.
   N‴  `coin_integral_pow`.   Y‴  `tele_integral_pow`.
   Past the stake (its by-hand parentheses, now statements about the measure, by
   `ae_eq_const_of_moments`: two moments of a point mass decide it): `coin_energy_ae`, the measure
   of the fair sign sits at `λ = 1`; `tele_energy_ae`, the measure of the flipping sign on the
   complement of the vacuum sits at `λ = e^{-Δ}`, so the edge of M4's hole is attained.

  The corrections of the page's 41.2 (staked alone, `49633440db`):
   C1  `energyMeasure_gap_complex`: M4 for every COMPLEX vector orthogonal to the vacuum.
   C2  `energyMeasure_zero_eq_zero`: under the continuity of the datum at the time `0`, no mass at
       `λ = 0`, for every vector.
   C3  `carrier_cube_energyWitness_ball`: M5 with a vector orthogonal to the vacuum whose
       measure has positive mass, so that it is not a statement about nothing.
   C4  `tele_energy_witness`: the vector, not `0`, whose measure sits at the edge `λ = e^{-Δ}`.

  What this is not: it is not the measure of the page's 39.2 (the energy and the three momenta
  together, on the forward cone, of the two-point function itself); this one is in the energy
  alone and belongs to a vector.

  NOT proved: a measure in the momenta; the three hypotheses of A3 on the lattice.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTwoPoint4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical CompactlySupported

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime

noncomputable section

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ## M1. The spectrum of `e^{-H}` -/

theorem osGen_isSelfAdjoint (D : OSData E) : IsSelfAdjoint (osGen D) :=
  IsSelfAdjoint.of_nonneg (osGen_nonneg D)

/-- **M1: THE SPECTRUM OF `e^{-H}` OVER `ℝ` LIES IN `[0, 1]`.** -/
theorem osGen_spectrum_subset (D : OSData E) : spectrum ℝ (osGen D) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have h0 : algebraMap ℝ ℂ x ∈ spectrum ℂ (osGen D) := (spectrum.algebraMap_mem_iff ℂ).mpr hx
  have hc : ((x : ℝ) : ℂ) ∈ spectrum ℂ (osGen D) := h0
  have h := spec_real (osGen_nonneg D) (osGen_norm_le D) hc
  rw [Complex.ofReal_re] at h
  exact ⟨h.2.1, h.2.2⟩

/-! ## M2. The functional calculus on `[0, 1]`, the positive functional and its measure -/

/-- The functional calculus of `e^{-H}` on the continuous real functions of `[0, 1]`. -/
def energyCalc (D : OSData E) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →⋆ₐ[ℝ] (OSHilbertC D →L[ℂ] OSHilbertC D) :=
  cfcHomSuperset (osGen_isSelfAdjoint D) (osGen_spectrum_subset D)

/-- A real multiple of an operator, applied. -/
lemma real_smul_clm_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (c : ℝ)
    (T : K →L[ℂ] K) (v : K) : (c • T) v = (c : ℂ) • T v := by
  have h : (c • T : K →L[ℂ] K) = (c : ℂ) • T := (Complex.coe_smul c T).symm
  exact congrArg (fun S : K →L[ℂ] K ↦ S v) h

/-- A positive operator has a non-negative expectation in every vector. -/
lemma re_inner_nonneg_of_nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : K →L[ℂ] K} (hT : 0 ≤ T) (v : K) : 0 ≤ (inner ℂ v (T v)).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right v

/-- **THE POSITIVE FUNCTIONAL OF A VECTOR**: `g ↦ Re⟪v, g(A) v⟫` on the continuous functions of
`[0, 1]`. -/
def energyPos (D : OSData E) (v : OSHilbertC D) : C_c(Set.Icc (0 : ℝ) 1, ℝ) →ₚ[ℝ] ℝ where
  toFun g := (inner ℂ v (energyCalc D g.toContinuousMap v)).re
  map_add' g h := by
    have e : (g + h).toContinuousMap = g.toContinuousMap + h.toContinuousMap :=
      ContinuousMap.ext fun _ ↦ rfl
    show (inner ℂ v (energyCalc D (g + h).toContinuousMap v)).re =
      (inner ℂ v (energyCalc D g.toContinuousMap v)).re +
        (inner ℂ v (energyCalc D h.toContinuousMap v)).re
    rw [e, map_add, add_apply, inner_add_right, Complex.add_re]
  map_smul' c g := by
    have e : (c • g).toContinuousMap = c • g.toContinuousMap := ContinuousMap.ext fun _ ↦ rfl
    have h1 : energyCalc D (c • g.toContinuousMap) = c • energyCalc D g.toContinuousMap :=
      map_smul (energyCalc D) c g.toContinuousMap
    have h2 : (c • energyCalc D g.toContinuousMap) v =
        (c : ℂ) • (energyCalc D g.toContinuousMap v) := real_smul_clm_apply c _ v
    show (inner ℂ v (energyCalc D (c • g).toContinuousMap v)).re =
      c * (inner ℂ v (energyCalc D g.toContinuousMap v)).re
    rw [e, h1, h2, inner_smul_right, Complex.re_ofReal_mul]
  monotone' g h hgh := by
    have hle : g.toContinuousMap ≤ h.toContinuousMap :=
      ContinuousMap.le_def.mpr fun x ↦ CompactlySupportedContinuousMap.le_def.mp hgh x
    have h1 : energyCalc D g.toContinuousMap ≤ energyCalc D h.toContinuousMap :=
      OrderHomClass.mono (energyCalc D) hle
    have h2 : (0 : OSHilbertC D →L[ℂ] OSHilbertC D) ≤
        energyCalc D h.toContinuousMap - energyCalc D g.toContinuousMap := sub_nonneg.mpr h1
    have h3 := re_inner_nonneg_of_nonneg h2 v
    rw [sub_apply, inner_sub_right, Complex.sub_re] at h3
    show (inner ℂ v (energyCalc D g.toContinuousMap v)).re ≤
      (inner ℂ v (energyCalc D h.toContinuousMap v)).re
    linarith

/-- **M2: THE ENERGY MEASURE OF A VECTOR**, a measure on the interval `[0, 1]` of `λ = e^{-E}`. -/
def energyMeasure (D : OSData E) (v : OSHilbertC D) : Measure (Set.Icc (0 : ℝ) 1) :=
  RealRMK.rieszMeasure (energyPos D v)

instance (D : OSData E) (v : OSHilbertC D) : IsFiniteMeasure (energyMeasure D v) := by
  unfold energyMeasure
  infer_instance

instance (D : OSData E) (v : OSHilbertC D) : (energyMeasure D v).Regular := by
  unfold energyMeasure
  infer_instance

/-- **M2: THE REPRESENTATION.**  For every continuous `g : [0, 1] → ℝ`, the integral of `g` against
the energy measure of `v` is the expectation of `g(A)` in `v`. -/
theorem integral_energyMeasure (D : OSData E) (v : OSHilbertC D)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∫ x, g x ∂(energyMeasure D v) = (inner ℂ v (energyCalc D g v)).re :=
  RealRMK.integral_rieszMeasure (energyPos D v)
    (CompactlySupportedContinuousMap.continuousMapEquiv g)

/-- **M2: THE TOTAL MASS OF THE ENERGY MEASURE OF `v` IS `‖v‖²`.** -/
theorem energyMeasure_real_univ (D : OSData E) (v : OSHilbertC D) :
    (energyMeasure D v).real Set.univ = ‖v‖ ^ 2 := by
  have h := integral_energyMeasure D v (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
  rw [map_one] at h
  have h1 : (inner ℂ v ((1 : OSHilbertC D →L[ℂ] OSHilbertC D) v)).re = ‖v‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [h1] at h
  have h2 : ∫ x : Set.Icc (0 : ℝ) 1, (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) x ∂(energyMeasure D v) =
      (energyMeasure D v).real Set.univ := by
    have e : (fun x : Set.Icc (0 : ℝ) 1 ↦ (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) x) =
        fun _ ↦ (1 : ℝ) := rfl
    rw [e, integral_const, smul_eq_mul, mul_one]
  rw [← h2]
  exact h

/-! ## M3. The powers: the two-point function at a Euclidean time -/

/-- The function `λ ↦ λ^t` on `[0, 1]`, for `t ≥ 0`. -/
def powMap (t : ℝ) (ht : 0 ≤ t) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (x : ℝ) ^ t, (Real.continuous_rpow_const ht).comp continuous_subtype_val⟩

lemma powMap_apply (t : ℝ) (ht : 0 ≤ t) (x : Set.Icc (0 : ℝ) 1) :
    powMap t ht x = (x : ℝ) ^ t := rfl

/-- **M3: THE FUNCTIONAL CALCULUS AT `λ^t` IS THE TREE'S `A^t`.** -/
theorem energyCalc_pow (D : OSData E) {t : ℝ} (ht : 0 < t) :
    energyCalc D (powMap t ht.le) = hpow (osGen D) (t : ℂ) := by
  have ha := osGen_isSelfAdjoint D
  have hf : ContinuousOn (fun x : ℝ ↦ x ^ t) (spectrum ℝ (osGen D)) :=
    (Real.continuous_rpow_const ht.le).continuousOn
  have h1 : energyCalc D (powMap t ht.le) = cfc (fun x : ℝ ↦ x ^ t) (osGen D) := by
    rw [cfc_apply (fun x : ℝ ↦ x ^ t) (osGen D) ha hf]
    exact congrArg (cfcHom ha) (ContinuousMap.ext fun x ↦ rfl)
  rw [h1, cfc_real_eq_complex (fun x : ℝ ↦ x ^ t) ha]
  unfold hpow
  refine cfc_congr fun z hz ↦ ?_
  have h := spec_real (osGen_nonneg D) (osGen_norm_le D) hz
  show ((z.re ^ t : ℝ) : ℂ) = powFn (t : ℂ) z
  unfold powFn
  exact Complex.ofReal_cpow h.2.1 t

/-- **M3: THE INTEGRAL OF `λ^t` IS THE EXPECTATION OF `A^t`.** -/
theorem integral_pow_energyMeasure (D : OSData E) (v : OSHilbertC D) {t : ℝ} (ht : 0 < t) :
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ t ∂(energyMeasure D v) =
      (inner ℂ v (hpow (osGen D) (t : ℂ) v)).re := by
  have h := integral_energyMeasure D v (powMap t ht.le)
  rw [energyCalc_pow D ht] at h
  exact h

/-- **M3, ON A REAL VECTOR**: the integral of `λ^t` is the matrix element of the transfer operator
at the time `t`. -/
theorem integral_pow_energyMeasure_real (D : OSData E) (ψ : OSHilbert D) {t : ℝ} (ht : 0 < t) :
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ t ∂(energyMeasure D (Cx.ofReal ψ)) =
      inner ℝ ψ (osSemigroup D t ψ) := by
  rw [integral_pow_energyMeasure D _ ht, hpow_osGen_ofReal D ht, Cx.map_ofReal, Cx.inner_ofReal,
    Complex.ofReal_re]

/-- **M3, ON A COMBINATION OF THE DATUM**: the two-point function at the Euclidean time `t > 0` is
the Laplace transform of the energy measure. -/
theorem integral_pow_energyMeasure_embed (D : OSData E) (x : E) {t : ℝ} (ht : 0 < t) :
    ∫ l : Set.Icc (0 : ℝ) 1, (l : ℝ) ^ t ∂(energyMeasure D (Cx.ofReal (osEmbed D x))) =
      D.S x (D.shift t x) := by
  rw [integral_pow_energyMeasure_real D _ ht, osSemigroup_embed D ht.le, osEmbed_inner]

/-! ## M4. The gap is a hole in the support -/

/-- **MARKOV AT A POWER**: for a finite measure on `[0, 1]`, `r > 0` and `s > 0`,
`r^s · μ{λ ≥ r} ≤ ∫ λ^s dμ`. -/
lemma rpow_mul_measureReal_ge_le_integral {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 < r) {s : ℝ} (hs : 0 < s) :
    r ^ s * μ.real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} ≤
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ s ∂μ := by
  have hc : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ s) :=
    (Real.continuous_rpow_const hs.le).comp continuous_subtype_val
  have hint : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ s) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ᵐ[μ] fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ s :=
    Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg x.2.1 _
  have hmarkov : r ^ s * μ.real {x : Set.Icc (0 : ℝ) 1 | r ^ s ≤ (x : ℝ) ^ s} ≤
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ s ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hnn hint (r ^ s)
  have hsub : {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} ⊆
      {x : Set.Icc (0 : ℝ) 1 | r ^ s ≤ (x : ℝ) ^ s} :=
    fun x hx ↦ Real.rpow_le_rpow hr0.le hx hs.le
  have hmono : μ.real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} ≤
      μ.real {x : Set.Icc (0 : ℝ) 1 | r ^ s ≤ (x : ℝ) ^ s} := measureReal_mono hsub
  exact (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hr0 _).le).trans hmarkov

/-- For `r > e^{-Δ}`, the measure of a vector orthogonal to the vacuum gives no mass to
`λ ≥ r`. -/
theorem energyMeasure_ge_eq_zero (D : OSData E) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ) (ψ : OSHilbert D)
    (hψ : inner ℝ (osVacuum D) ψ = 0) {r : ℝ} (hr : Real.exp (-Δ) < r) :
    energyMeasure D (Cx.ofReal ψ) {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} = 0 := by
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr
  have hq0 : 0 ≤ Real.exp (-Δ) / r := div_nonneg (Real.exp_pos _).le hr0.le
  have hq1 : Real.exp (-Δ) / r < 1 := (div_lt_one hr0).mpr hr
  -- the bound at every positive integer time
  have hbound : ∀ n : ℕ,
      (energyMeasure D (Cx.ofReal ψ)).real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} ≤
        (Real.exp (-Δ) / r) ^ (n + 1) * ‖ψ‖ ^ 2 := by
    intro n
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h1 := rpow_mul_measureReal_ge_le_integral (μ := energyMeasure D (Cx.ofReal ψ)) hr0 hn
    rw [integral_pow_energyMeasure_real D ψ hn] at h1
    have hg := (hgap.2.1 hn.le ψ hψ).2
    have hkey := h1.trans hg
    have hexp : Real.exp (-Δ * ((n + 1 : ℕ) : ℝ)) = Real.exp (-Δ) ^ (n + 1) := by
      rw [mul_comm, Real.exp_nat_mul]
    have hrpow : r ^ (((n + 1 : ℕ) : ℝ)) = r ^ (n + 1) := Real.rpow_natCast r (n + 1)
    rw [hexp, hrpow] at hkey
    have hrn' : (0 : ℝ) < r ^ (n + 1) := pow_pos hr0 _
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hrn', mul_comm]
    exact hkey
  -- the limit
  have hlim : Tendsto (fun n : ℕ ↦ (Real.exp (-Δ) / r) ^ (n + 1) * ‖ψ‖ ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h2 := (tendsto_add_atTop_iff_nat 1).mpr h1
    have h3 := h2.mul_const (‖ψ‖ ^ 2)
    rw [zero_mul] at h3
    exact h3
  have hle : (energyMeasure D (Cx.ofReal ψ)).real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} ≤ 0 :=
    ge_of_tendsto' hlim hbound
  have hzero : (energyMeasure D (Cx.ofReal ψ)).real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} = 0 :=
    le_antisymm hle measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero

/-- **M4: WITH THE GAP `Δ`, THE ENERGY MEASURE OF A VECTOR ORTHOGONAL TO THE VACUUM GIVES NO MASS TO
`λ > e^{-Δ}`**: no energy below `Δ`. -/
theorem energyMeasure_gap (D : OSData E) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ) (ψ : OSHilbert D)
    (hψ : inner ℝ (osVacuum D) ψ = 0) :
    energyMeasure D (Cx.ofReal ψ) {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} = 0 := by
  have hcover : {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} ⊆
      ⋃ k : ℕ, {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) + 1 / ((k : ℝ) + 1) ≤ (x : ℝ)} := by
    intro x hx
    have hpos : 0 < (x : ℝ) - Real.exp (-Δ) := sub_pos.mpr hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨k, by
      show Real.exp (-Δ) + 1 / ((k : ℝ) + 1) ≤ (x : ℝ)
      linarith⟩
  refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  refine energyMeasure_ge_eq_zero D hgap ψ hψ ?_
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-! ## A measure with the first two moments of a point mass is that point mass -/

/-- **TWO MOMENTS DECIDE A POINT MASS**: a finite measure on `[0, 1]` with `∫ λ = c·m` and
`∫ λ² = c²·m`, `m` its total mass, sits at `λ = c`. -/
lemma ae_eq_const_of_moments {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] {c : ℝ}
    (h1 : ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂μ = c * μ.real Set.univ)
    (h2 : ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ 2 ∂μ = c ^ 2 * μ.real Set.univ) :
    ∀ᵐ x : Set.Icc (0 : ℝ) 1 ∂μ, (x : ℝ) = c := by
  have hcx : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) := continuous_subtype_val
  have hix : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) μ :=
    hcx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hix2 : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ 2) μ :=
    (hcx.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hixc : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (2 * c) * (x : ℝ)) μ := hix.const_mul _
  have hi1 : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ 2 - (2 * c) * (x : ℝ)) μ :=
    hix2.sub hixc
  have hsq : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) - c) ^ 2) μ :=
    ((hcx.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : (fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) - c) ^ 2) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) ^ 2 - (2 * c) * (x : ℝ)) + c ^ 2 := by
    funext x
    ring
  have ea : ∫ x : Set.Icc (0 : ℝ) 1, (((x : ℝ) ^ 2 - (2 * c) * (x : ℝ)) + c ^ 2) ∂μ =
      (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ 2 ∂μ -
        (2 * c) * ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂μ) + μ.real Set.univ * c ^ 2 := by
    rw [integral_add hi1 (integrable_const _), integral_sub hix2 hixc, integral_const_mul,
      integral_const, smul_eq_mul]
  have h0 : ∫ x : Set.Icc (0 : ℝ) 1, ((x : ℝ) - c) ^ 2 ∂μ = 0 := by
    rw [e, ea, h1, h2]
    ring
  have hnn : 0 ≤ᵐ[μ] fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) - c) ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ sq_nonneg _
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hsq).mp h0
  filter_upwards [hae] with x hx
  have hx' : ((x : ℝ) - c) ^ 2 = 0 := hx
  have hx'' : (x : ℝ) - c = 0 := (pow_eq_zero_iff (two_ne_zero)).mp hx'
  linarith


/-! ## 41.2. Corrections: complex vectors, and no mass at zero -/

/-- If the moments at the integer times decay at the rate `Δ`, there is no mass at `λ ≥ r` for
`r > e^{-Δ}`. -/
lemma measure_ge_eq_zero_of_moment_decay {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ]
    {Δ C : ℝ}
    (hmom : ∀ n : ℕ, ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ (((n + 1 : ℕ) : ℝ)) ∂μ ≤
      Real.exp (-Δ * ((n + 1 : ℕ) : ℝ)) * C)
    {r : ℝ} (hr : Real.exp (-Δ) < r) :
    μ {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} = 0 := by
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr
  have hq0 : 0 ≤ Real.exp (-Δ) / r := div_nonneg (Real.exp_pos _).le hr0.le
  have hq1 : Real.exp (-Δ) / r < 1 := (div_lt_one hr0).mpr hr
  have hbound : ∀ n : ℕ, μ.real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} ≤
      (Real.exp (-Δ) / r) ^ (n + 1) * C := by
    intro n
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h1 := rpow_mul_measureReal_ge_le_integral (μ := μ) hr0 hn
    have hkey := h1.trans (hmom n)
    have hexp : Real.exp (-Δ * ((n + 1 : ℕ) : ℝ)) = Real.exp (-Δ) ^ (n + 1) := by
      rw [mul_comm, Real.exp_nat_mul]
    have hrpow : r ^ (((n + 1 : ℕ) : ℝ)) = r ^ (n + 1) := Real.rpow_natCast r (n + 1)
    rw [hexp, hrpow] at hkey
    have hrn' : (0 : ℝ) < r ^ (n + 1) := pow_pos hr0 _
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hrn', mul_comm]
    exact hkey
  have hlim : Tendsto (fun n : ℕ ↦ (Real.exp (-Δ) / r) ^ (n + 1) * C) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h2 := (tendsto_add_atTop_iff_nat 1).mpr h1
    have h3 := h2.mul_const C
    rw [zero_mul] at h3
    exact h3
  have hle : μ.real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} ≤ 0 := ge_of_tendsto' hlim hbound
  have hzero : μ.real {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} = 0 :=
    le_antisymm hle measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero

/-- No mass at `λ ≥ r` for every `r > c` is no mass at `λ > c`. -/
lemma measure_gt_eq_zero_of_ge {μ : Measure (Set.Icc (0 : ℝ) 1)} {c : ℝ}
    (h : ∀ r : ℝ, c < r → μ {x : Set.Icc (0 : ℝ) 1 | r ≤ (x : ℝ)} = 0) :
    μ {x : Set.Icc (0 : ℝ) 1 | c < (x : ℝ)} = 0 := by
  have hcover : {x : Set.Icc (0 : ℝ) 1 | c < (x : ℝ)} ⊆
      ⋃ k : ℕ, {x : Set.Icc (0 : ℝ) 1 | c + 1 / ((k : ℝ) + 1) ≤ (x : ℝ)} := by
    intro x hx
    have hpos : 0 < (x : ℝ) - c := sub_pos.mpr hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨k, by
      show c + 1 / ((k : ℝ) + 1) ≤ (x : ℝ)
      linarith⟩
  refine measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_)
  refine h _ ?_
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- **C1 (page 41.2): M4 FOR EVERY COMPLEX VECTOR ORTHOGONAL TO THE VACUUM.**  With the gap `Δ`, the
energy measure of a vector of the complexified space orthogonal to the vacuum gives no mass to
`λ > e^{-Δ}`. -/
theorem energyMeasure_gap_complex (D : OSData E) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ) (v : OSHilbertC D)
    (hv : inner ℂ (osVacuumC D) v = 0) :
    energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} = 0 := by
  refine measure_gt_eq_zero_of_ge fun r hr ↦ ?_
  refine measure_ge_eq_zero_of_moment_decay (Δ := Δ) (C := ‖v‖ ^ 2) (fun n ↦ ?_) hr
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [integral_pow_energyMeasure D v hn]
  have hz : 0 < ((((n + 1 : ℕ) : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact hn
  have hev : hpow (osGen D) ((((n + 1 : ℕ) : ℝ) : ℂ)) = osEvolve D ((((n + 1 : ℕ) : ℝ) : ℂ)) :=
    (evo_of_pos hz).symm
  have hnorm := norm_osEvolve_apply_le_of_gap D
    (fun {t} ht ψ hψ ↦ (hgap.2.1 ht ψ hψ).1) hv hz
  rw [Complex.ofReal_re] at hnorm
  rw [hev]
  calc (inner ℂ v (osEvolve D ((((n + 1 : ℕ) : ℝ) : ℂ)) v)).re
      ≤ ‖inner ℂ v (osEvolve D ((((n + 1 : ℕ) : ℝ) : ℂ)) v)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖osEvolve D ((((n + 1 : ℕ) : ℝ) : ℂ)) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (Real.exp (-Δ * ((n + 1 : ℕ) : ℝ)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = Real.exp (-Δ * ((n + 1 : ℕ) : ℝ)) * ‖v‖ ^ 2 := by ring

/-- **C2 (page 41.2): UNDER THE CONTINUITY OF THE DATUM AT THE TIME `0`, THE ENERGY MEASURE OF EVERY
VECTOR HAS NO MASS AT `λ = 0`.** -/
theorem energyMeasure_zero_eq_zero (D : OSData E)
    (hcont : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    (v : OSHilbertC D) :
    energyMeasure D v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0 := by
  have hmeas : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} :=
    measurable_subtype_coe (measurableSet_singleton (0 : ℝ))
  -- the moments are at most the mass off zero
  have hle : ∀ t : ℝ, 0 < t →
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ t ∂(energyMeasure D v) ≤
        (energyMeasure D v).real Set.univ -
          (energyMeasure D v).real {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} := by
    intro t ht
    have hc : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ t) :=
      (Real.continuous_rpow_const ht.le).comp continuous_subtype_val
    have hint : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ t) (energyMeasure D v) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hind : Integrable
        (({x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0}ᶜ).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ))
        (energyMeasure D v) :=
      (integrable_const (1 : ℝ)).indicator hmeas.compl
    have hpt : (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ t) ≤
        ({x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0}ᶜ).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) := by
      intro x
      by_cases hx : (x : ℝ) = 0
      · have h0 : (x : ℝ) ^ t = 0 := by
          rw [hx]
          exact Real.zero_rpow ht.ne'
        have hmem : x ∉ ({x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0}ᶜ) := fun h ↦ h hx
        show (x : ℝ) ^ t ≤
          ({x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0}ᶜ).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) x
        rw [h0, Set.indicator_of_notMem hmem]
      · have hmem : x ∈ ({x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0}ᶜ) := hx
        show (x : ℝ) ^ t ≤
          ({x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0}ᶜ).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) x
        rw [Set.indicator_of_mem hmem]
        exact Real.rpow_le_one x.2.1 x.2.2 ht.le
    have h1 := integral_mono hint hind hpt
    rw [integral_indicator_one hmeas.compl, measureReal_compl hmeas] at h1
    exact h1
  -- the moments tend to the total mass
  have hlim : Tendsto
      (fun t : ℝ ↦ ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ t ∂(energyMeasure D v))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖v‖ ^ 2)) := by
    have h1 := tendsto_cx_map_osSemigroup_zero D hcont v
    have hcts : Continuous (fun w : OSHilbertC D ↦ (inner ℂ v w).re) :=
      Complex.continuous_re.comp (continuous_const.inner continuous_id)
    have h2 : Tendsto (fun ε : ℝ ↦ (inner ℂ v (Cx.map (osSemigroup D ε) v)).re) (𝓝[>] (0 : ℝ))
        (𝓝 ((inner ℂ v v).re)) := (hcts.tendsto v).comp h1
    have e : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [integral_pow_energyMeasure D v ht, hpow_osGen_ofReal D ht]
  have hfin : ‖v‖ ^ 2 ≤ (energyMeasure D v).real Set.univ -
      (energyMeasure D v).real {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} :=
    le_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hle t ht)
  rw [energyMeasure_real_univ D v] at hfin
  have hzero : (energyMeasure D v).real {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0 :=
    le_antisymm (by linarith) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero

end General

/-! ## The two controls -/

/-- **N‴: THE FAIR SIGN HAS ALL ITS ENERGY AT ZERO**: the integral of `λ^t` is the squared norm at
every time. -/
theorem coin_integral_pow (ψ : OSHilbert (osDataOfOffDiag coin_osHyp)) {t : ℝ} (ht : 0 < t) :
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ t
        ∂(energyMeasure (osDataOfOffDiag coin_osHyp) (Cx.ofReal ψ)) = ‖ψ‖ ^ 2 := by
  rw [integral_pow_energyMeasure_real _ ψ ht, coin_semigroup_eq_self ht.le ψ,
    real_inner_self_eq_norm_sq]

/-- **Y‴: THE FLIPPING SIGN HAS ALL THE ENERGY OF A VECTOR ORTHOGONAL TO THE VACUUM AT `Δ`**: the
integral of `λ^t` is `e^{-Δt}` times the squared norm. -/
theorem tele_integral_pow (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0) {t : ℝ} (ht : 0 < t) :
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ t
        ∂(energyMeasure (osDataOfOffDiag (tele_osHyp Δ hΔ)) (Cx.ofReal ψ)) =
      Real.exp (-Δ * t) * ‖ψ‖ ^ 2 := by
  rw [integral_pow_energyMeasure_real _ ψ ht, tele_semigroup_perp Δ hΔ ht.le ψ hψ,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- **N‴, AS A STATEMENT ABOUT THE MEASURE: THE ENERGY MEASURE OF THE FAIR SIGN SITS AT `λ = 1`**,
the energy `0`, for every vector. -/
theorem coin_energy_ae (ψ : OSHilbert (osDataOfOffDiag coin_osHyp)) :
    ∀ᵐ x : Set.Icc (0 : ℝ) 1 ∂(energyMeasure (osDataOfOffDiag coin_osHyp) (Cx.ofReal ψ)),
      (x : ℝ) = 1 := by
  have hm := energyMeasure_real_univ (osDataOfOffDiag coin_osHyp) (Cx.ofReal ψ)
  rw [Cx.norm_ofReal] at hm
  have h1 := coin_integral_pow ψ (t := 1) one_pos
  have h2 := coin_integral_pow ψ (t := 2) two_pos
  simp only [Real.rpow_one] at h1
  simp only [Real.rpow_two] at h2
  refine ae_eq_const_of_moments (c := 1) ?_ ?_
  · rw [h1, hm, one_mul]
  · rw [h2, hm, one_pow, one_mul]

/-- **Y‴, AS A STATEMENT ABOUT THE MEASURE: FOR THE FLIPPING SIGN THE ENERGY MEASURE OF A VECTOR
ORTHOGONAL TO THE VACUUM SITS AT `λ = e^{-Δ}`**, the energy `Δ`: the edge of the hole of M4 is
attained. -/
theorem tele_energy_ae (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0) :
    ∀ᵐ x : Set.Icc (0 : ℝ) 1 ∂(energyMeasure (osDataOfOffDiag (tele_osHyp Δ hΔ)) (Cx.ofReal ψ)),
      (x : ℝ) = Real.exp (-Δ) := by
  have hm := energyMeasure_real_univ (osDataOfOffDiag (tele_osHyp Δ hΔ)) (Cx.ofReal ψ)
  rw [Cx.norm_ofReal] at hm
  have h1 := tele_integral_pow Δ hΔ ψ hψ (t := 1) one_pos
  have h2 := tele_integral_pow Δ hΔ ψ hψ (t := 2) two_pos
  simp only [Real.rpow_one, mul_one] at h1
  simp only [Real.rpow_two] at h2
  have e : Real.exp (-Δ * 2) = Real.exp (-Δ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ae_eq_const_of_moments (c := Real.exp (-Δ)) ?_ ?_
  · rw [h1, hm]
  · rw [h2, hm, e]

/-- **C4 (page 41.2): THE EDGE OF THE HOLE IS ATTAINED BY A VECTOR THAT IS NOT ZERO.**  For the
flipping sign at `Δ > 0` there is a vector orthogonal to the vacuum, not `0`, whose energy measure
has the mass `‖ψ‖² > 0` and sits at `λ = e^{-Δ}`. -/
theorem tele_energy_witness (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ.le)),
      inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) ψ = 0 ∧ ψ ≠ 0 ∧
      (energyMeasure (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) (Cx.ofReal ψ)).real Set.univ =
        ‖ψ‖ ^ 2 ∧
      0 < ‖ψ‖ ^ 2 ∧
      ∀ᵐ x : Set.Icc (0 : ℝ) 1
          ∂(energyMeasure (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) (Cx.ofReal ψ)),
        (x : ℝ) = Real.exp (-Δ) := by
  obtain ⟨ψ, hperp, hne⟩ := tele_excited Δ hΔ.le
  refine ⟨ψ, hperp, hne, ?_, pow_pos (norm_pos_iff.mpr hne) 2, tele_energy_ae Δ hΔ.le ψ hperp⟩
  rw [energyMeasure_real_univ, Cx.norm_ofReal]

/-! ## M5. On the hypotheses of A3 -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **M5 (page section 41): THE ENERGY MEASURES OF A3'S LIMIT.**  On the hypotheses of A3 and
nothing more, on A3's one subsequence: every two-point function of the datum of the limit at a
Euclidean time `t > 0` is the integral of `λ^t` against a finite measure on `[0, 1]`, and the
measure of a vector orthogonal to the vacuum gives no mass to `λ > e^{-Δ}`.  None of the three
hypotheses on the lattice is proved. -/
theorem carrier_cube_energyMeasure_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          (∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 < t →
            ∫ l : Set.Icc (0 : ℝ) 1, (l : ℝ) ^ t
                ∂(energyMeasure (osDataOfOffDiag hS)
                  (Cx.ofReal (osEmbed (osDataOfOffDiag hS) x))) =
              form S x (shiftLin t x)) ∧
          ∀ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 →
            energyMeasure (osDataOfOffDiag hS) (Cx.ofReal ψ)
              {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} = 0 := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD,
    fun x {t} ht ↦ integral_pow_energyMeasure_embed (osDataOfOffDiag hS) x ht,
    fun ψ hψ0 ↦ energyMeasure_gap (osDataOfOffDiag hS) hgapD ψ hψ0⟩

/-- **C3 (page 41.2): M5 WITH ITS WITNESS.**  On the hypotheses of A3 and nothing more, on A3's one
subsequence: the energy measure of EVERY complex vector orthogonal to the vacuum gives no mass to
`λ > e^{-Δ}`; the energy measure of every vector gives no mass to `λ = 0`; and there is a vector
orthogonal to the vacuum whose measure has the mass `‖ψ‖² > 0`, so the statement is not empty.
None of the three hypotheses on the lattice is proved. -/
theorem carrier_cube_energyWitness_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          (∀ v : OSHilbertC (osDataOfOffDiag hS),
            inner ℂ (osVacuumC (osDataOfOffDiag hS)) v = 0 →
            energyMeasure (osDataOfOffDiag hS) v
              {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} = 0) ∧
          (∀ v : OSHilbertC (osDataOfOffDiag hS),
            energyMeasure (osDataOfOffDiag hS) v
              {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0) ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 ∧
            (energyMeasure (osDataOfOffDiag hS) (Cx.ofReal ψ)).real Set.univ = ‖ψ‖ ^ 2 ∧
            0 < ‖ψ‖ ^ 2 ∧
            energyMeasure (osDataOfOffDiag hS) (Cx.ofReal ψ)
              {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} = 0 ∧
            energyMeasure (osDataOfOffDiag hS) (Cx.ofReal ψ)
              {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0 := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, ψ, hperp, hne⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  refine ⟨ν, hν, S, hconv, hEuc, hS, hgapD,
    fun v hv ↦ energyMeasure_gap_complex (osDataOfOffDiag hS) hgapD v hv,
    fun v ↦ energyMeasure_zero_eq_zero (osDataOfOffDiag hS) (offDiag_hcont hS) v,
    ψ, hperp, hne, ?_, pow_pos (norm_pos_iff.mpr hne) 2,
    energyMeasure_gap (osDataOfOffDiag hS) hgapD ψ hperp,
    energyMeasure_zero_eq_zero (osDataOfOffDiag hS) (offDiag_hcont hS) (Cx.ofReal ψ)⟩
  rw [energyMeasure_real_univ, Cx.norm_ofReal]

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.osGen_spectrum_subset
#print axioms Aperanton.OffDiagOSDatum.integral_energyMeasure
#print axioms Aperanton.OffDiagOSDatum.energyMeasure_real_univ
#print axioms Aperanton.OffDiagOSDatum.ae_eq_const_of_moments
#print axioms Aperanton.OffDiagOSDatum.coin_energy_ae
#print axioms Aperanton.OffDiagOSDatum.tele_energy_ae
#print axioms Aperanton.OffDiagOSDatum.energyCalc_pow
#print axioms Aperanton.OffDiagOSDatum.integral_pow_energyMeasure
#print axioms Aperanton.OffDiagOSDatum.integral_pow_energyMeasure_real
#print axioms Aperanton.OffDiagOSDatum.integral_pow_energyMeasure_embed
#print axioms Aperanton.OffDiagOSDatum.energyMeasure_ge_eq_zero
#print axioms Aperanton.OffDiagOSDatum.energyMeasure_gap
#print axioms Aperanton.OffDiagOSDatum.coin_integral_pow
#print axioms Aperanton.OffDiagOSDatum.tele_integral_pow
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_energyMeasure_ball
#print axioms Aperanton.OffDiagOSDatum.energyMeasure_gap_complex
#print axioms Aperanton.OffDiagOSDatum.energyMeasure_zero_eq_zero
#print axioms Aperanton.OffDiagOSDatum.tele_energy_witness
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_energyWitness_ball
