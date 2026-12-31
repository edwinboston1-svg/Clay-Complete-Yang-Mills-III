/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.PlaquetteFourthCumulant4D

/-!
# All-Arity Vladimirov–Paley–Wiener Spectrum Condition (`VSC1`–`VSC4`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 34 (pre-code stake committed at `d480943409`, rows `VSC1`–`VSC4`).

## Main Results
- **`VSC1` (`hasBoundedImTubePolyBound_of_hasTubePolyBound`,
  `boundedImBoundaryWightman_eq_tubeBoundaryWightman`):** Every global `HasTubePolyBound m T`
  implies `HasBoundedImTubePolyBound m T`, and `boundedImBoundaryWightman` coincides identically
  with `tubeBoundaryWightman` as tempered distributions.
- **`VSC2` (`toEucN`, `stepShiftVec`, `stepDerivCLM`,
  `tubeBoundaryWightman_eq_zero_of_rampFourier_offCone`,
  `tubeBoundaryWightman_eq_zero_of_gapFourier_offCone`):** Proves the unconditional all-arity
  (`∀ m ≥ 1`) Vladimirov–Paley–Wiener forward-cone spectrum condition (`W1`) directly from
  `HasTubePolyBound m` in both total-ramp (`rampShiftVec m η`) and individual-gap
  (`stepShiftVec m j₀ η`, corresponding to `-⟨p_{j₀+1}^{phys}, η⟩_M`) forms, showing exact
  closed forward light-cone Fourier support in every gap `j₀ : Fin m`.
- **`VSC3` (`exp_neg_I_violates_spectrum_condition_foil`):** Sharp two-sided counterexample
  proving `T_exp(ζ) = exp(-i ζ₀⁰)` satisfies `DifferentiableOn` and `HasBoundedImTubePolyBound 1`
  yet pairs to `1 ≠ 0` against an explicit Schwartz function whose Fourier transform is strictly
  supported in the forbidden off-cone half-space
  `{q | 1 / 2 ≤ 2π ⟨q, toEucN 2 (rampShiftVec 1 η)⟩}`.
- **`VSC4` (`su2_haar_ultralocal_spectrum_zero_momentum`):** Genuine 4D `SU(2)` lattice-measure
  realization on `ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)` (`2 ≤ M`) verifying
  `VSC2` for every `m` alongside strictly positive zero-momentum spectral weight at `m = 1, 3`.

## Honest Scope Boundary (Law 51)
Strictly unconditional `W = 0` axiomatic/analytic QFT (Vladimirov–Paley–Wiener spectrum
condition for tempered forward-tube boundary distributions) plus a genuine 4D `β = 0` `SU(2)` Haar
lattice realization. Does NOT prove `(UNB)`, `52.8(2)`, or `CLAY_STATEMENT_4D` (all remain `OPEN`).

## What this file does not prove
* `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
* The spectrum condition is proved for a function on the forward tube that is ASSUMED holomorphic
  (`hT_holo`) and ASSUMED to obey a global polynomial bound (`hT_poly`).
  `tubeBoundaryWightman_eq_zero_of_rampFourier_offCone` and
  `tubeBoundaryWightman_eq_zero_of_gapFourier_offCone` take `hT_holo`, `hT_poly`, `hη`, `hδ`,
  `hsupp`; `boundedImBoundaryWightman_eq_tubeBoundaryWightman` takes `hT_holo`, `hT_poly`, `hη`;
  `hasBoundedImTubePolyBound_of_hasTubePolyBound` takes `hT`.
* That the correlation functions of the lattice theory, or of a limit of it, continue to a
  function with those two properties is proved nowhere in this file.
* `su2_haar_ultralocal_spectrum_zero_momentum` (`hM`) is one instance at coupling zero, where the
  measure is the product of the Haar measures of the links.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Metric Finset
open scoped ComplexConjugate InnerProductSpace FourierTransform NNReal

namespace Aperanton.AllArityVladimirovSpectrumCondition4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.Peristrophe Aperanton.LorentzForwardTube4D
open Aperanton.OSReconstructionAndJost4D Aperanton.OSRealTime
open Aperanton.OSWightmanBoundaryAndLocality4D Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.PlaquetteFourthCumulant4D

noncomputable section

/-! ## Section 1. Equivalence of `boundedImBoundaryWightman` and `tubeBoundaryWightman` (`VSC1`) -/

/-- **`VSC1a` (`hasBoundedImTubePolyBound_of_hasTubePolyBound`):** Global `HasTubePolyBound m T`
    immediately implies `HasBoundedImTubePolyBound m T`. -/
theorem hasBoundedImTubePolyBound_of_hasTubePolyBound {m : ℕ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ} (hT : HasTubePolyBound m T) :
    HasBoundedImTubePolyBound m T := by
  intro _R _hR
  obtain ⟨C, M, p, hC, hbd⟩ := hT
  exact ⟨C, M, p, hC, fun ζ hζ _ ↦ hbd ζ hζ⟩

/-- **`VSC1b` (`boundedImBoundaryWightman_eq_tubeBoundaryWightman`):** Under global
    `HasTubePolyBound m T`, `boundedImBoundaryWightman` equals `tubeBoundaryWightman` identically
    as tempered distributions for every `η ∈ ForwardCone4D`. -/
theorem boundedImBoundaryWightman_eq_tubeBoundaryWightman {m : ℕ}
    (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D) :
    boundedImBoundaryWightman T hT_holo
        (hasBoundedImTubePolyBound_of_hasTubePolyBound hT_poly) η hη =
      tubeBoundaryWightman T hT_holo hT_poly η hη := by
  ext F
  have h1 := tendsto_boundedIm_boundary T hT_holo
    (hasBoundedImTubePolyBound_of_hasTubePolyBound hT_poly) η hη F
  have h2 := tendsto_tubePairing_boundary T hT_holo hT_poly η hη F
  exact tendsto_nhds_unique h1 h2

/-! ## Section 2. All-Arity Vladimirov–Paley–Wiener Spectrum Condition (`VSC2`) -/

/-- Canonical Euclidean identification `SpacetimeN n ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 4)`. -/
def toEucN (n : ℕ) : SpacetimeN n ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 4) :=
  spacetimeToEuclid n

/-- Single-gap step shift vector `stepShiftVec m j₀ η`: equals `η` on slots `k > j₀` and `0` on
    slots `k ≤ j₀`, shifting ONLY the consecutive difference `x_{j₀+1} - x_{j₀}` by `+η`. -/
def stepShiftVec (m : ℕ) (j₀ : Fin m) (η : Spacetime4) : SpacetimeN (m + 1) :=
  fun k μ ↦ if j₀.1 < k.1 then η μ else 0

/-- Directional derivative along `stepShiftVec m j₀ η` on `SchwartzMap (SpacetimeN (m + 1)) ℂ`. -/
def stepDerivCLM (m : ℕ) (j₀ : Fin m) (η : Spacetime4) :
    SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
  (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ (stepShiftVec m j₀ η)).comp
    (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)

/-- Unified nonnegative-weight shift vector covering both `rampShiftVec` (`α ≡ 1`) and
    `stepShiftVec` (`α = δ_{j₀}`). -/
private def weightShiftVec (m : ℕ) (α : Fin m → ℝ) (η : Spacetime4) : SpacetimeN (m + 1) :=
  fun k μ ↦ (∑ j : Fin m, if j.1 < k.1 then α j else 0) * η μ

private def weightDerivCLM (m : ℕ) (α : Fin m → ℝ) (η : Spacetime4) :
    SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
  (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ (weightShiftVec m α η)).comp
    (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)

private lemma weightShiftVec_ones (m : ℕ) (η : Spacetime4) :
    weightShiftVec m (fun _ ↦ 1) η = rampShiftVec m η := by
  ext k μ
  dsimp [weightShiftVec, rampShiftVec]
  congr 1
  have hcard : (Finset.univ.filter fun j : Fin m ↦ j.1 < k.1).card = k.1 := by
    have hbij : Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1) =
        Finset.attachFin (Finset.range k.1) (fun a ha ↦ by
          rw [Finset.mem_range] at ha; omega) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range]
    rw [hbij, Finset.card_attachFin, Finset.card_range]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

private lemma weightShiftVec_single (m : ℕ) (j₀ : Fin m) (η : Spacetime4) :
    weightShiftVec m (fun j ↦ if j = j₀ then 1 else 0) η = stepShiftVec m j₀ η := by
  ext k μ
  dsimp [weightShiftVec, stepShiftVec]
  have hsum : (∑ j : Fin m, if j.1 < k.1 then (if j = j₀ then (1 : ℝ) else 0) else 0) =
      if j₀.1 < k.1 then 1 else 0 := by
    have hpt : ∀ j : Fin m,
        (if j.1 < k.1 then (if j = j₀ then (1 : ℝ) else 0) else 0) =
        if j = j₀ then (if j₀.1 < k.1 then 1 else 0) else 0 := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  split_ifs <;> ring

private lemma weightShiftVec_diff (m : ℕ) (α : Fin m → ℝ) (η : Spacetime4) (s : ℝ)
    (x : SpacetimeN (m + 1)) (j : Fin m) (μ : Fin 4) :
    (x + s • weightShiftVec m α η) j.succ μ - (x + s • weightShiftVec m α η) j.castSucc μ =
      (x j.succ μ - x j.castSucc μ) + s * (α j * η μ) := by
  change (x j.succ μ + s * ((∑ i : Fin m, if i.1 < j.1 + 1 then α i else 0) * η μ)) -
      (x j.castSucc μ + s * ((∑ i : Fin m, if i.1 < j.1 then α i else 0) * η μ)) = _
  have hsub : (∑ i : Fin m, if i.1 < j.1 + 1 then α i else 0) -
      (∑ i : Fin m, if i.1 < j.1 then α i else 0) = α j := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ i : Fin m,
        (if i.1 < j.1 + 1 then α i else 0) - (if i.1 < j.1 then α i else 0) =
        if i = j then α i else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have hiff : i.1 < j.1 + 1 ↔ i.1 < j.1 := by
          have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          omega
        simp [hij, hiff]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linear_combination (s * η μ) * hsub

/-- Weighted tube difference shifting each gap `j` by `i (ε + s α_j) η`. -/
private def minkowskiTubeDiffWeight (m : ℕ) (η : Spacetime4) (ε : ℝ) (α : Fin m → ℝ) (s : ℝ)
    (x : SpacetimeN (m + 1)) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
    Complex.I * (((ε + s * α j) * η μ : ℝ) : ℂ)

private def complexWeightSlice (m : ℕ) (η : Spacetime4) (ε : ℝ) (α : Fin m → ℝ)
    (x : SpacetimeN (m + 1)) (w : ℂ) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ) +
    w * ((α j * η μ : ℝ) : ℂ)

private def tubePairingWeight (m : ℕ) (T : (Fin m → Fin 4 → ℂ) → ℂ) (η : Spacetime4) (ε : ℝ)
    (α : Fin m → ℝ) (s : ℝ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) : ℂ :=
  ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiffWeight m η ε α s x)

private lemma minkowskiTubeDiffWeight_zero (m : ℕ) (η : Spacetime4) (ε : ℝ) (α : Fin m → ℝ)
    (x : SpacetimeN (m + 1)) :
    minkowskiTubeDiffWeight m η ε α 0 x = minkowskiTubeDiff m η ε x := by
  ext j μ
  unfold minkowskiTubeDiffWeight minkowskiTubeDiff
  simp

private lemma complexWeightSlice_I_mul (m : ℕ) (η : Spacetime4) (ε : ℝ) (α : Fin m → ℝ)
    (x : SpacetimeN (m + 1)) (s : ℝ) :
    complexWeightSlice m η ε α x (Complex.I * (s : ℂ)) =
      minkowskiTubeDiffWeight m η ε α s x := by
  ext j μ
  unfold complexWeightSlice minkowskiTubeDiffWeight
  push_cast
  ring

private lemma complexWeightSlice_add_real (m : ℕ) (η : Spacetime4) (ε : ℝ) (α : Fin m → ℝ)
    (x : SpacetimeN (m + 1)) (t s : ℝ) :
    complexWeightSlice m η ε α x ((t : ℂ) + Complex.I * (s : ℂ)) =
      minkowskiTubeDiffWeight m η ε α s (x + t • weightShiftVec m α η) := by
  ext j μ
  unfold complexWeightSlice minkowskiTubeDiffWeight
  rw [weightShiftVec_diff]
  push_cast
  ring

private lemma imVec4_complexWeightSlice (m : ℕ) (η : Spacetime4) (ε : ℝ) (α : Fin m → ℝ)
    (x : SpacetimeN (m + 1)) (w : ℂ) (j : Fin m) :
    imVec4 (complexWeightSlice m η ε α x w j) = (ε + w.im * α j) • η := by
  ext μ
  unfold imVec4 complexWeightSlice
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma imVec4_minkowskiTubeDiffWeight (m : ℕ) (η : Spacetime4) (ε : ℝ) (α : Fin m → ℝ)
    (s : ℝ) (x : SpacetimeN (m + 1)) (j : Fin m) :
    imVec4 (minkowskiTubeDiffWeight m η ε α s x j) = (ε + s * α j) • η := by
  rw [← complexWeightSlice_I_mul, imVec4_complexWeightSlice]
  simp

private lemma coneGap4D_smul_pos {c : ℝ} (hc : 0 ≤ c) (y : Spacetime4) :
    coneGap4D (c • y) = c * coneGap4D y := by
  unfold coneGap4D
  have hsq : (c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 =
      c ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by ring
  change c * y 0 - Real.sqrt ((c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2) =
    c * (y 0 - Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2))
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

private lemma smul_mem_forwardCone4D {c : ℝ} (hc : 0 < c) {η : Spacetime4}
    (hη : η ∈ ForwardCone4D) : c • η ∈ ForwardCone4D := by
  refine ⟨mul_pos hc hη.1, ?_⟩
  unfold minkowskiSq4
  change (c * η 0) ^ 2 - (c * η 1) ^ 2 - (c * η 2) ^ 2 - (c * η 3) ^ 2 > 0
  have heq : (c * η 0) ^ 2 - (c * η 1) ^ 2 - (c * η 2) ^ 2 - (c * η 3) ^ 2 =
      c ^ 2 * minkowskiSq4 η := by unfold minkowskiSq4; ring
  rw [heq]
  exact mul_pos (sq_pos_of_pos hc) hη.2

private lemma integrable_one_add_norm_spacetimeN_vsc (n : ℕ) :
    Integrable (fun x : SpacetimeN n ↦ (1 + ‖x‖) ^ (-((4 * n + 1 : ℕ) : ℝ)))
      (volume : Measure (SpacetimeN n)) := by
  refine integrable_one_add_norm ?_
  have hfr : Module.finrank ℝ (SpacetimeN n) = 4 * n := by
    simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]
    ring
  rw [hfr]
  push_cast
  linarith

private lemma norm_schwartz_mul_one_add_pow_le_vsc {n : ℕ} (k : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    (1 + ‖x‖) ^ k * ‖F x‖ ≤
      (2 : ℝ) ^ k * (Finset.Iic ((k, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) F := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl F x
  rwa [norm_iteratedFDeriv_zero] at h

private lemma finset_prod_le_prod_nn_vsc {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma aestronglyMeasurable_deriv_slice_vsc {m : ℕ}
    {f : ℝ → SpacetimeN (m + 1) → ℂ} {f' : SpacetimeN (m + 1) → ℂ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hcont : ∀ t, |t - t₀| < δ → Continuous (f t))
    (hd : ∀ x, HasDerivAt (fun t ↦ f t x) (f' x) t₀) :
    AEStronglyMeasurable f' (volume : Measure (SpacetimeN (m + 1))) := by
  let seq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos hδ (by positivity)
  have hseq_lt : ∀ n, seq n < δ := fun n ↦ by
    dsimp [seq]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ ((seq n : ℝ) : ℂ)⁻¹ * (f (t₀ + seq n) x - f t₀ x))
      (volume : Measure (SpacetimeN (m + 1))) := fun n ↦ by
    have hc1 : Continuous (f (t₀ + seq n)) := hcont (t₀ + seq n) (by
      rw [add_sub_cancel_left, abs_of_pos (hseq_pos n)]; exact hseq_lt n)
    have hc0 : Continuous (f t₀) := hcont t₀ (by simpa using hδ)
    exact (continuous_const.mul (hc1.sub hc0)).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd x)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hseq_tend.const_add t₀)
      (Filter.Eventually.of_forall fun n ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [hseq_pos n])))
  refine hslope.congr fun n ↦ ?_
  dsimp [slope, Function.comp_apply, Complex.real_smul, vsub_eq_sub]
  rw [add_sub_cancel_left, Complex.ofReal_inv]

/-- Global polynomial-in-`(1 + s)` bound on `T (complexWeightSlice ...)` for `w.im ≥ -ε / (2 A)`. -/
private lemma norm_T_complexWeightSlice_le {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    {C : ℝ} {M p : ℕ} (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m,
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε)
    {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) (x : SpacetimeN (m + 1)) {w : ℂ}
    (hw_im : -(ε / (2 * (1 + ∑ j : Fin m, α j))) ≤ w.im) :
    let A_max : ℝ := 1 + ∑ j : Fin m, α j
    ‖T (complexWeightSlice m η ε α x w)‖ ≤
      C * (2 + (ε + ‖w‖ * A_max) * ‖η‖) ^ (m * M) *
        ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by
  intro A_max
  have hA_pos : 0 < A_max := by
    have : 0 ≤ ∑ j : Fin m, α j := Finset.sum_nonneg fun j _ ↦ hα j
    dsimp [A_max]; linarith
  have hα_le : ∀ j : Fin m, α j ≤ A_max := fun j ↦ by
    have := Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ j)
    dsimp [A_max]; linarith
  have hcoeff_ge : ∀ j : Fin m, ε / 2 ≤ ε + w.im * α j := fun j ↦ by
    by_cases hwi : 0 ≤ w.im
    · nlinarith [hα j]
    · have h1 : -(ε / (2 * A_max)) * α j ≤ w.im * α j :=
        mul_le_mul_of_nonneg_right hw_im (hα j)
      have h2 : (ε / (2 * A_max)) * α j ≤ ε / 2 := by
        calc (ε / (2 * A_max)) * α j ≤ (ε / (2 * A_max)) * A_max :=
              mul_le_mul_of_nonneg_left (hα_le j) (by positivity)
          _ = ε / 2 := by field_simp [hA_pos.ne']
      linarith
  have hmem : complexWeightSlice m η ε α x w ∈ ForwardTubeSet m := fun j ↦ by
    rw [imVec4_complexWeightSlice]
    exact smul_mem_forwardCone4D (by linarith [hcoeff_ge j]) hη
  have h0 := hB _ hmem
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hprod_gap : (∏ j : Fin m,
      (coneGap4D (imVec4 (complexWeightSlice m η ε α x w j))) ^ (-(p : ℤ))) ≤
      ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) := by
    have hpt : ∀ j : Fin m,
        (coneGap4D (imVec4 (complexWeightSlice m η ε α x w j))) ^ (-(p : ℤ)) ≤
          ((ε / 2) * coneGap4D η) ^ (-(p : ℤ)) := fun j ↦ by
      have hc0 : 0 < ε + w.im * α j := by linarith [hcoeff_ge j]
      rw [imVec4_complexWeightSlice, coneGap4D_smul_pos hc0.le, _root_.zpow_neg, zpow_natCast,
        _root_.zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos (by positivity) p)
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (hcoeff_ge j) hgap_pos.le) p)
    calc (∏ j : Fin m, (coneGap4D (imVec4 (complexWeightSlice m η ε α x w j))) ^ (-(p : ℤ)))
        ≤ ∏ _j : Fin m, ((ε / 2) * coneGap4D η) ^ (-(p : ℤ)) :=
          finset_prod_le_prod_nn_vsc
            (fun j _ ↦ by
              have hc0 : 0 < ε + w.im * α j := by linarith [hcoeff_ge j]
              rw [imVec4_complexWeightSlice, coneGap4D_smul_pos hc0.le]; positivity)
            (fun j _ ↦ hpt j)
      _ = ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
          congr 1; ring
  have hslot : ∀ j : Fin m, 1 + ‖complexWeightSlice m η ε α x w j‖ ≤
      (2 + (ε + ‖w‖ * A_max) * ‖η‖) * (1 + ‖x‖) := fun j ↦ by
    have hnorm_j : ‖complexWeightSlice m η ε α x w j‖ ≤
        2 * ‖x‖ + (ε + ‖w‖ * A_max) * ‖η‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ ↦ ?_
      change ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ) +
        w * ((α j * η μ : ℝ) : ℂ)‖ ≤ _
      have hx1 : |x j.succ μ| ≤ ‖x‖ :=
        (norm_le_pi_norm (x j.succ) μ).trans (norm_le_pi_norm x j.succ)
      have hx2 : |x j.castSucc μ| ≤ ‖x‖ :=
        (norm_le_pi_norm (x j.castSucc) μ).trans (norm_le_pi_norm x j.castSucc)
      have hημ : |η μ| ≤ ‖η‖ := norm_le_pi_norm η μ
      have h1 : ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ ≤ 2 * ‖x‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith)
      have h2 : ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ ≤ ε * ‖η‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left hημ hε.le
      have h3 : ‖w * ((α j * η μ : ℝ) : ℂ)‖ ≤ ‖w‖ * A_max * ‖η‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hα j)]
        calc ‖w‖ * (α j * |η μ|) ≤ ‖w‖ * (A_max * ‖η‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hα_le j) hημ (abs_nonneg _) hA_pos.le) (norm_nonneg _)
          _ = ‖w‖ * A_max * ‖η‖ := by ring
      calc ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ) +
              w * ((α j * η μ : ℝ) : ℂ)‖
          ≤ ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)‖ +
              ‖w * ((α j * η μ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ + ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ +
              ‖w * ((α j * η μ : ℝ) : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 2 * ‖x‖ + (ε + ‖w‖ * A_max) * ‖η‖ := by linarith
    have hnn : 0 ≤ (ε + ‖w‖ * A_max) * ‖η‖ * ‖x‖ := by positivity
    linarith [norm_nonneg x]
  have hprod_norm : (∏ j : Fin m, (1 + ‖complexWeightSlice m η ε α x w j‖) ^ M) ≤
      (2 + (ε + ‖w‖ * A_max) * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
    calc (∏ j : Fin m, (1 + ‖complexWeightSlice m η ε α x w j‖) ^ M)
        ≤ ∏ _j : Fin m, ((2 + (ε + ‖w‖ * A_max) * ‖η‖) * (1 + ‖x‖)) ^ M :=
          finset_prod_le_prod_nn_vsc (fun _ _ ↦ by positivity) fun j _ ↦
            pow_le_pow_left₀ (by positivity) (hslot j) M
      _ = (2 + (ε + ‖w‖ * A_max) * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m,
            mul_pow]
  calc ‖T (complexWeightSlice m η ε α x w)‖
      ≤ C * (∏ j : Fin m, (1 + ‖complexWeightSlice m η ε α x w j‖) ^ M) *
          (∏ j : Fin m, (coneGap4D (imVec4 (complexWeightSlice m η ε α x w j))) ^ (-(p : ℤ))) := h0
    _ ≤ C * ((2 + (ε + ‖w‖ * A_max) * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M)) *
          ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_norm hC) hprod_gap
          (Finset.prod_nonneg fun j _ ↦ by
            have hc0 : 0 < ε + w.im * α j := by linarith [hcoeff_ge j]
            rw [imVec4_complexWeightSlice, coneGap4D_smul_pos hc0.le]; positivity)
          (by positivity)
    _ = C * (2 + (ε + ‖w‖ * A_max) * ‖η‖) ^ (m * M) *
          ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by ring

/-- Global polynomial-in-`(1 + |s|)` seminorm bound on `tubePairingWeight` for ALL `s ≥ 0`! -/
private lemma norm_tubePairingWeight_le {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    {C : ℝ} {M p : ℕ} (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m,
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε)
    {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) {s : ℝ} (hs : 0 ≤ s)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    let A_max : ℝ := 1 + ∑ j : Fin m, α j
    let deg : ℕ := 4 * (m + 1) + 1
    let K : ℕ := deg + m * M
    let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
    ‖tubePairingWeight m T η ε α s F‖ ≤
      (C * (2 + (ε + s * A_max) * ‖η‖) ^ (m * M) *
          ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ K * I_deg) *
        (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
  intro A_max deg K I_deg
  have hA_pos : 0 < A_max := by
    have : 0 ≤ ∑ j : Fin m, α j := Finset.sum_nonneg fun j _ ↦ hα j
    dsimp [A_max]; linarith
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  let A_T : ℝ := C * (2 + (ε + s * A_max) * ‖η‖) ^ (m * M) *
      ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ))
  have hAT_nn : 0 ≤ A_T := by dsimp [A_T]; positivity
  let S_F : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  have hint_dom : Integrable (fun x : SpacetimeN (m + 1) ↦ (A_T * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)))
      (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN_vsc (m + 1)).const_mul _
  calc ‖tubePairingWeight m T η ε α s F‖
      ≤ ∫ x : SpacetimeN (m + 1), ‖F x * T (minkowskiTubeDiffWeight m η ε α s x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN (m + 1), (A_T * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_dom (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul, ← complexWeightSlice_I_mul]
        have hwi : -(ε / (2 * A_max)) ≤ (Complex.I * (s : ℂ)).im := by
          simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
            Complex.ofReal_re, one_mul, zero_add]
          linarith [div_pos hε (by positivity : 0 < 2 * A_max)]
        have hT := norm_T_complexWeightSlice_le hC hB hη hε hα x hwi
        have hwn : ‖Complex.I * (s : ℂ)‖ = s := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs]
        rw [hwn] at hT
        have h1x : 0 < 1 + ‖x‖ := by positivity
        have hSF := norm_schwartz_mul_one_add_pow_le_vsc K F x
        have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
          have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
            have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
                (1 + ‖x‖) ^ K * ‖F x‖ := by dsimp [K]; rw [pow_add]; ring
            rw [heq]; exact hSF
          rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos h1x deg)]
          linarith
        calc ‖F x‖ * ‖T (complexWeightSlice m η ε α x (Complex.I * (s : ℂ)))‖
            ≤ ‖F x‖ * (A_T * (1 + ‖x‖) ^ (m * M)) :=
              mul_le_mul_of_nonneg_left hT (norm_nonneg _)
          _ = A_T * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
          _ ≤ A_T * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hAT_nn
          _ = (A_T * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
    _ = (A_T * S_F) * I_deg := integral_const_mul _ _
    _ = _ := by dsimp [A_T, S_F]; ring

private lemma integrable_tubePairingWeight {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_cont : ContinuousOn T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε)
    {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) {s : ℝ} (hs : 0 ≤ s)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Integrable (fun x : SpacetimeN (m + 1) ↦ F x * T (minkowskiTubeDiffWeight m η ε α s x))
      (volume : Measure (SpacetimeN (m + 1))) := by
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly
  let A_max : ℝ := 1 + ∑ j : Fin m, α j
  have hA_pos : 0 < A_max := by
    have : 0 ≤ ∑ j : Fin m, α j := Finset.sum_nonneg fun j _ ↦ hα j
    dsimp [A_max]; linarith
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  let deg : ℕ := 4 * (m + 1) + 1
  let K : ℕ := deg + m * M
  let A_T : ℝ := C * (2 + (ε + s * A_max) * ‖η‖) ^ (m * M) *
      ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ))
  have hAT_nn : 0 ≤ A_T := by dsimp [A_T]; positivity
  let S_F : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  have hcont_m : Continuous (minkowskiTubeDiffWeight m η ε α s) := by
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    unfold minkowskiTubeDiffWeight; fun_prop
  have hcont_all : Continuous (fun x ↦ F x * T (minkowskiTubeDiffWeight m η ε α s x)) :=
    F.continuous.mul (hT_cont.comp_continuous hcont_m fun x j ↦ by
      rw [imVec4_minkowskiTubeDiffWeight]
      exact smul_mem_forwardCone4D (by nlinarith [hα j]) hη)
  refine ((integrable_one_add_norm_spacetimeN_vsc (m + 1)).const_mul (A_T * S_F)).mono'
    hcont_all.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, ← complexWeightSlice_I_mul]
  have hwi : -(ε / (2 * A_max)) ≤ (Complex.I * (s : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add]
    linarith [div_pos hε (by positivity : 0 < 2 * A_max)]
  have hT := norm_T_complexWeightSlice_le hC hB hη hε hα x hwi
  have hwn : ‖Complex.I * (s : ℂ)‖ = s := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  rw [hwn] at hT
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hSF := norm_schwartz_mul_one_add_pow_le_vsc K F x
  have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
    have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
      have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
          (1 + ‖x‖) ^ K * ‖F x‖ := by dsimp [K]; rw [pow_add]; ring
      rw [heq]; exact hSF
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos h1x deg)]
    linarith
  calc ‖F x‖ * ‖T (complexWeightSlice m η ε α x (Complex.I * (s : ℂ)))‖
      ≤ ‖F x‖ * (A_T * (1 + ‖x‖) ^ (m * M)) := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
    _ = A_T * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
    _ ≤ A_T * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hAT_nn
    _ = (A_T * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring

/-- Weighted Cauchy–Riemann ODE for `tubePairingWeight` at every `s₀ ≥ 0`. -/
private theorem hasDerivAt_tubePairingWeight {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε)
    {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun s : ℝ ↦ tubePairingWeight m T η ε α s F)
      (-Complex.I * tubePairingWeight m T η ε α s₀ (weightDerivCLM m α η F)) s₀ := by
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly
  have hT_cont : ContinuousOn T (ForwardTubeSet m) := hT_holo.continuousOn
  let A_max : ℝ := 1 + ∑ j : Fin m, α j
  have hA_pos : 0 < A_max := by
    have : 0 ≤ ∑ j : Fin m, α j := Finset.sum_nonneg fun j _ ↦ hα j
    dsimp [A_max]; linarith
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  let ρ : ℝ := ε / (8 * A_max)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have h2ρ_lt : 2 * ρ < ε / (2 * A_max) := by
    dsimp [ρ]
    have h4 : (2 : ℝ) * A_max < 4 * A_max := by linarith
    have hmul : 2 * (ε / (8 * A_max)) = ε / (4 * A_max) := by field_simp [hA_pos.ne']; ring
    rw [hmul]
    exact div_lt_div_of_pos_left hε (by positivity) h4
  have hhalf_pos : 0 < ε / (2 * A_max) := by linarith
  have hslice_mem : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), -(ε / (2 * A_max)) ≤ w.im →
      complexWeightSlice m η ε α x w ∈ ForwardTubeSet m := fun x w hw j ↦ by
    rw [imVec4_complexWeightSlice]
    have hα_le : α j ≤ A_max := by
      have := Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ j)
      dsimp [A_max]; linarith
    have hpos : 0 < ε + w.im * α j := by
      by_cases hwi : 0 ≤ w.im
      · nlinarith [hα j]
      · have h1 : -(ε / (2 * A_max)) * α j ≤ w.im * α j :=
          mul_le_mul_of_nonneg_right hw (hα j)
        have h2 : (ε / (2 * A_max)) * α j ≤ ε / 2 := by
          calc (ε / (2 * A_max)) * α j ≤ (ε / (2 * A_max)) * A_max :=
                mul_le_mul_of_nonneg_left hα_le (by positivity)
            _ = ε / 2 := by field_simp [hA_pos.ne']
        linarith
    exact smul_mem_forwardCone4D hpos hη
  have hslice_diff : ∀ (x : SpacetimeN (m + 1)),
      Differentiable ℂ (complexWeightSlice m η ε α x) := fun x ↦ by
    refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
    unfold complexWeightSlice; fun_prop
  have hd_slice : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), -(ε / (2 * A_max)) < w.im →
      DifferentiableAt ℂ (fun z : ℂ ↦ T (complexWeightSlice m η ε α x z)) w := fun x w hw ↦ by
    have hopen : IsOpen (ForwardTubeSet m) := isOpen_forwardTubeSet m
    have hat := hT_holo.differentiableAt (hopen.mem_nhds (hslice_mem x w hw.le))
    exact hat.comp w ((hslice_diff x) w)
  have hcauchy_bd : ∀ (x : SpacetimeN (m + 1)) (z : ℂ),
      -ρ ≤ z.im → ‖z‖ ≤ s₀ + ρ + 1 →
      ‖deriv (fun w : ℂ ↦ T (complexWeightSlice m η ε α x w)) z‖ ≤
        (1 / ρ) * (C * (2 + (ε + (s₀ + 2 * ρ + 1) * A_max) * ‖η‖) ^ (m * M) *
          ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ))) * (1 + ‖x‖) ^ (m * M) := by
    intro x z hzim hzn
    let f : ℂ → ℂ := fun w ↦ T (complexWeightSlice m η ε α x (z + w))
    have hdc : DiffContOnCl ℂ f (Metric.ball 0 ρ) := by
      have hd_on : DifferentiableOn ℂ f (Metric.closedBall 0 ρ) := by
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        have hwim : -(ε / (2 * A_max)) < (z + w).im := by
          rw [Complex.add_im]
          have habs : |w.im| ≤ ρ := (Complex.abs_im_le_norm w).trans hw
          have h1 : -ρ ≤ w.im := (abs_le.mp habs).1
          linarith
        exact ((hd_slice x (z + w) hwim).comp w
          ((differentiableAt_id).const_add z)).differentiableWithinAt
      exact ⟨hd_on.mono Metric.ball_subset_closedBall,
        hd_on.continuousOn.mono (Metric.closure_ball_subset_closedBall)⟩
    have hM_bound : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
        ‖f w‖ ≤ C * (2 + (ε + (s₀ + 2 * ρ + 1) * A_max) * ‖η‖) ^ (m * M) *
          ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by
      intro w hw
      rw [Metric.mem_sphere, dist_zero_right] at hw
      have hwim : -(ε / (2 * A_max)) ≤ (z + w).im := by
        rw [Complex.add_im]
        have habs : |w.im| ≤ ρ := (Complex.abs_im_le_norm w).trans hw.le
        have h1 : -ρ ≤ w.im := (abs_le.mp habs).1
        linarith
      have hzw : ‖z + w‖ ≤ s₀ + 2 * ρ + 1 := (norm_add_le z w).trans (by linarith)
      have hT := norm_T_complexWeightSlice_le hC hB hη hε hα x hwim
      refine hT.trans ?_
      have hbase : 2 + (ε + ‖z + w‖ * A_max) * ‖η‖ ≤
          2 + (ε + (s₀ + 2 * ρ + 1) * A_max) * ‖η‖ := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hzw hA_pos.le) (norm_nonneg η)
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hbase (m * M)) hC)
          (by positivity))
        (by positivity)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdc hM_bound
    have hdeq : deriv f 0 = deriv (fun w : ℂ ↦ T (complexWeightSlice m η ε α x w)) z := by
      have hz_lt : -(ε / (2 * A_max)) < z.im := by linarith
      have hd1 := (hd_slice x z hz_lt).hasDerivAt
      have hd1' : HasDerivAt (fun w : ℂ ↦ T (complexWeightSlice m η ε α x w))
          (deriv (fun w : ℂ ↦ T (complexWeightSlice m η ε α x w)) z) (z + 0) := by
        simpa [add_zero] using hd1
      have hd2 : HasDerivAt f
          (deriv (fun w : ℂ ↦ T (complexWeightSlice m η ε α x w)) z) 0 := by
        have hcomp := hd1'.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)
        rwa [mul_one] at hcomp
      exact hd2.deriv
    rw [hdeq] at hcauchy
    refine hcauchy.trans_eq ?_
    ring
  let A_c : ℝ := (1 / ρ) * (C * (2 + (ε + (s₀ + 2 * ρ + 1) * A_max) * ‖η‖) ^ (m * M) *
      ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)))
  have hAc_nn : 0 ≤ A_c := by dsimp [A_c]; positivity
  let deg : ℕ := 4 * (m + 1) + 1
  let K : ℕ := deg + m * M
  let S_F : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let bound_x : SpacetimeN (m + 1) → ℝ := fun x ↦ (A_c * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))
  have hbound_int : Integrable bound_x (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN_vsc (m + 1)).const_mul _
  have hF_bd : ∀ x : SpacetimeN (m + 1),
      ‖F x‖ * (A_c * (1 + ‖x‖) ^ (m * M)) ≤ bound_x x := fun x ↦ by
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have hSF := norm_schwartz_mul_one_add_pow_le_vsc K F x
    have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
      have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
        have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
            (1 + ‖x‖) ^ K * ‖F x‖ := by dsimp [K]; rw [pow_add]; ring
        rw [heq]; exact hSF
      rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos h1x deg)]
      linarith
    dsimp [bound_x]
    calc ‖F x‖ * (A_c * (1 + ‖x‖) ^ (m * M)) = A_c * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
      _ ≤ A_c * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hAc_nn
      _ = (A_c * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
  -- Step 1: Differentiate in imaginary shift `s` at `s₀`
  let g_s : ℝ → SpacetimeN (m + 1) → ℂ := fun s x ↦ F x * T (minkowskiTubeDiffWeight m η ε α s x)
  let g_s' : ℝ → SpacetimeN (m + 1) → ℂ := fun s x ↦
    F x * (Complex.I * deriv (fun w : ℂ ↦ T (complexWeightSlice m η ε α x w)) (Complex.I * (s : ℂ)))
  have h1_deriv : HasDerivAt (fun s : ℝ ↦ tubePairingWeight m T η ε α s F)
      (∫ x : SpacetimeN (m + 1), g_s' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g_s) (F' := g_s')
      (bound := bound_x) (Metric.ball_mem_nhds s₀ hρ_pos) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hρ_pos) fun s hs_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_mem
      have hcont_m : Continuous (minkowskiTubeDiffWeight m η ε α s) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        unfold minkowskiTubeDiffWeight; fun_prop
      exact (F.continuous.mul (hT_cont.comp_continuous hcont_m fun x ↦ by
        rw [← complexWeightSlice_I_mul]
        exact hslice_mem x _ (by
          simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
            Complex.ofReal_re, one_mul, zero_add]
          linarith))).aestronglyMeasurable
    · exact integrable_tubePairingWeight hT_cont ⟨C, M, p, hC, hB⟩ hη hε hα hs₀ F
    · refine aestronglyMeasurable_deriv_slice_vsc (f := g_s) (f' := g_s' s₀) (t₀ := s₀)
        (δ := ρ) hρ_pos (fun s hs_abs ↦ ?_) (fun x ↦ ?_)
      · have hcont_m : Continuous (minkowskiTubeDiffWeight m η ε α s) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          unfold minkowskiTubeDiffWeight; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcont_m fun x ↦ by
          rw [← complexWeightSlice_I_mul]
          exact hslice_mem x _ (by
            simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
              Complex.ofReal_re, one_mul, zero_add]
            have := (abs_lt.mp hs_abs).1
            linarith))
      · have hd1 := (hd_slice x (Complex.I * (s₀ : ℂ)) (by
          simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
            Complex.ofReal_re, one_mul, zero_add]
          linarith)).hasDerivAt
        have hd_map : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s₀ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s₀)).const_mul Complex.I
        have hcomp := hd1.scomp s₀ hd_map
        rw [smul_eq_mul] at hcomp
        have heq : (fun t : ℝ ↦ g_s t x) =
            fun t : ℝ ↦ F x * T (complexWeightSlice m η ε α x (Complex.I * (t : ℂ))) := by
          funext t; dsimp [g_s]; rw [complexWeightSlice_I_mul]
        rw [heq]; exact hcomp.const_mul (F x)
    · refine Filter.Eventually.of_forall fun x s hs_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_mem
      have hzim : -ρ ≤ (Complex.I * (s : ℂ)).im := by
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add]
        linarith
      have hzn : ‖Complex.I * (s : ℂ)‖ ≤ s₀ + ρ + 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have : |s| ≤ s₀ + ρ := by rw [abs_le]; constructor <;> linarith
        linarith
      dsimp [g_s']
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact (mul_le_mul_of_nonneg_left (hcauchy_bd x _ hzim hzn) (norm_nonneg _)).trans (hF_bd x)
    · refine Filter.Eventually.of_forall fun x s hs_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_mem
      have hd1 := (hd_slice x (Complex.I * (s : ℂ)) (by
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add]
        linarith)).hasDerivAt
      have hd_map : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      have hcomp := hd1.scomp s hd_map
      rw [smul_eq_mul] at hcomp
      have heq : (fun t : ℝ ↦ g_s t x) =
          fun t : ℝ ↦ F x * T (complexWeightSlice m η ε α x (Complex.I * (t : ℂ))) := by
        funext t; dsimp [g_s]; rw [complexWeightSlice_I_mul]
      rw [heq]; exact hcomp.const_mul (F x)
  -- Step 2: Differentiate real shift `t ↦ ∫ F(x) T(complexWeightSlice (t + i s₀))` at `t = 0`
  let h_t : ℝ → SpacetimeN (m + 1) → ℂ := fun t x ↦
    F x * T (complexWeightSlice m η ε α x ((t : ℂ) + Complex.I * (s₀ : ℂ)))
  let h_t' : ℝ → SpacetimeN (m + 1) → ℂ := fun t x ↦
    F x * deriv (fun w : ℂ ↦ T (complexWeightSlice m η ε α x w))
      ((t : ℂ) + Complex.I * (s₀ : ℂ))
  have h2A : HasDerivAt (fun t : ℝ ↦ ∫ x : SpacetimeN (m + 1), h_t t x)
      (∫ x : SpacetimeN (m + 1), h_t' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := h_t) (F' := h_t')
      (bound := bound_x) (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hcont : Continuous (h_t t) :=
        F.continuous.mul (hT_cont.comp_continuous
          (continuous_pi fun j ↦ continuous_pi fun μ ↦ by unfold complexWeightSlice; fun_prop)
          fun x ↦ hslice_mem x _ (by simp; linarith))
      exact hcont.aestronglyMeasurable
    · have h0 : h_t 0 = fun x ↦ F x * T (minkowskiTubeDiffWeight m η ε α s₀ x) := by
        funext x; dsimp [h_t]; rw [zero_add, complexWeightSlice_I_mul]
      rw [h0]; exact integrable_tubePairingWeight hT_cont ⟨C, M, p, hC, hB⟩ hη hε hα hs₀ F
    · refine aestronglyMeasurable_deriv_slice_vsc (f := h_t) (f' := h_t' 0) (t₀ := 0) (δ := 1)
        one_pos (fun t _ ↦ F.continuous.mul (hT_cont.comp_continuous
          (continuous_pi fun j ↦ continuous_pi fun μ ↦ by unfold complexWeightSlice; fun_prop)
          fun x ↦ hslice_mem x _ (by simp; linarith)))
        (fun x ↦ ?_)
      have hd1 := (hd_slice x (((0 : ℝ) : ℂ) + Complex.I * (s₀ : ℂ))
        (by simp; linarith)).hasDerivAt
      have hd_map : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (s₀ : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const
          (Complex.I * (s₀ : ℂ))
      have hcomp := hd1.scomp (0 : ℝ) hd_map
      rw [one_smul] at hcomp; exact hcomp.const_mul (F x)
    · refine Filter.Eventually.of_forall fun x t ht_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_mem
      have hzim : -ρ ≤ ((t : ℂ) + Complex.I * (s₀ : ℂ)).im := by simp; linarith
      have hzn : ‖(t : ℂ) + Complex.I * (s₀ : ℂ)‖ ≤ s₀ + ρ + 1 := by
        calc ‖(t : ℂ) + Complex.I * (s₀ : ℂ)‖
            ≤ ‖(t : ℂ)‖ + ‖Complex.I * (s₀ : ℂ)‖ := norm_add_le _ _
          _ = |t| + s₀ := by
              rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_of_nonneg hs₀]
          _ ≤ s₀ + ρ + 1 := by linarith
      dsimp [h_t']
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hcauchy_bd x _ hzim hzn) (norm_nonneg _)).trans (hF_bd x)
    · refine Filter.Eventually.of_forall fun x t _ ↦ ?_
      have hd1 := (hd_slice x ((t : ℂ) + Complex.I * (s₀ : ℂ))
        (by simp; linarith)).hasDerivAt
      have hd_map : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * (s₀ : ℂ)) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (Complex.I * (s₀ : ℂ))
      have hcomp := hd1.scomp t hd_map
      rw [one_smul] at hcomp; exact hcomp.const_mul (F x)
  -- Way B: change of variables `y = x + t • weightShiftVec m α η`
  let v_α : SpacetimeN (m + 1) := weightShiftVec m α η
  have hchg : (fun t : ℝ ↦ ∫ x : SpacetimeN (m + 1), h_t t x) =
      fun t : ℝ ↦ ∫ y : SpacetimeN (m + 1),
        F (y - t • v_α) * T (minkowskiTubeDiffWeight m η ε α s₀ y) := by
    funext t
    have hmp := measurePreserving_add_right (volume : Measure (SpacetimeN (m + 1))) (t • v_α)
    have hcomp := MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (t • v_α)) hmp
      (fun y : SpacetimeN (m + 1) ↦
        F (y - t • v_α) * T (minkowskiTubeDiffWeight m η ε α s₀ y))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [h_t, v_α]
    rw [add_sub_cancel_right, complexWeightSlice_add_real]
  let DF : SchwartzMap (SpacetimeN (m + 1)) ℂ := weightDerivCLM m α η F
  let q_t : ℝ → SpacetimeN (m + 1) → ℂ := fun t y ↦
    F (y - t • v_α) * T (minkowskiTubeDiffWeight m η ε α s₀ y)
  let q_t' : ℝ → SpacetimeN (m + 1) → ℂ := fun t y ↦
    -(DF (y - t • v_α)) * T (minkowskiTubeDiffWeight m η ε α s₀ y)
  let S_DF : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) DF
  let C_T : ℝ := C * (2 + (ε + s₀ * A_max) * ‖η‖) ^ (m * M) *
      ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ))
  let R_v : ℝ := 1 + ‖v_α‖
  let bound_y : SpacetimeN (m + 1) → ℝ := fun y ↦
    (C_T * R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))
  have h2B : HasDerivAt (fun t : ℝ ↦ ∫ y : SpacetimeN (m + 1), q_t t y)
      (∫ y : SpacetimeN (m + 1), q_t' 0 y) 0 := by
    have hcont_m : Continuous (minkowskiTubeDiffWeight m η ε α s₀) := by
      refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
      unfold minkowskiTubeDiffWeight; fun_prop
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := q_t) (F' := q_t')
      (bound := bound_y) (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_
      ((integrable_one_add_norm_spacetimeN_vsc (m + 1)).const_mul _) ?_).2
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact ((F.continuous.comp (continuous_id.sub continuous_const)).mul
        (hT_cont.comp_continuous hcont_m fun y j ↦ by
          rw [imVec4_minkowskiTubeDiffWeight]
          exact smul_mem_forwardCone4D (by nlinarith [hα j]) hη)).aestronglyMeasurable
    · have h0 : q_t 0 = fun y ↦ F y * T (minkowskiTubeDiffWeight m η ε α s₀ y) := by
        funext y; simp [q_t]
      rw [h0]; exact integrable_tubePairingWeight hT_cont ⟨C, M, p, hC, hB⟩ hη hε hα hs₀ F
    · have h0 : q_t' 0 = fun y ↦ -(DF y) * T (minkowskiTubeDiffWeight m η ε α s₀ y) := by
        funext y; simp [q_t']
      rw [h0]
      exact (DF.continuous.neg.mul (hT_cont.comp_continuous hcont_m fun y j ↦ by
        rw [imVec4_minkowskiTubeDiffWeight]
        exact smul_mem_forwardCone4D (by nlinarith [hα j]) hη)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y t ht_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_mem
      have hT_le : ‖T (minkowskiTubeDiffWeight m η ε α s₀ y)‖ ≤ C_T * (1 + ‖y‖) ^ (m * M) := by
        rw [← complexWeightSlice_I_mul]
        have hwi : -(ε / (2 * A_max)) ≤ (Complex.I * (s₀ : ℂ)).im := by
          simp; linarith [div_pos hε (by positivity : 0 < 2 * A_max)]
        have hT := norm_T_complexWeightSlice_le hC hB hη hε hα y hwi
        have hwn : ‖Complex.I * (s₀ : ℂ)‖ = s₀ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs₀]
        rwa [hwn] at hT
      have hshift_le : 1 + ‖y‖ ≤ R_v * (1 + ‖y - t • v_α‖) := by
        have h1 : ‖y‖ ≤ ‖y - t • v_α‖ + ‖t • v_α‖ := by
          have := norm_add_le (y - t • v_α) (t • v_α)
          rwa [sub_add_cancel] at this
        have h2 : ‖t • v_α‖ ≤ ‖v_α‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) ht_mem.le
        dsimp [R_v]; nlinarith [norm_nonneg (y - t • v_α), norm_nonneg v_α]
      have hDF_le : ‖DF (y - t • v_α)‖ * (1 + ‖y‖) ^ (m * M) ≤
          (R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by
        have h1y : 0 < 1 + ‖y‖ := by positivity
        have hSF := norm_schwartz_mul_one_add_pow_le_vsc K DF (y - t • v_α)
        have hpow_le : (1 + ‖y‖) ^ K ≤ R_v ^ K * (1 + ‖y - t • v_α‖) ^ K := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hshift_le K
        have hmul : (1 + ‖y‖) ^ deg * (‖DF (y - t • v_α)‖ * (1 + ‖y‖) ^ (m * M)) ≤
            R_v ^ K * S_DF := by
          have heq : (1 + ‖y‖) ^ deg * (‖DF (y - t • v_α)‖ * (1 + ‖y‖) ^ (m * M)) =
              (1 + ‖y‖) ^ K * ‖DF (y - t • v_α)‖ := by dsimp [K]; rw [pow_add]; ring
          rw [heq]
          calc (1 + ‖y‖) ^ K * ‖DF (y - t • v_α)‖
              ≤ (R_v ^ K * (1 + ‖y - t • v_α‖) ^ K) * ‖DF (y - t • v_α)‖ :=
                mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
            _ = R_v ^ K * ((1 + ‖y - t • v_α‖) ^ K * ‖DF (y - t • v_α)‖) := by ring
            _ ≤ R_v ^ K * S_DF := mul_le_mul_of_nonneg_left hSF (by dsimp [R_v]; positivity)
        rw [Real.rpow_neg h1y.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1y deg)]
        linarith
      dsimp [q_t', bound_y]
      rw [norm_mul, norm_neg]
      have hCT_nn : 0 ≤ C_T := by dsimp [C_T]; positivity
      calc ‖DF (y - t • v_α)‖ * ‖T (minkowskiTubeDiffWeight m η ε α s₀ y)‖
          ≤ ‖DF (y - t • v_α)‖ * (C_T * (1 + ‖y‖) ^ (m * M)) :=
            mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
        _ = C_T * (‖DF (y - t • v_α)‖ * (1 + ‖y‖) ^ (m * M)) := by ring
        _ ≤ C_T * ((R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))) :=
            mul_le_mul_of_nonneg_left hDF_le hCT_nn
        _ = (C_T * R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by ring
    · refine Filter.Eventually.of_forall fun y t _ ↦ ?_
      have hline : HasDerivAt (fun u : ℝ ↦ y - u • v_α) (-v_α) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u • v_α) v_α t :=
          ((hasDerivAt_id t).smul_const v_α).congr_deriv (one_smul ℝ v_α)
        exact ((hasDerivAt_const t y).fun_sub h1).congr_deriv (zero_sub v_α)
      have hF_d : HasDerivAt (fun u : ℝ ↦ F (y - u • v_α))
          (-(DF (y - t • v_α))) t := by
        have hfd := (F.differentiableAt (x := y - t • v_α)).hasFDerivAt
        have hcomp := hfd.comp_hasDerivAt t hline
        have heq : fderiv ℝ F (y - t • v_α) (-v_α) = -(DF (y - t • v_α)) := by
          rw [map_neg]; rfl
        rwa [heq] at hcomp
      exact hF_d.mul_const (T (minkowskiTubeDiffWeight m η ε α s₀ y))
  rw [hchg] at h2A
  have hAB : (∫ x : SpacetimeN (m + 1), h_t' 0 x) = ∫ y : SpacetimeN (m + 1), q_t' 0 y :=
    h2A.unique h2B
  have hg_eq : (∫ x : SpacetimeN (m + 1), g_s' s₀ x) =
      Complex.I * ∫ x : SpacetimeN (m + 1), h_t' 0 x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [g_s', h_t']
    rw [zero_add]
    ring
  have hq_eq : (∫ y : SpacetimeN (m + 1), q_t' 0 y) =
      -tubePairingWeight m T η ε α s₀ DF := by
    unfold tubePairingWeight
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [q_t']
  rw [hg_eq, hAB, hq_eq, mul_neg, ← neg_mul] at h1_deriv
  exact h1_deriv

/-! ### Exponentially Damped Off-Cone Schwartz Family `h_s` and Its Exact `s`-Derivative -/

private lemma iteratedDeriv_exp_neg_mul (s : ℝ) :
    ∀ (n : ℕ) (u : ℝ),
      iteratedDeriv n (fun w : ℝ ↦ Real.exp (-(s * w))) u = (-s) ^ n * Real.exp (-(s * u))
  | 0, u => by simp
  | n + 1, u => by
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun w : ℝ ↦ Real.exp (-(s * w))) =
        fun w ↦ (-s) ^ n * Real.exp (-(s * w)) := funext (iteratedDeriv_exp_neg_mul s n)
    rw [hfn]
    have hd : HasDerivAt (fun w : ℝ ↦ (-s) ^ n * Real.exp (-(s * w)))
        ((-s) ^ n * (Real.exp (-(s * u)) * (-s))) u := by
      have h1 : HasDerivAt (fun w : ℝ ↦ -(s * w)) (-s) u :=
        (((hasDerivAt_id u).const_mul s).fun_neg).congr_deriv (by ring)
      exact (h1.exp).const_mul ((-s) ^ n)
    rw [hd.deriv, pow_succ]
    ring

private def linExpDerivVal (s : ℝ) : ℕ → ℝ → ℝ
  | 0, u => u * Real.exp (-(s * u))
  | n + 1, u => (-s) ^ (n + 1) * u * Real.exp (-(s * u)) +
      ((n + 1 : ℕ) : ℝ) * (-s) ^ n * Real.exp (-(s * u))

private lemma iteratedDeriv_mul_exp_neg_mul (s : ℝ) :
    ∀ (n : ℕ) (u : ℝ),
      iteratedDeriv n (fun w : ℝ ↦ w * Real.exp (-(s * w))) u = linExpDerivVal s n u
  | 0, u => by simp [linExpDerivVal]
  | n + 1, u => by
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun w : ℝ ↦ w * Real.exp (-(s * w))) = linExpDerivVal s n :=
      funext (iteratedDeriv_mul_exp_neg_mul s n)
    rw [hfn]
    cases n with
    | zero =>
      have hd : HasDerivAt (fun w : ℝ ↦ w * Real.exp (-(s * w)))
          (1 * Real.exp (-(s * u)) + u * (Real.exp (-(s * u)) * (-s))) u := by
        have h1 : HasDerivAt (fun w : ℝ ↦ -(s * w)) (-s) u :=
          (((hasDerivAt_id u).const_mul s).fun_neg).congr_deriv (by ring)
        exact (hasDerivAt_id u).mul h1.exp
      rw [show linExpDerivVal s 0 = fun w ↦ w * Real.exp (-(s * w)) from rfl, hd.deriv]
      dsimp [linExpDerivVal]; ring
    | succ k =>
      have h1 : HasDerivAt (fun w : ℝ ↦ -(s * w)) (-s) u :=
        (((hasDerivAt_id u).const_mul s).fun_neg).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun w : ℝ ↦ (-s) ^ (k + 1) * w * Real.exp (-(s * w)))
          ((-s) ^ (k + 1) * Real.exp (-(s * u)) +
            (-s) ^ (k + 1) * u * (Real.exp (-(s * u)) * (-s))) u := by
        have ha : HasDerivAt (fun w : ℝ ↦ (-s) ^ (k + 1) * w) ((-s) ^ (k + 1)) u :=
          ((hasDerivAt_id u).const_mul ((-s) ^ (k + 1))).congr_deriv (mul_one _)
        exact ha.mul h1.exp
      have hd2 : HasDerivAt
          (fun w : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (-s) ^ k * Real.exp (-(s * w)))
          (((k + 1 : ℕ) : ℝ) * (-s) ^ k * (Real.exp (-(s * u)) * (-s))) u :=
        h1.exp.const_mul _
      rw [show linExpDerivVal s (k + 1) =
          fun w ↦ (-s) ^ (k + 1) * w * Real.exp (-(s * w)) +
            ((k + 1 : ℕ) : ℝ) * (-s) ^ k * Real.exp (-(s * w)) from rfl,
        (hd1.fun_add hd2).deriv]
      dsimp [linExpDerivVal]
      push_cast
      rw [pow_succ (-s) (k + 1), pow_succ (-s) k]
      ring

private lemma hasDerivAt_neg_pow_exp (n : ℕ) (u t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (-r) ^ n * Real.exp (-(r * u))) (-linExpDerivVal t n u) t := by
  have he : HasDerivAt (fun r : ℝ ↦ -(r * u)) (-u) t :=
    (((hasDerivAt_id t).mul_const u).fun_neg).congr_deriv (by ring)
  cases n with
  | zero =>
    have h0 : (fun r : ℝ ↦ (-r) ^ 0 * Real.exp (-(r * u))) = fun r ↦ Real.exp (-(r * u)) := by
      funext r; simp
    rw [h0]
    exact he.exp.congr_deriv (by dsimp [linExpDerivVal]; ring)
  | succ k =>
    have hp : HasDerivAt (fun r : ℝ ↦ (-r) ^ (k + 1))
        (-(((k + 1 : ℕ) : ℝ) * (-t) ^ k)) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (-r) ^ (k + 1))
          ((((k + 1 : ℕ) : ℝ) * (-t) ^ k) * (-1)) t :=
        (hasDerivAt_pow (k + 1) (-t)).comp t (hasDerivAt_neg' t)
      exact h1.congr_deriv (by ring)
    exact (hp.mul he.exp).congr_deriv (by dsimp [linExpDerivVal]; ring)

private lemma abs_linExpDerivVal_le {R : ℝ} (hR : 1 ≤ R) {r u : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hu : 0 ≤ u) (j : ℕ) :
    |linExpDerivVal r j u| ≤ ((j + 1 : ℕ) : ℝ) * R ^ j * (1 + u) := by
  have hexp_le1 : Real.exp (-(r * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-(r * u)) := Real.exp_pos _
  cases j with
  | zero =>
    dsimp [linExpDerivVal]
    rw [abs_of_nonneg (by positivity), pow_zero, Nat.cast_one, one_mul, one_mul]
    calc u * Real.exp (-(r * u)) ≤ u * 1 := mul_le_mul_of_nonneg_left hexp_le1 hu
      _ ≤ 1 + u := by linarith
  | succ k =>
    dsimp [linExpDerivVal]
    have h1 : |(-r) ^ (k + 1) * u * Real.exp (-(r * u))| ≤ R ^ (k + 1) * u := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr0, abs_of_nonneg hu,
        abs_of_pos hexp_pos]
      calc r ^ (k + 1) * u * Real.exp (-(r * u)) ≤ r ^ (k + 1) * u * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ ≤ R ^ (k + 1) * u := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hrR (k + 1)) hu
    have h2 : |((k + 1 : ℕ) : ℝ) * (-r) ^ k * Real.exp (-(r * u))| ≤
        ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr0,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hexp_pos]
      have hrk : r ^ k ≤ R ^ (k + 1) :=
        (pow_le_pow_left₀ hr0 hrR k).trans (pow_le_pow_right₀ hR (Nat.le_succ k))
      calc ((k + 1 : ℕ) : ℝ) * r ^ k * Real.exp (-(r * u))
          ≤ ((k + 1 : ℕ) : ℝ) * r ^ k * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ ≤ ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hrk (Nat.cast_nonneg _)
    have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
    push_cast at htri ⊢
    have hRnn : 0 ≤ R ^ (k + 1) := pow_nonneg (by linarith) (k + 1)
    have hdiff : ((k : ℝ) + 1 + 1) * R ^ (k + 1) * (1 + u) -
        (R ^ (k + 1) * u + ((k : ℝ) + 1) * R ^ (k + 1)) =
        R ^ (k + 1) + ((k : ℝ) + 1) * R ^ (k + 1) * u := by ring
    have hpos_diff : 0 ≤ R ^ (k + 1) + ((k : ℝ) + 1) * R ^ (k + 1) * u := by positivity
    exact htri.trans (by linarith)

private lemma exists_second_deriv_bound_neg_pow_exp (n : ℕ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ {u : ℝ}, 0 ≤ u → ∀ {s : ℝ}, |s - s₀| ≤ s₀ / 2 → s ≠ s₀ →
      |(s - s₀)⁻¹ * ((-s) ^ n * Real.exp (-(s * u)) - (-s₀) ^ n * Real.exp (-(s₀ * u))) +
        linExpDerivVal s₀ n u| ≤ M₂ * (1 + u) ^ 2 * |s - s₀| := by
  let R : ℝ := 3 * s₀ / 2 + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith
  let M₂ : ℝ := 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * R ^ (n + 2)
  have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
  refine ⟨M₂, hM₂_nn, fun {u} hu {s} hs_ball hs_ne ↦ ?_⟩
  let ψ : ℝ → ℝ := fun r ↦ (-r) ^ n * Real.exp (-(r * u))
  let ψ' : ℝ → ℝ := fun r ↦ -linExpDerivVal r n u
  have hψ_d : ∀ r : ℝ, HasDerivAt ψ (ψ' r) r := fun r ↦ hasDerivAt_neg_pow_exp n u r
  have hψ'_lip : ∀ r ∈ Set.Icc (s₀ / 2) (3 * s₀ / 2),
      ∃ d2 : ℝ, HasDerivAt ψ' d2 r ∧ ‖d2‖ ≤ M₂ * (1 + u) ^ 2 := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hrR : r ≤ R := by dsimp [R]; linarith [hr.2]
    cases n with
    | zero =>
      have hfn : ψ' = fun t ↦ (-u) * ((-t) ^ 0 * Real.exp (-(t * u))) := by
        funext t; simp [ψ', linExpDerivVal]
      have hd : HasDerivAt ψ' (u * linExpDerivVal r 0 u) r := by
        rw [hfn]
        have h := (hasDerivAt_neg_pow_exp 0 u r).const_mul (-u)
        convert h using 1; ring
      refine ⟨u * linExpDerivVal r 0 u, hd, ?_⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu]
      have hl := abs_linExpDerivVal_le hR_ge1 hr0 hrR hu 0
      have h1 : 1 ≤ M₂ := by
        dsimp [M₂]
        have : (1 : ℝ) ≤ 2 * ((0 + 2 : ℕ) : ℝ) ^ 2 := by norm_num
        exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ hR_ge1)
      have hprod : u * |linExpDerivVal r 0 u| ≤ 1 * (1 + u) ^ 2 := by
        calc u * |linExpDerivVal r 0 u| ≤ u * (((0 + 1 : ℕ) : ℝ) * R ^ 0 * (1 + u)) :=
              mul_le_mul_of_nonneg_left hl hu
          _ = u * (1 + u) := by simp
          _ ≤ 1 * (1 + u) ^ 2 := by nlinarith
      exact hprod.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    | succ k =>
      have hfn : ψ' = fun t ↦ (-u) * ((-t) ^ (k + 1) * Real.exp (-(t * u))) +
          (-((k + 1 : ℕ) : ℝ)) * ((-t) ^ k * Real.exp (-(t * u))) := by
        funext t; dsimp [ψ', linExpDerivVal]; ring
      have hd : HasDerivAt ψ'
          (u * linExpDerivVal r (k + 1) u + ((k + 1 : ℕ) : ℝ) * linExpDerivVal r k u) r := by
        rw [hfn]
        have h1 := (hasDerivAt_neg_pow_exp (k + 1) u r).const_mul (-u)
        have h2 := (hasDerivAt_neg_pow_exp k u r).const_mul (-((k + 1 : ℕ) : ℝ))
        convert h1.add h2 using 1; ring
      refine ⟨u * linExpDerivVal r (k + 1) u + ((k + 1 : ℕ) : ℝ) * linExpDerivVal r k u, hd, ?_⟩
      rw [Real.norm_eq_abs]
      have hl1 := abs_linExpDerivVal_le hR_ge1 hr0 hrR hu (k + 1)
      have hl2 := abs_linExpDerivVal_le hR_ge1 hr0 hrR hu k
      have hR1 : R ^ (k + 1) ≤ R ^ (k + 1 + 2) := pow_le_pow_right₀ hR_ge1 (by omega)
      have hR2 : R ^ k ≤ R ^ (k + 1 + 2) := pow_le_pow_right₀ hR_ge1 (by omega)
      have hterm1 : |u * linExpDerivVal r (k + 1) u| ≤
          ((k + 1 + 2 : ℕ) : ℝ) * R ^ (k + 1 + 2) * (1 + u) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hu]
        calc u * |linExpDerivVal r (k + 1) u|
            ≤ u * (((k + 1 + 1 : ℕ) : ℝ) * R ^ (k + 1) * (1 + u)) :=
              mul_le_mul_of_nonneg_left hl1 hu
          _ ≤ (1 + u) * (((k + 1 + 2 : ℕ) : ℝ) * R ^ (k + 1 + 2) * (1 + u)) := by
              refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (by exact_mod_cast (show k + 1 + 1 ≤ k + 1 + 2 by omega))
                hR1 (by positivity) (by positivity)
          _ = ((k + 1 + 2 : ℕ) : ℝ) * R ^ (k + 1 + 2) * (1 + u) ^ 2 := by ring
      have hterm2 : |((k + 1 : ℕ) : ℝ) * linExpDerivVal r k u| ≤
          ((k + 1 + 2 : ℕ) : ℝ) ^ 2 * R ^ (k + 1 + 2) * (1 + u) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show k + 1 ≤ k + 1 + 2 by omega)
        calc ((k + 1 : ℕ) : ℝ) * |linExpDerivVal r k u|
            ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * R ^ k * (1 + u)) :=
              mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
          _ ≤ ((k + 1 + 2 : ℕ) : ℝ) * (((k + 1 + 2 : ℕ) : ℝ) * R ^ (k + 1 + 2) * (1 + u) ^ 2) := by
              refine mul_le_mul hk_le ?_ (by positivity) (by positivity)
              refine mul_le_mul (mul_le_mul hk_le hR2 (by positivity) (by positivity))
                (by nlinarith : 1 + u ≤ (1 + u) ^ 2) (by positivity) (by positivity)
          _ = ((k + 1 + 2 : ℕ) : ℝ) ^ 2 * R ^ (k + 1 + 2) * (1 + u) ^ 2 := by ring
      have hK1 : ((k + 1 + 2 : ℕ) : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 + 2 by omega)
        nlinarith
      calc |u * linExpDerivVal r (k + 1) u + ((k + 1 : ℕ) : ℝ) * linExpDerivVal r k u|
          ≤ |u * linExpDerivVal r (k + 1) u| + |((k + 1 : ℕ) : ℝ) * linExpDerivVal r k u| :=
            abs_add_le _ _
        _ ≤ ((k + 1 + 2 : ℕ) : ℝ) * R ^ (k + 1 + 2) * (1 + u) ^ 2 +
            ((k + 1 + 2 : ℕ) : ℝ) ^ 2 * R ^ (k + 1 + 2) * (1 + u) ^ 2 := add_le_add hterm1 hterm2
        _ ≤ ((k + 1 + 2 : ℕ) : ℝ) ^ 2 * R ^ (k + 1 + 2) * (1 + u) ^ 2 +
            ((k + 1 + 2 : ℕ) : ℝ) ^ 2 * R ^ (k + 1 + 2) * (1 + u) ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hK1 (by positivity : 0 ≤ R ^ (k + 1 + 2)))
                (by positivity : 0 ≤ (1 + u) ^ 2)
              linarith
        _ = M₂ * (1 + u) ^ 2 := by dsimp [M₂]; ring
  have hψ'_diff : ∀ r ∈ Set.Icc (s₀ / 2) (3 * s₀ / 2),
      DifferentiableWithinAt ℝ ψ' (Set.Icc (s₀ / 2) (3 * s₀ / 2)) r :=
    fun r hr ↦ (hψ'_lip r hr).choose_spec.1.differentiableAt.differentiableWithinAt
  have hψ'_norm : ∀ r ∈ Set.Icc (s₀ / 2) (3 * s₀ / 2),
      ‖derivWithin ψ' (Set.Icc (s₀ / 2) (3 * s₀ / 2)) r‖ ≤ M₂ * (1 + u) ^ 2 := by
    intro r hr
    obtain ⟨d2, hd2, hbd2⟩ := hψ'_lip r hr
    have huq : UniqueDiffWithinAt ℝ (Set.Icc (s₀ / 2) (3 * s₀ / 2)) r :=
      uniqueDiffOn_Icc (by linarith) r hr
    rwa [hd2.hasDerivWithinAt.derivWithin huq]
  have hs_mem : s ∈ Set.Icc (s₀ / 2) (3 * s₀ / 2) := by
    have := abs_le.mp hs_ball; constructor <;> linarith
  have hs0_mem : s₀ ∈ Set.Icc (s₀ / 2) (3 * s₀ / 2) := ⟨by linarith, by linarith⟩
  have hψ'_sub : ∀ r ∈ Set.Icc (min s s₀) (max s s₀),
      ‖ψ' r - ψ' s₀‖ ≤ M₂ * (1 + u) ^ 2 * |s - s₀| := by
    intro r hr
    have hr_mem : r ∈ Set.Icc (s₀ / 2) (3 * s₀ / 2) :=
      ⟨le_trans (le_min hs_mem.1 hs0_mem.1) hr.1, le_trans hr.2 (max_le hs_mem.2 hs0_mem.2)⟩
    have hmv := (convex_Icc (s₀ / 2) (3 * s₀ / 2)).norm_image_sub_le_of_norm_derivWithin_le
      hψ'_diff hψ'_norm hs0_mem hr_mem
    have hdist : ‖r - s₀‖ ≤ |s - s₀| := by
      rw [Real.norm_eq_abs, abs_le]
      have h1 : min s s₀ ≤ r := hr.1
      have h2 : r ≤ max s s₀ := hr.2
      rcases le_total s s₀ with hle | hle
      · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; constructor <;> linarith
      · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]; constructor <;> linarith
    exact hmv.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  let g : ℝ → ℝ := fun r ↦ ψ r - ψ s₀ - (r - s₀) * ψ' s₀
  have hg_d : ∀ r : ℝ, HasDerivAt g (ψ' r - ψ' s₀) r := fun r ↦ by
    have h1 := ((hψ_d r).sub_const (ψ s₀)).fun_sub
      (((hasDerivAt_id r).sub_const s₀).mul_const (ψ' s₀))
    exact h1.congr_deriv (by ring)
  have hmin_lt : min s s₀ < max s s₀ := by
    rcases lt_or_gt_of_ne hs_ne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have hmv_g := (convex_Icc (min s s₀) (max s s₀)).norm_image_sub_le_of_norm_derivWithin_le
    (fun r _ ↦ (hg_d r).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hg_d r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hmin_lt r hr)]
      exact hψ'_sub r hr)
    ⟨min_le_right s s₀, le_max_right s s₀⟩ ⟨min_le_left s s₀, le_max_left s s₀⟩
  have hg0 : g s₀ = 0 := by simp [g]
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv_g
  have hdiv_eq : (s - s₀)⁻¹ * (ψ s - ψ s₀) + linExpDerivVal s₀ n u = (s - s₀)⁻¹ * g s := by
    have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    dsimp [g, ψ']
    field_simp [hne]
    ring
  rw [show (s - s₀)⁻¹ * ((-s) ^ n * Real.exp (-(s * u)) - (-s₀) ^ n * Real.exp (-(s₀ * u))) +
      linExpDerivVal s₀ n u = (s - s₀)⁻¹ * g s from hdiv_eq, abs_mul, abs_inv]
  have hpos : 0 < |s - s₀| := abs_pos.mpr (sub_ne_zero.mpr hs_ne)
  calc |s - s₀|⁻¹ * |g s|
      ≤ |s - s₀|⁻¹ * (M₂ * (1 + u) ^ 2 * |s - s₀| * |s - s₀|) :=
        mul_le_mul_of_nonneg_left hmv_g (inv_nonneg.mpr hpos.le)
    _ = M₂ * (1 + u) ^ 2 * |s - s₀| := by field_simp [hpos.ne']

/-- Norm bound for `iteratedFDeriv ℝ i (φ ∘ L) q` via 1D `iteratedDeriv i φ (L q)`. -/
private lemma norm_iteratedFDeriv_comp_clm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : ℕ) (q : V) :
    ‖iteratedFDeriv ℝ i (φ ∘ L) q‖ ≤ |iteratedDeriv i φ (L q)| * ‖L‖ ^ i := by
  have hi : (i : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
  rw [L.iteratedFDeriv_comp_right hφ q hi]
  have h1 := (iteratedFDeriv ℝ i φ (L q)).norm_compContinuousLinearMap_le (fun _ : Fin i ↦ L)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h1
  exact h1

/-- Local `EventuallyEq` congruence for `iteratedFDeriv ℝ n`. -/
private lemma eventuallyEq_iteratedFDeriv_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℂ} {q : V} (h : f =ᶠ[𝓝 q] g) (n : ℕ) :
    iteratedFDeriv ℝ n f q = iteratedFDeriv ℝ n g q := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  have hu : f =ᶠ[𝓝[Set.univ] q] g := by rwa [nhdsWithin_univ]
  exact (hu.iteratedFDerivWithin (𝕜 := ℝ) n).self_of_nhdsWithin (Set.mem_univ q)

private lemma vsc_iteratedFDeriv_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (q : V) : iteratedFDeriv ℝ n (0 : V → ℂ) q = 0 := by
  cases n with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_apply]; rfl
  | succ k =>
    exact congrFun
      (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := V) (Nat.succ_ne_zero k) (0 : ℂ)) q

/-- Construction of the damped off-cone Schwartz function `h_s` and its seminorm/derivative laws. -/
private def dampedOffConeSchwartz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) {δ : ℝ} (hδ : 0 < δ) (h : SchwartzMap V ℂ)
    (hsupp : ∀ q : V, h q ≠ 0 → δ ≤ 2 * Real.pi * inner ℝ q v) {s : ℝ} (hs : 0 ≤ s) :
    SchwartzMap V ℂ := by
  let u_v : V →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ v
  have hu_apply : ∀ q : V, u_v q = 2 * Real.pi * inner ℝ q v := fun q ↦ by
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply ℝ v q, real_inner_comm]
  let f_s : V → ℂ := fun q ↦ if δ / 2 < u_v q then Real.exp (-(s * u_v q)) • h q else 0
  let g_s : V → ℂ := fun q ↦ Real.exp (-(s * u_v q)) • h q
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_s :=
    ((Real.contDiff_exp.comp ((contDiff_const.mul u_v.contDiff).neg)).smul h.smooth')
  have hf_eq_g : ∀ q : V, δ / 2 < u_v q → f_s =ᶠ[𝓝 q] g_s := fun q hq ↦ by
    have hopen : IsOpen {x : V | δ / 2 < u_v x} := isOpen_lt continuous_const u_v.continuous
    filter_upwards [hopen.mem_nhds hq] with x hx
    simp [f_s, g_s, hx]
  have hf_eq_zero : ∀ q : V, u_v q < δ → f_s =ᶠ[𝓝 q] 0 := fun q hq ↦ by
    have hopen : IsOpen {x : V | u_v x < δ} := isOpen_lt u_v.continuous continuous_const
    filter_upwards [hopen.mem_nhds hq] with x hx
    have hx0 : h x = 0 := by
      by_contra hne
      have := hsupp x hne
      rw [← hu_apply x] at this
      linarith
    simp [f_s, hx0]
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_s := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : δ / 2 < u_v q
    · exact hg_cd.contDiffAt.congr_of_eventuallyEq (hf_eq_g q hq)
    · exact contDiffAt_const.congr_of_eventuallyEq (hf_eq_zero q (by linarith))
  refine ⟨f_s, hf_cd, fun k n ↦ ?_⟩
  let C_kn : ℝ := Real.exp (-(δ * s)) * (1 + s) ^ n *
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 + ‖u_v‖) ^ i *
        SchwartzMap.seminorm ℂ k (n - i) h
  refine ⟨C_kn, fun q ↦ ?_⟩
  by_cases hq : u_v q < δ
  · have h0 : iteratedFDeriv ℝ n f_s q = 0 := by
      rw [eventuallyEq_iteratedFDeriv_eq (hf_eq_zero q hq) n]
      exact vsc_iteratedFDeriv_zero n q
    rw [h0, norm_zero, mul_zero]
    dsimp [C_kn]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ by positivity)
  · have hq_ge : δ ≤ u_v q := not_lt.mp hq
    have hq_gt : δ / 2 < u_v q := by linarith
    rw [eventuallyEq_iteratedFDeriv_eq (hf_eq_g q hq_gt) n]
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ ↦ Real.exp (-(s * w))) :=
      Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)
    have hn_le : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
    have hle := norm_iteratedFDeriv_smul_le (hφ_cd.comp u_v.contDiff) h.smooth' q hn_le
    have hexp_le : Real.exp (-(s * u_v q)) ≤ Real.exp (-(δ * s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ‖q‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
          ‖iteratedFDeriv ℝ (n - i) h q‖) ≤
        Real.exp (-(δ * s)) * (1 + s) ^ n *
          ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ i * SchwartzMap.seminorm ℂ k (n - i) h) := by
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := norm_iteratedFDeriv_comp_clm_le u_v hφ_cd i q
      rw [iteratedDeriv_exp_neg_mul s i (u_v q), abs_mul, abs_pow, abs_neg,
        abs_of_nonneg hs, abs_of_pos (Real.exp_pos _)] at h1
      have hs_pow : s ^ i ≤ (1 + s) ^ n :=
        (pow_le_pow_left₀ hs (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi_le)
      have hu_pow : ‖u_v‖ ^ i ≤ (1 + ‖u_v‖) ^ i :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
      have h1' : ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ ≤
          Real.exp (-(δ * s)) * (1 + s) ^ n * (1 + ‖u_v‖) ^ i := by
        calc ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖
            ≤ s ^ i * Real.exp (-(s * u_v q)) * ‖u_v‖ ^ i := h1
          _ ≤ (1 + s) ^ n * Real.exp (-(δ * s)) * (1 + ‖u_v‖) ^ i :=
              mul_le_mul (mul_le_mul hs_pow hexp_le (Real.exp_pos _).le (by positivity))
                hu_pow (by positivity) (by positivity)
          _ = Real.exp (-(δ * s)) * (1 + s) ^ n * (1 + ‖u_v‖) ^ i := by ring
      have hsem := SchwartzMap.le_seminorm ℂ k (n - i) h q
      calc ‖q‖ ^ k * ((n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖)
          = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              (‖q‖ ^ k * ‖iteratedFDeriv ℝ (n - i) h q‖) := by ring
        _ ≤ (n.choose i : ℝ) * (Real.exp (-(δ * s)) * (1 + s) ^ n * (1 + ‖u_v‖) ^ i) *
              SchwartzMap.seminorm ℂ k (n - i) h :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) hsem
              (by positivity) (by positivity)
        _ = Real.exp (-(δ * s)) * (1 + s) ^ n *
              ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ i * SchwartzMap.seminorm ℂ k (n - i) h) := by ring
    calc ‖q‖ ^ k * ‖iteratedFDeriv ℝ n g_s q‖
        ≤ ‖q‖ ^ k * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖ :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg q) k)
      _ = ∑ i ∈ Finset.range (n + 1), ‖q‖ ^ k *
            ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1), Real.exp (-(δ * s)) * (1 + s) ^ n *
            ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ i * SchwartzMap.seminorm ℂ k (n - i) h) :=
          Finset.sum_le_sum hterm
      _ = C_kn := by dsimp [C_kn]; rw [← Finset.mul_sum]

private lemma dampedOffConeSchwartz_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) {δ : ℝ} (hδ : 0 < δ) (h : SchwartzMap V ℂ)
    (hsupp : ∀ q : V, h q ≠ 0 → δ ≤ 2 * Real.pi * inner ℝ q v) {s : ℝ} (hs : 0 ≤ s) (q : V) :
    dampedOffConeSchwartz v hδ h hsupp hs q =
      if δ / 2 < 2 * Real.pi * inner ℝ q v then
        Real.exp (-(s * (2 * Real.pi * inner ℝ q v))) • h q
      else 0 := by
  change (if δ / 2 < ((2 * Real.pi) • innerSL ℝ v) q then
      Real.exp (-(s * ((2 * Real.pi) • innerSL ℝ v) q)) • h q else 0) = _
  rw [smul_apply, smul_eq_mul, innerSL_apply_apply ℝ v q, real_inner_comm]

private lemma dampedOffConeSchwartz_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) {δ : ℝ} (hδ : 0 < δ) (h : SchwartzMap V ℂ)
    (hsupp : ∀ q : V, h q ≠ 0 → δ ≤ 2 * Real.pi * inner ℝ q v) :
    dampedOffConeSchwartz v hδ h hsupp le_rfl = h := by
  ext q
  rw [dampedOffConeSchwartz_apply]
  by_cases hq : h q = 0
  · simp [hq]
  · have hge := hsupp q hq
    have hgt : δ / 2 < 2 * Real.pi * inner ℝ q v := by linarith
    simp [hgt]

private lemma dampedOffConeSchwartz_seminorm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) {δ : ℝ} (hδ : 0 < δ) (h : SchwartzMap V ℂ)
    (hsupp : ∀ q : V, h q ≠ 0 → δ ≤ 2 * Real.pi * inner ℝ q v) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} (hs : 0 ≤ s),
      SchwartzMap.seminorm ℂ k n (dampedOffConeSchwartz v hδ h hsupp hs) ≤
        C * (1 + s) ^ n * Real.exp (-(δ * s)) := by
  let u_v : V →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ v
  have hu_apply : ∀ q : V, u_v q = 2 * Real.pi * inner ℝ q v := fun q ↦ by
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply ℝ v q, real_inner_comm]
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 + ‖u_v‖) ^ i *
      SchwartzMap.seminorm ℂ k (n - i) h
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ by positivity, fun {s} hs ↦ ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun q ↦ ?_
  let f_s := dampedOffConeSchwartz v hδ h hsupp hs
  have hf_eq_g : ∀ x : V, δ / 2 < u_v x → (f_s : V → ℂ) =ᶠ[𝓝 x]
      (fun y : V ↦ Real.exp (-(s * u_v y)) • h y) := fun x hx ↦ by
    have hopen : IsOpen {y : V | δ / 2 < u_v y} := isOpen_lt continuous_const u_v.continuous
    filter_upwards [hopen.mem_nhds hx] with y hy
    change dampedOffConeSchwartz v hδ h hsupp hs y = _
    rw [dampedOffConeSchwartz_apply, ← hu_apply y]
    simp only [hy, ↓reduceIte]
  have hf_eq_zero : ∀ x : V, u_v x < δ → (f_s : V → ℂ) =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    have hopen : IsOpen {y : V | u_v y < δ} := isOpen_lt u_v.continuous continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hy0 : h y = 0 := by
      by_contra hne
      have := hsupp y hne
      rw [← hu_apply y] at this
      linarith
    change dampedOffConeSchwartz v hδ h hsupp hs y = 0
    rw [dampedOffConeSchwartz_apply, hy0, smul_zero, ite_self]
  by_cases hq : u_v q < δ
  · have h0 : iteratedFDeriv ℝ n (f_s : V → ℂ) q = 0 := by
      rw [eventuallyEq_iteratedFDeriv_eq (hf_eq_zero q hq) n]
      exact vsc_iteratedFDeriv_zero n q
    rw [h0, norm_zero, mul_zero]
    positivity
  · have hq_ge : δ ≤ u_v q := not_lt.mp hq
    have hq_gt : δ / 2 < u_v q := by linarith
    rw [eventuallyEq_iteratedFDeriv_eq (hf_eq_g q hq_gt) n]
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ ↦ Real.exp (-(s * w))) :=
      Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)
    have hn_le : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
    have hle := norm_iteratedFDeriv_smul_le (hφ_cd.comp u_v.contDiff) h.smooth' q hn_le
    have hexp_le : Real.exp (-(s * u_v q)) ≤ Real.exp (-(δ * s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ‖q‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
          ‖iteratedFDeriv ℝ (n - i) h q‖) ≤
        ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ i * SchwartzMap.seminorm ℂ k (n - i) h) *
          (1 + s) ^ n * Real.exp (-(δ * s)) := by
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := norm_iteratedFDeriv_comp_clm_le u_v hφ_cd i q
      rw [iteratedDeriv_exp_neg_mul s i (u_v q), abs_mul, abs_pow, abs_neg,
        abs_of_nonneg hs, abs_of_pos (Real.exp_pos _)] at h1
      have hs_pow : s ^ i ≤ (1 + s) ^ n :=
        (pow_le_pow_left₀ hs (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi_le)
      have hu_pow : ‖u_v‖ ^ i ≤ (1 + ‖u_v‖) ^ i :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
      have h1' : ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ ≤
          (1 + ‖u_v‖) ^ i * (1 + s) ^ n * Real.exp (-(δ * s)) := by
        calc ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖
            ≤ s ^ i * Real.exp (-(s * u_v q)) * ‖u_v‖ ^ i := h1
          _ ≤ (1 + s) ^ n * Real.exp (-(δ * s)) * (1 + ‖u_v‖) ^ i :=
              mul_le_mul (mul_le_mul hs_pow hexp_le (Real.exp_pos _).le (by positivity))
                hu_pow (by positivity) (by positivity)
          _ = (1 + ‖u_v‖) ^ i * (1 + s) ^ n * Real.exp (-(δ * s)) := by ring
      have hsem := SchwartzMap.le_seminorm ℂ k (n - i) h q
      calc ‖q‖ ^ k * ((n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖)
          = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              (‖q‖ ^ k * ‖iteratedFDeriv ℝ (n - i) h q‖) := by ring
        _ ≤ (n.choose i : ℝ) * ((1 + ‖u_v‖) ^ i * (1 + s) ^ n * Real.exp (-(δ * s))) *
              SchwartzMap.seminorm ℂ k (n - i) h :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) hsem
              (by positivity) (by positivity)
        _ = ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ i * SchwartzMap.seminorm ℂ k (n - i) h) *
              (1 + s) ^ n * Real.exp (-(δ * s)) := by ring
    calc ‖q‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ Real.exp (-(s * u_v y)) • h y) q‖
        ≤ ‖q‖ ^ k * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖ :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg q) k)
      _ = ∑ i ∈ Finset.range (n + 1), ‖q‖ ^ k *
            ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x ↦ Real.exp (-(s * u_v x))) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ i * SchwartzMap.seminorm ℂ k (n - i) h) *
              (1 + s) ^ n * Real.exp (-(δ * s)) := Finset.sum_le_sum hterm
      _ = C * (1 + s) ^ n * Real.exp (-(δ * s)) := by
          dsimp [C]; rw [Finset.sum_mul, Finset.sum_mul]

/-- Continuity of `s ↦ dampedOffConeSchwartz ... s` at `s₀ = 0` in the Schwartz topology. -/
private lemma dampedOffConeSchwartz_tendsto_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) {δ : ℝ} (hδ : 0 < δ) (h : SchwartzMap V ℂ)
    (hsupp : ∀ q : V, h q ≠ 0 → δ ≤ 2 * Real.pi * inner ℝ q v) :
    Tendsto (fun s : ℝ ↦ if hs : 0 ≤ s then dampedOffConeSchwartz v hδ h hsupp hs else h)
      (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 h) := by
  let u_v : V →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ v
  have hu_apply : ∀ q : V, u_v q = 2 * Real.pi * inner ℝ q v := fun q ↦ by
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply ℝ v q, real_inner_comm]
  rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds _ _]
  intro ⟨k, n⟩ ε hε
  let A : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 + ‖u_v‖) ^ (i + 1) *
      (2 : ℝ) * (SchwartzMap.seminorm ℂ k (n - i) h + SchwartzMap.seminorm ℂ (k + 1) (n - i) h)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ by positivity
  have hη_pos : 0 < min 1 (ε / (A + 1)) := lt_min one_pos (div_pos hε (by linarith))
  have hmem : Set.Ico (0 : ℝ) (min 1 (ε / (A + 1))) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 :=
    Ico_mem_nhdsGE hη_pos
  filter_upwards [hmem] with s hs_mem
  have hs0 : 0 ≤ s := hs_mem.1
  have hs1 : s ≤ 1 := (hs_mem.2.trans_le (min_le_left _ _)).le
  have hs_lt : s < ε / (A + 1) := hs_mem.2.trans_le (min_le_right _ _)
  simp only [hs0, ↓reduceDIte]
  change SchwartzMap.seminorm ℂ k n (dampedOffConeSchwartz v hδ h hsupp hs0 - h) < ε
  have hbound : SchwartzMap.seminorm ℂ k n
      (dampedOffConeSchwartz v hδ h hsupp hs0 - h) ≤ A * s := by
    refine SchwartzMap.seminorm_le_bound ℂ k n _ (mul_nonneg hA_nn hs0) fun q ↦ ?_
    let f_diff : V → ℂ := fun x ↦ dampedOffConeSchwartz v hδ h hsupp hs0 x - h x
    have hf_eq_g : ∀ x : V, δ / 2 < u_v x → f_diff =ᶠ[𝓝 x]
        (fun y : V ↦ (Real.exp (-(s * u_v y)) - 1) • h y) := fun x hx ↦ by
      have hopen : IsOpen {y : V | δ / 2 < u_v y} := isOpen_lt continuous_const u_v.continuous
      filter_upwards [hopen.mem_nhds hx] with y hy
      dsimp [f_diff]
      rw [dampedOffConeSchwartz_apply, ← hu_apply y]
      simp only [hy, ↓reduceIte]
      rw [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hf_eq_zero : ∀ x : V, u_v x < δ → f_diff =ᶠ[𝓝 x] 0 := fun x hx ↦ by
      have hopen : IsOpen {y : V | u_v y < δ} := isOpen_lt u_v.continuous continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy0 : h y = 0 := by
        by_contra hne
        have := hsupp y hne
        rw [← hu_apply y] at this
        linarith
      dsimp [f_diff]
      rw [dampedOffConeSchwartz_apply, hy0, smul_zero, ite_self, sub_zero]
    by_cases hq : u_v q < δ
    · have h0 : iteratedFDeriv ℝ n f_diff q = 0 := by
        rw [eventuallyEq_iteratedFDeriv_eq (hf_eq_zero q hq) n]
        exact vsc_iteratedFDeriv_zero n q
      change ‖q‖ ^ k * ‖iteratedFDeriv ℝ n f_diff q‖ ≤ _
      rw [h0, norm_zero, mul_zero]; exact mul_nonneg hA_nn hs0
    · have hq_ge : δ ≤ u_v q := not_lt.mp hq
      have hq_gt : δ / 2 < u_v q := by linarith
      have hu_nn : 0 ≤ u_v q := by linarith
      change ‖q‖ ^ k * ‖iteratedFDeriv ℝ n f_diff q‖ ≤ _
      rw [eventuallyEq_iteratedFDeriv_eq (hf_eq_g q hq_gt) n]
      have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ ↦ Real.exp (-(s * w)) - 1) :=
        (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)).sub contDiff_const
      have hn_le : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
      have hle := norm_iteratedFDeriv_smul_le (hφ_cd.comp u_v.contDiff) h.smooth' q hn_le
      have hterm : ∀ i ∈ Finset.range (n + 1),
          ‖q‖ ^ k * ((n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-(s * u_v y)) - 1) q‖ *
            ‖iteratedFDeriv ℝ (n - i) h q‖) ≤
          ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ (i + 1) * (2 : ℝ) *
            (SchwartzMap.seminorm ℂ k (n - i) h +
              SchwartzMap.seminorm ℂ (k + 1) (n - i) h)) * s := by
        intro i hi
        have h1 := norm_iteratedFDeriv_comp_clm_le u_v hφ_cd i q
        have hd_bd : |iteratedDeriv i (fun w : ℝ ↦ Real.exp (-(s * w)) - 1) (u_v q)| ≤
            s * (1 + u_v q) := by
          cases i with
          | zero =>
            rw [iteratedDeriv_zero]
            have hle1 : Real.exp (-(s * u_v q)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have hge1 : 1 - s * u_v q ≤ Real.exp (-(s * u_v q)) := by
              have := Real.add_one_le_exp (-(s * u_v q)); linarith
            rw [abs_of_nonpos (by linarith)]
            nlinarith
          | succ j =>
            have hsub : iteratedDeriv (j + 1) (fun w : ℝ ↦ Real.exp (-(s * w)) - 1) (u_v q) =
                iteratedDeriv (j + 1) (fun w : ℝ ↦ Real.exp (-(s * w))) (u_v q) := by
              rw [iteratedDeriv_succ', iteratedDeriv_succ']
              have hder : deriv (fun w : ℝ ↦ Real.exp (-(s * w)) - 1) =
                  deriv (fun w : ℝ ↦ Real.exp (-(s * w))) := by
                funext w; exact deriv_sub_const 1
              rw [hder]
            rw [hsub, iteratedDeriv_exp_neg_mul s (j + 1) (u_v q), abs_mul, abs_pow, abs_neg,
              abs_of_nonneg hs0, abs_of_pos (Real.exp_pos _)]
            have hexp1 : Real.exp (-(s * u_v q)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have hspow : s ^ (j + 1) ≤ s := by
              rw [pow_succ']
              exact mul_le_of_le_one_right hs0 (pow_le_one₀ hs0 hs1)
            calc s ^ (j + 1) * Real.exp (-(s * u_v q))
                ≤ s * 1 := mul_le_mul hspow hexp1 (Real.exp_pos _).le hs0
              _ ≤ s * (1 + u_v q) := by nlinarith
        have huq_le : 1 + u_v q ≤ (1 + ‖u_v‖) * (1 + ‖q‖) := by
          have h1u : u_v q ≤ ‖u_v‖ * ‖q‖ := (le_abs_self _).trans (u_v.le_opNorm q)
          nlinarith [norm_nonneg u_v, norm_nonneg q]
        have hsem_q : ‖q‖ ^ k * (1 + ‖q‖) * ‖iteratedFDeriv ℝ (n - i) h q‖ ≤
            2 * (SchwartzMap.seminorm ℂ k (n - i) h +
              SchwartzMap.seminorm ℂ (k + 1) (n - i) h) := by
          have hs0' := SchwartzMap.le_seminorm ℂ k (n - i) h q
          have hs1' := SchwartzMap.le_seminorm ℂ (k + 1) (n - i) h q
          rw [pow_succ] at hs1'
          have hexp : ‖q‖ ^ k * (1 + ‖q‖) * ‖iteratedFDeriv ℝ (n - i) h q‖ =
              ‖q‖ ^ k * ‖iteratedFDeriv ℝ (n - i) h q‖ +
                ‖q‖ ^ k * ‖q‖ * ‖iteratedFDeriv ℝ (n - i) h q‖ := by ring
          rw [hexp]
          linarith [apply_nonneg (SchwartzMap.seminorm ℂ k (n - i)) h,
            apply_nonneg (SchwartzMap.seminorm ℂ (k + 1) (n - i)) h]
        have hupow : ‖u_v‖ ^ i * (1 + ‖u_v‖) ≤ (1 + ‖u_v‖) ^ (i + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i) (by positivity)
        have h1' : ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-(s * u_v y)) - 1) q‖ ≤
            s * (1 + ‖u_v‖) ^ (i + 1) * (1 + ‖q‖) := by
          calc ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-(s * u_v y)) - 1) q‖
              ≤ (s * (1 + u_v q)) * ‖u_v‖ ^ i :=
                h1.trans (mul_le_mul_of_nonneg_right hd_bd (pow_nonneg (norm_nonneg _) i))
            _ ≤ (s * ((1 + ‖u_v‖) * (1 + ‖q‖))) * ‖u_v‖ ^ i :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huq_le hs0)
                  (pow_nonneg (norm_nonneg _) i)
            _ = s * (‖u_v‖ ^ i * (1 + ‖u_v‖)) * (1 + ‖q‖) := by ring
            _ ≤ s * (1 + ‖u_v‖) ^ (i + 1) * (1 + ‖q‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupow hs0) (by positivity)
        calc ‖q‖ ^ k * ((n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-(s * u_v y)) - 1) q‖ *
                ‖iteratedFDeriv ℝ (n - i) h q‖)
            ≤ ‖q‖ ^ k * ((n.choose i : ℝ) * (s * (1 + ‖u_v‖) ^ (i + 1) * (1 + ‖q‖)) *
                ‖iteratedFDeriv ℝ (n - i) h q‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _))
                  (norm_nonneg _)) (pow_nonneg (norm_nonneg q) k)
          _ = (n.choose i : ℝ) * (1 + ‖u_v‖) ^ (i + 1) * s *
                (‖q‖ ^ k * (1 + ‖q‖) * ‖iteratedFDeriv ℝ (n - i) h q‖) := by ring
          _ ≤ (n.choose i : ℝ) * (1 + ‖u_v‖) ^ (i + 1) * s *
                (2 * (SchwartzMap.seminorm ℂ k (n - i) h +
                  SchwartzMap.seminorm ℂ (k + 1) (n - i) h)) :=
              mul_le_mul_of_nonneg_left hsem_q (by positivity)
          _ = _ := by ring
      calc ‖q‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (Real.exp (-(s * u_v y)) - 1) • h y) q‖
          ≤ ‖q‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-(s * u_v y)) - 1) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖ :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg q) k)
        _ = ∑ i ∈ Finset.range (n + 1), ‖q‖ ^ k * ((n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y ↦ Real.exp (-(s * u_v y)) - 1) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.range (n + 1),
              ((n.choose i : ℝ) * (1 + ‖u_v‖) ^ (i + 1) * (2 : ℝ) *
                (SchwartzMap.seminorm ℂ k (n - i) h +
                  SchwartzMap.seminorm ℂ (k + 1) (n - i) h)) * s := Finset.sum_le_sum hterm
        _ = A * s := by dsimp [A]; rw [Finset.sum_mul]
  have hlt : A * s < ε := by
    have h1 : A * s ≤ (A + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
    have h2 : (A + 1) * s < ε := (lt_div_iff₀' (by linarith : 0 < A + 1)).mp hs_lt
    linarith
  exact hbound.trans_lt hlt

/-- Schwartz-topology `s`-derivative of `dampedOffConeSchwartz` at every `s₀ > 0`:
    `(s - s₀)⁻¹ • (h_s - h_{s₀}) → -(2π ⟨·, v⟩) • h_{s₀}`. -/
private lemma dampedOffConeSchwartz_hasSlope_tendsto {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) {δ : ℝ} (hδ : 0 < δ) (h : SchwartzMap V ℂ)
    (hsupp : ∀ q : V, h q ≠ 0 → δ ≤ 2 * Real.pi * inner ℝ q v) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    let h' : SchwartzMap V ℂ :=
      (-(2 * Real.pi : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun q : V ↦ inner ℝ q v)
          (dampedOffConeSchwartz v hδ h hsupp hs₀.le)
    Tendsto (fun s : ℝ ↦
        if hs : 0 ≤ s then
          ((s - s₀ : ℝ)⁻¹ : ℝ) •
            (dampedOffConeSchwartz v hδ h hsupp hs - dampedOffConeSchwartz v hδ h hsupp hs₀.le)
        else h')
      (𝓝[≠] s₀) (𝓝 h') := by
  intro h'
  let u_v : V →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ v
  have hu_apply : ∀ q : V, u_v q = 2 * Real.pi * inner ℝ q v := fun q ↦ by
    rw [smul_apply, smul_eq_mul, innerSL_apply_apply ℝ v q, real_inner_comm]
  have hinner_tg : (fun q : V ↦ inner ℝ q v).HasTemperateGrowth := by
    have heq : (fun q : V ↦ inner ℝ q v) = ⇑(innerSL ℝ v) := funext fun q ↦ by
      rw [innerSL_apply_apply ℝ v q, real_inner_comm]
    rw [heq]; exact (innerSL ℝ v).hasTemperateGrowth
  have hh'_apply : ∀ q : V, h' q =
      if δ / 2 < u_v q then (-(u_v q * Real.exp (-(s₀ * u_v q)))) • h q else 0 := by
    intro q
    change (-(2 * Real.pi : ℂ)) *
        (SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ inner ℝ x v)
          (dampedOffConeSchwartz v hδ h hsupp hs₀.le) q) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hinner_tg, dampedOffConeSchwartz_apply, ← hu_apply q]
    by_cases hq : δ / 2 < u_v q
    · simp only [hq, ↓reduceIte]
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, hu_apply q]
      push_cast; ring
    · simp [hq]
  rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds _ _]
  intro ⟨k, n⟩ ε hε
  have hM_all : ∀ i : Fin (n + 1), ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ {u : ℝ}, 0 ≤ u → ∀ {s : ℝ}, |s - s₀| ≤ s₀ / 2 → s ≠ s₀ →
        |(s - s₀)⁻¹ * ((-s) ^ i.1 * Real.exp (-(s * u)) - (-s₀) ^ i.1 * Real.exp (-(s₀ * u))) +
          linExpDerivVal s₀ i.1 u| ≤ M₂ * (1 + u) ^ 2 * |s - s₀| :=
    fun i ↦ exists_second_deriv_bound_neg_pow_exp i.1 hs₀
  choose M_fn hM_nn hM_bd using hM_all
  let A : ℝ := ∑ i : Fin (n + 1), (n.choose i.1 : ℝ) * M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) *
      (4 : ℝ) * (SchwartzMap.seminorm ℂ k (n - i.1) h +
        SchwartzMap.seminorm ℂ (k + 1) (n - i.1) h +
        SchwartzMap.seminorm ℂ (k + 2) (n - i.1) h)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ by
    have := hM_nn i; positivity
  let r_ball : ℝ := min (s₀ / 2) (ε / (A + 1))
  have hr_pos : 0 < r_ball := lt_min (half_pos hs₀) (div_pos hε (by linarith))
  have hnhds : ({s₀}ᶜ ∩ Metric.ball s₀ r_ball) ∈ 𝓝[≠] s₀ :=
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds s₀ hr_pos)
  filter_upwards [hnhds] with s hs_mem
  have hs_ne : s ≠ s₀ := hs_mem.1
  have hs_dist : |s - s₀| < r_ball := by simpa [Metric.mem_ball, Real.dist_eq] using hs_mem.2
  have hs_half : |s - s₀| ≤ s₀ / 2 := (hs_dist.trans_le (min_le_left _ _)).le
  have hs_eps : |s - s₀| < ε / (A + 1) := hs_dist.trans_le (min_le_right _ _)
  have hs_nn : 0 ≤ s := by linarith [(abs_le.mp hs_half).1]
  simp only [hs_nn, ↓reduceDIte]
  let Q_s : SchwartzMap V ℂ :=
    ((s - s₀ : ℝ)⁻¹ : ℝ) •
      (dampedOffConeSchwartz v hδ h hsupp hs_nn - dampedOffConeSchwartz v hδ h hsupp hs₀.le) - h'
  change SchwartzMap.seminorm ℂ k n Q_s < ε
  have hbound : SchwartzMap.seminorm ℂ k n Q_s ≤ A * |s - s₀| := by
    refine SchwartzMap.seminorm_le_bound ℂ k n _ (mul_nonneg hA_nn (abs_nonneg _)) fun q ↦ ?_
    let φ_s : ℝ → ℝ := fun w ↦
      (s - s₀)⁻¹ * (Real.exp (-(s * w)) - Real.exp (-(s₀ * w))) + w * Real.exp (-(s₀ * w))
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_s :=
      (contDiff_const.mul ((Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)).sub
        (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)))).add
        (contDiff_id.mul (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)))
    have hQ_eq_g : ∀ x : V, δ / 2 < u_v x → (Q_s : V → ℂ) =ᶠ[𝓝 x]
        (fun y : V ↦ φ_s (u_v y) • h y) := fun x hx ↦ by
      have hopen : IsOpen {y : V | δ / 2 < u_v y} := isOpen_lt continuous_const u_v.continuous
      filter_upwards [hopen.mem_nhds hx] with y hy
      change (s - s₀)⁻¹ • (dampedOffConeSchwartz v hδ h hsupp hs_nn y -
        dampedOffConeSchwartz v hδ h hsupp hs₀.le y) - h' y = _
      rw [dampedOffConeSchwartz_apply, dampedOffConeSchwartz_apply, hh'_apply, ← hu_apply y]
      simp only [hy, ↓reduceIte]
      dsimp [φ_s]
      push_cast; ring
    have hQ_eq_zero : ∀ x : V, u_v x < δ → (Q_s : V → ℂ) =ᶠ[𝓝 x] 0 := fun x hx ↦ by
      have hopen : IsOpen {y : V | u_v y < δ} := isOpen_lt u_v.continuous continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy0 : h y = 0 := by
        by_contra hne
        have := hsupp y hne
        rw [← hu_apply y] at this
        linarith
      change (s - s₀)⁻¹ • (dampedOffConeSchwartz v hδ h hsupp hs_nn y -
        dampedOffConeSchwartz v hδ h hsupp hs₀.le y) - h' y = 0
      rw [dampedOffConeSchwartz_apply, dampedOffConeSchwartz_apply, hh'_apply, hy0]
      simp
    by_cases hq : u_v q < δ
    · have h0 : iteratedFDeriv ℝ n (Q_s : V → ℂ) q = 0 := by
        rw [eventuallyEq_iteratedFDeriv_eq (hQ_eq_zero q hq) n]
        exact vsc_iteratedFDeriv_zero n q
      rw [h0, norm_zero, mul_zero]; exact mul_nonneg hA_nn (abs_nonneg _)
    · have hq_ge : δ ≤ u_v q := not_lt.mp hq
      have hq_gt : δ / 2 < u_v q := by linarith
      have hu_nn : 0 ≤ u_v q := by linarith
      rw [eventuallyEq_iteratedFDeriv_eq (hQ_eq_g q hq_gt) n]
      have hn_le : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
      have hle := norm_iteratedFDeriv_smul_le (hφ_cd.comp u_v.contDiff) h.smooth' q hn_le
      have hiter_φ : ∀ i : ℕ, ∀ w : ℝ, iteratedDeriv i φ_s w =
          (s - s₀)⁻¹ * ((-s) ^ i * Real.exp (-(s * w)) - (-s₀) ^ i * Real.exp (-(s₀ * w))) +
            linExpDerivVal s₀ i w := fun i w ↦ by
        have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.exp (-(s * t))) :=
          Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)
        have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.exp (-(s₀ * t))) :=
          Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg)
        have hcd3 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t * Real.exp (-(s₀ * t))) :=
          contDiff_id.mul hcd2
        have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
            (s - s₀)⁻¹ * (Real.exp (-(s * t)) - Real.exp (-(s₀ * t)))) :=
          contDiff_const.mul (hcd1.sub hcd2)
        have hi_le : (i : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) := by
          exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)
        have hadd := iteratedDeriv_fun_add (n := i) (x := w) (hsub.contDiffAt.of_le hi_le)
          (hcd3.contDiffAt.of_le hi_le)
        have hcm := iteratedDeriv_const_mul (n := i) (x := w) (s - s₀)⁻¹
          ((hcd1.sub hcd2).contDiffAt.of_le hi_le)
        have hsb := iteratedDeriv_fun_sub (n := i) (x := w) (hcd1.contDiffAt.of_le hi_le)
          (hcd2.contDiffAt.of_le hi_le)
        change iteratedDeriv i (fun t ↦ (s - s₀)⁻¹ * (Real.exp (-(s * t)) - Real.exp (-(s₀ * t))) +
          t * Real.exp (-(s₀ * t))) w = _
        rw [hadd, hcm, hsb, iteratedDeriv_exp_neg_mul s i w, iteratedDeriv_exp_neg_mul s₀ i w,
          iteratedDeriv_mul_exp_neg_mul s₀ i w]
      have hsum_fin : (∑ i ∈ Finset.range (n + 1), ‖q‖ ^ k *
            ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ φ_s (u_v y)) q‖ *
              ‖iteratedFDeriv ℝ (n - i) h q‖)) =
          ∑ i : Fin (n + 1), ‖q‖ ^ k *
            ((n.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fun y ↦ φ_s (u_v y)) q‖ *
              ‖iteratedFDeriv ℝ (n - i.1) h q‖) := (Fin.sum_univ_eq_sum_range _ (n + 1)).symm
      have hterm : ∀ i : Fin (n + 1),
          ‖q‖ ^ k * ((n.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fun y ↦ φ_s (u_v y)) q‖ *
            ‖iteratedFDeriv ℝ (n - i.1) h q‖) ≤
          ((n.choose i.1 : ℝ) * M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) * (4 : ℝ) *
            (SchwartzMap.seminorm ℂ k (n - i.1) h +
              SchwartzMap.seminorm ℂ (k + 1) (n - i.1) h +
              SchwartzMap.seminorm ℂ (k + 2) (n - i.1) h)) * |s - s₀| := by
        intro i
        have h1 := norm_iteratedFDeriv_comp_clm_le u_v hφ_cd i.1 q
        rw [hiter_φ i.1 (u_v q)] at h1
        have hm := hM_bd i hu_nn hs_half hs_ne
        have huq_le : 1 + u_v q ≤ (1 + ‖u_v‖) * (1 + ‖q‖) := by
          have h1u : u_v q ≤ ‖u_v‖ * ‖q‖ := (le_abs_self _).trans (u_v.le_opNorm q)
          nlinarith [norm_nonneg u_v, norm_nonneg q]
        have huq_sq : (1 + u_v q) ^ 2 ≤ (1 + ‖u_v‖) ^ 2 * (1 + ‖q‖) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) huq_le 2
        have hupow : (1 + ‖u_v‖) ^ 2 * ‖u_v‖ ^ i.1 ≤ (1 + ‖u_v‖) ^ (i.1 + 2) := by
          rw [pow_add, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i.1) (by positivity)
        have h1' : ‖iteratedFDeriv ℝ i.1 (fun y ↦ φ_s (u_v y)) q‖ ≤
            M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) * (1 + ‖q‖) ^ 2 * |s - s₀| := by
          have := hM_nn i
          calc ‖iteratedFDeriv ℝ i.1 (fun y ↦ φ_s (u_v y)) q‖
              ≤ (M_fn i * (1 + u_v q) ^ 2 * |s - s₀|) * ‖u_v‖ ^ i.1 :=
                h1.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (norm_nonneg _) i.1))
            _ ≤ (M_fn i * ((1 + ‖u_v‖) ^ 2 * (1 + ‖q‖) ^ 2) * |s - s₀|) * ‖u_v‖ ^ i.1 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huq_sq (hM_nn i))
                    (abs_nonneg _)) (pow_nonneg (norm_nonneg _) i.1)
            _ = M_fn i * ((1 + ‖u_v‖) ^ 2 * ‖u_v‖ ^ i.1) * (1 + ‖q‖) ^ 2 * |s - s₀| := by ring
            _ ≤ M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) * (1 + ‖q‖) ^ 2 * |s - s₀| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupow (hM_nn i))
                    (by positivity)) (abs_nonneg _)
        have hsem_q : ‖q‖ ^ k * (1 + ‖q‖) ^ 2 * ‖iteratedFDeriv ℝ (n - i.1) h q‖ ≤
            4 * (SchwartzMap.seminorm ℂ k (n - i.1) h +
              SchwartzMap.seminorm ℂ (k + 1) (n - i.1) h +
              SchwartzMap.seminorm ℂ (k + 2) (n - i.1) h) := by
          have hs0' := SchwartzMap.le_seminorm ℂ k (n - i.1) h q
          have hs1' := SchwartzMap.le_seminorm ℂ (k + 1) (n - i.1) h q
          have hs2' := SchwartzMap.le_seminorm ℂ (k + 2) (n - i.1) h q
          rw [pow_succ] at hs1'
          rw [show k + 2 = k + 1 + 1 from rfl, pow_succ, pow_succ] at hs2'
          have hexp : ‖q‖ ^ k * (1 + ‖q‖) ^ 2 * ‖iteratedFDeriv ℝ (n - i.1) h q‖ =
              ‖q‖ ^ k * ‖iteratedFDeriv ℝ (n - i.1) h q‖ +
                2 * (‖q‖ ^ k * ‖q‖ * ‖iteratedFDeriv ℝ (n - i.1) h q‖) +
                ‖q‖ ^ k * ‖q‖ * ‖q‖ * ‖iteratedFDeriv ℝ (n - i.1) h q‖ := by ring
          rw [hexp]
          linarith [apply_nonneg (SchwartzMap.seminorm ℂ k (n - i.1)) h,
            apply_nonneg (SchwartzMap.seminorm ℂ (k + 1) (n - i.1)) h,
            apply_nonneg (SchwartzMap.seminorm ℂ (k + 2) (n - i.1)) h]
        have := hM_nn i
        calc ‖q‖ ^ k * ((n.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fun y ↦ φ_s (u_v y)) q‖ *
                ‖iteratedFDeriv ℝ (n - i.1) h q‖)
            ≤ ‖q‖ ^ k * ((n.choose i.1 : ℝ) *
                (M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) * (1 + ‖q‖) ^ 2 * |s - s₀|) *
                ‖iteratedFDeriv ℝ (n - i.1) h q‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _))
                  (norm_nonneg _)) (pow_nonneg (norm_nonneg q) k)
          _ = (n.choose i.1 : ℝ) * M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) * |s - s₀| *
                (‖q‖ ^ k * (1 + ‖q‖) ^ 2 * ‖iteratedFDeriv ℝ (n - i.1) h q‖) := by ring
          _ ≤ (n.choose i.1 : ℝ) * M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) * |s - s₀| *
                (4 * (SchwartzMap.seminorm ℂ k (n - i.1) h +
                  SchwartzMap.seminorm ℂ (k + 1) (n - i.1) h +
                  SchwartzMap.seminorm ℂ (k + 2) (n - i.1) h)) :=
              mul_le_mul_of_nonneg_left hsem_q (by positivity)
          _ = _ := by ring
      calc ‖q‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ φ_s (u_v y) • h y) q‖
          ≤ ‖q‖ ^ k * ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ φ_s (u_v y)) q‖ *
                ‖iteratedFDeriv ℝ (n - i) h q‖ :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg q) k)
        _ = ∑ i ∈ Finset.range (n + 1), ‖q‖ ^ k *
              ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ φ_s (u_v y)) q‖ *
                ‖iteratedFDeriv ℝ (n - i) h q‖) := Finset.mul_sum _ _ _
        _ = ∑ i : Fin (n + 1), ‖q‖ ^ k *
              ((n.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fun y ↦ φ_s (u_v y)) q‖ *
                ‖iteratedFDeriv ℝ (n - i.1) h q‖) := hsum_fin
        _ ≤ ∑ i : Fin (n + 1),
              ((n.choose i.1 : ℝ) * M_fn i * (1 + ‖u_v‖) ^ (i.1 + 2) * (4 : ℝ) *
                (SchwartzMap.seminorm ℂ k (n - i.1) h +
                  SchwartzMap.seminorm ℂ (k + 1) (n - i.1) h +
                  SchwartzMap.seminorm ℂ (k + 2) (n - i.1) h)) * |s - s₀| :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = A * |s - s₀| := by dsimp [A]; rw [Finset.sum_mul]
  have hlt : A * |s - s₀| < ε := by
    have h1 : A * |s - s₀| ≤ (A + 1) * |s - s₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (A + 1) * |s - s₀| < ε := (lt_div_iff₀' (by linarith : 0 < A + 1)).mp hs_eps
    linarith
  exact hbound.trans_lt hlt

/-- **Unified All-Arity Weighted Vladimirov–Paley–Wiener Spectrum Theorem:**
    For any `m : ℕ`, holomorphic `T` on `ForwardTubeSet m` with global `HasTubePolyBound m T`,
    cone vector `η ∈ ForwardCone4D`, nonnegative weights `α : Fin m → ℝ`, `δ > 0`, and
    `F : 𝓢(SpacetimeN (m + 1), ℂ)` whose Fourier transform vanishes on the open half-space
    `{q | 2π ⟨q, toEucN (m + 1) (weightShiftVec m α η)⟩ < δ}`,
    `tubeBoundaryWightman T ... F = 0`. -/
private theorem tubeBoundaryWightman_eq_zero_of_weightFourier_offCone
    {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j)
    {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp : ∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
      δ ≤ 2 * Real.pi * inner ℝ q (toEucN (m + 1) (weightShiftVec m α η))) :
    tubeBoundaryWightman T hT_holo hT_poly η hη F = 0 := by
  let V := EuclideanSpace ℝ (Fin (m + 1) × Fin 4)
  let v_s : SpacetimeN (m + 1) := weightShiftVec m α η
  let v_e : V := toEucN (m + 1) v_s
  let h : SchwartzMap V ℂ :=
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F)
  let invCLM : SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := V))) ∘L
      (SchwartzMap.fourierTransformCLM ℂ)
  let L_inv : SchwartzMap V ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1))).comp invCLM
  have hL_apply : ∀ g : SchwartzMap V ℂ,
      L_inv g = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)) (𝓕⁻ g) :=
    fun _ ↦ rfl
  have hL_h : L_inv h = F := by
    rw [hL_apply]
    dsimp [h]
    rw [FourierTransform.fourierInv_fourier_eq]
    ext x
    simp
  have hderiv_L : ∀ g : SchwartzMap V ℂ,
      L_inv ((-(2 * Real.pi : ℂ)) •
        SchwartzMap.smulLeftCLM ℂ (fun q : V ↦ inner ℝ q v_e) g) =
        Complex.I • weightDerivCLM m α η (L_inv g) := by
    intro g
    have hmul_eq : (-(2 * Real.pi : ℂ)) •
          SchwartzMap.smulLeftCLM ℂ (fun q : V ↦ inner ℝ q v_e) g =
        Complex.I • ((2 * Real.pi * Complex.I) •
          SchwartzMap.smulLeftCLM ℂ (fun q : V ↦ inner ℝ q v_e) g) := by
      rw [smul_smul]
      congr 1
      linear_combination -(2 * (Real.pi : ℂ)) * Complex.I_sq
    rw [hmul_eq, map_smul, hL_apply, ← SchwartzMap.lineDerivOp_fourierInv_eq g v_e]
    congr 1
    ext x
    change (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1))
        (LineDeriv.lineDerivOp v_e (𝓕⁻ g))) x =
      weightDerivCLM m α η (L_inv g) x
    have hcomp_ld := SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ v_s (toEucN (m + 1))
      (𝓕⁻ g)
    have hld_eq : LineDeriv.lineDerivOp v_s (L_inv g) =
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1))
          (LineDeriv.lineDerivOp v_e (𝓕⁻ g)) := by
      simpa [hL_apply, v_e] using hcomp_ld
    rw [← hld_eq]
    exact (SchwartzMap.lineDerivOp_apply_eq_fderiv v_s (L_inv g) x).trans rfl
  -- Show `tubePairing m T η ε F = 0` for EVERY `ε > 0`
  have hpair_zero : ∀ ε : ℝ, 0 < ε → tubePairing m T η ε F = 0 := by
    intro ε hε
    obtain ⟨C, M, p, hC, hB⟩ := hT_poly
    let F_s : ℝ → SchwartzMap (SpacetimeN (m + 1)) ℂ := fun s ↦
      if hs : 0 ≤ s then L_inv (dampedOffConeSchwartz v_e hδ h hsupp hs) else F
    let J : ℝ → ℂ := fun s ↦ tubePairingWeight m T η ε α s (F_s s)
    have hJ0 : J 0 = tubePairing m T η ε F := by
      dsimp [J, F_s, tubePairingWeight, tubePairing]
      rw [dite_eq_left le_rfl, dampedOffConeSchwartz_zero, hL_h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [minkowskiTubeDiffWeight_zero]
    -- Uniform seminorm bound on `L_inv`
    let deg : ℕ := 4 * (m + 1) + 1
    let K : ℕ := deg + m * M
    let q_K : Seminorm ℂ (SchwartzMap (SpacetimeN (m + 1)) ℂ) :=
      (Finset.Iic ((K, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
    have hqK_cont : Continuous q_K := by
      have hsub : ∀ s : Finset (ℕ × ℕ),
          Continuous (fun G ↦
            (s.sup (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)) G) := by
        intro s
        classical
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sup_empty, Seminorm.coe_bot, Pi.zero_apply]
          exact continuous_const
        | @insert a s _ ih =>
          simp_rw [Finset.sup_insert, Seminorm.sup_apply]
          exact ((schwartz_withSeminorms ℂ (SpacetimeN (m + 1)) ℂ).continuous_seminorm a).max ih
      exact hsub _
    let A_max : ℝ := 1 + ∑ j : Fin m, α j
    have hA_pos : 0 < A_max := by
      have : 0 ≤ ∑ j : Fin m, α j := Finset.sum_nonneg fun j _ ↦ hα j
      dsimp [A_max]; linarith
    have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
    let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
    have hIdeg_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    let B_wt : ℝ → ℝ := fun s ↦ C * (2 + (ε + s * A_max) * ‖η‖) ^ (m * M) *
        ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ K * I_deg
    have hB_wt_mono : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → B_wt s₁ ≤ B_wt s₂ :=
      fun {s₁ s₂} hs₁ hle ↦ by
      dsimp [B_wt]
      have hbase : 2 + (ε + s₁ * A_max) * ‖η‖ ≤ 2 + (ε + s₂ * A_max) * ‖η‖ := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle hA_pos.le) (norm_nonneg η)
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hbase (m * M)) hC)
            (by positivity)) (by positivity)) hIdeg_nn
    have hpair_bd : ∀ {s : ℝ} (hs : 0 ≤ s) (G : SchwartzMap (SpacetimeN (m + 1)) ℂ),
        ‖tubePairingWeight m T η ε α s G‖ ≤ B_wt s * q_K G :=
      fun hs G ↦ norm_tubePairingWeight_le hC hB hη hε hα hs G
    have hpair_sub : ∀ {s : ℝ} (hs : 0 ≤ s) (G₁ G₂ : SchwartzMap (SpacetimeN (m + 1)) ℂ),
        tubePairingWeight m T η ε α s G₁ - tubePairingWeight m T η ε α s G₂ =
          tubePairingWeight m T η ε α s (G₁ - G₂) := fun hs G₁ G₂ ↦ by
      unfold tubePairingWeight
      rw [← integral_sub
        (integrable_tubePairingWeight hT_holo.continuousOn ⟨C, M, p, hC, hB⟩ hη hε hα hs G₁)
        (integrable_tubePairingWeight hT_holo.continuousOn ⟨C, M, p, hC, hB⟩ hη hε hα hs G₂)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change G₁ x * _ - G₂ x * _ = (G₁ x - G₂ x) * _
      ring
    have hpair_smul : ∀ {s : ℝ} (c : ℂ) (G : SchwartzMap (SpacetimeN (m + 1)) ℂ),
        tubePairingWeight m T η ε α s (c • G) = c * tubePairingWeight m T η ε α s G := fun c G ↦ by
      unfold tubePairingWeight
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change (c * G x) * _ = c * (G x * _)
      ring
    -- 1. Continuity of `J` at `s = 0` from the right
    have hJ_cont0 : ContinuousWithinAt J (Set.Ici (0 : ℝ)) 0 := by
      have hF_tend : Tendsto F_s (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 F) := by
        have ht := (L_inv.continuous.tendsto h).comp
          (dampedOffConeSchwartz_tendsto_zero v_e hδ h hsupp)
        rw [hL_h] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
        simp [F_s, hs]
      have h1 : Tendsto (fun s : ℝ ↦ tubePairingWeight m T η ε α s F)
          (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 (J 0)) := by
        rw [hJ0]
        have hd := (hasDerivAt_tubePairingWeight hT_holo ⟨C, M, p, hC, hB⟩ hη hε hα
          le_rfl F).continuousAt
        have h0 : tubePairingWeight m T η ε α 0 F = tubePairing m T η ε F := by
          unfold tubePairingWeight tubePairing
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [minkowskiTubeDiffWeight_zero]
        rw [← h0]
        exact hd.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ ↦ J s - tubePairingWeight m T η ε α s F)
          (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun s ↦ B_wt 1 * q_K (F_s s - F)) ?_ ?_
        · filter_upwards [Ico_mem_nhdsGE one_pos] with s hs_mem
          rw [hpair_sub hs_mem.1]
          exact (hpair_bd hs_mem.1 _).trans
            (mul_le_mul_of_nonneg_right (hB_wt_mono hs_mem.1 hs_mem.2.le) (apply_nonneg q_K _))
        · have hq0 : Tendsto (fun s ↦ B_wt 1 * q_K (F_s s - F)) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 0) := by
            have hsub0 : Tendsto (fun s ↦ F_s s - F) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 0) := by
              have h := hF_tend.sub (tendsto_const_nhds (x := F))
              rwa [sub_self] at h
            have ht := (hqK_cont.tendsto (0 : SchwartzMap (SpacetimeN (m + 1)) ℂ)).comp hsub0
            rw [map_zero] at ht
            have hm := ht.const_mul (B_wt 1)
            rwa [mul_zero] at hm
          exact hq0
      have hsum := h1.add h2
      rw [add_zero] at hsum
      exact hsum.congr fun s ↦ by ring
    -- 2. `HasDerivAt J 0 s₀` at every `s₀ > 0`
    have hJ_deriv : ∀ s₀ : ℝ, 0 < s₀ → HasDerivAt J 0 s₀ := by
      intro s₀ hs₀
      rw [hasDerivAt_iff_tendsto_slope]
      let h' : SchwartzMap V ℂ :=
        (-(2 * Real.pi : ℂ)) •
          SchwartzMap.smulLeftCLM ℂ (fun q : V ↦ inner ℝ q v_e)
            (dampedOffConeSchwartz v_e hδ h hsupp hs₀.le)
      let G₀ : SchwartzMap (SpacetimeN (m + 1)) ℂ := L_inv h'
      have hG₀_eq : G₀ = Complex.I • weightDerivCLM m α η (F_s s₀) := by
        dsimp [G₀, h', F_s]
        rw [dite_eq_left hs₀.le]
        exact hderiv_L (dampedOffConeSchwartz v_e hδ h hsupp hs₀.le)
      -- First term: `tubePairingWeight` derivative wrt `s`
      have hd1 := hasDerivAt_iff_tendsto_slope.mp
        (hasDerivAt_tubePairingWeight hT_holo ⟨C, M, p, hC, hB⟩ hη hε hα hs₀.le (F_s s₀))
      -- Second term: Schwartz difference quotient converges to `G₀`
      have hQ_tend : Tendsto (fun s : ℝ ↦
            if _hs : 0 ≤ s then ((s - s₀ : ℝ)⁻¹ : ℝ) • (F_s s - F_s s₀) else G₀)
          (𝓝[≠] s₀) (𝓝 G₀) := by
        have ht := (L_inv.continuous.tendsto h').comp
          (dampedOffConeSchwartz_hasSlope_tendsto v_e hδ h hsupp hs₀)
        refine ht.congr' ?_
        filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds hs₀)] with s hs_mem
        have hs0 : 0 ≤ s := hs_mem.2.le
        dsimp only [Function.comp_apply, F_s]
        simp only [hs0, hs₀.le, ↓reduceDIte]
        have hsmul1 : ((s - s₀ : ℝ)⁻¹ : ℝ) •
            (dampedOffConeSchwartz v_e hδ h hsupp hs0 -
              dampedOffConeSchwartz v_e hδ h hsupp hs₀.le) =
            (((s - s₀ : ℝ)⁻¹ : ℝ) : ℂ) •
            (dampedOffConeSchwartz v_e hδ h hsupp hs0 -
              dampedOffConeSchwartz v_e hδ h hsupp hs₀.le) := by
          ext x; exact Complex.real_smul
        have hsmul2 : ((s - s₀ : ℝ)⁻¹ : ℝ) •
            (L_inv (dampedOffConeSchwartz v_e hδ h hsupp hs0) -
              L_inv (dampedOffConeSchwartz v_e hδ h hsupp hs₀.le)) =
            (((s - s₀ : ℝ)⁻¹ : ℝ) : ℂ) •
            (L_inv (dampedOffConeSchwartz v_e hδ h hsupp hs0) -
              L_inv (dampedOffConeSchwartz v_e hδ h hsupp hs₀.le)) := by
          ext x; exact Complex.real_smul
        rw [hsmul1, hsmul2, map_smul, map_sub]
      have hd2_base : Tendsto (fun s : ℝ ↦ tubePairingWeight m T η ε α s G₀)
          (𝓝[≠] s₀) (𝓝 (tubePairingWeight m T η ε α s₀ G₀)) :=
        ((hasDerivAt_tubePairingWeight hT_holo ⟨C, M, p, hC, hB⟩ hη hε hα
          hs₀.le G₀).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hd2_err : Tendsto (fun s : ℝ ↦
            tubePairingWeight m T η ε α s (((s - s₀ : ℝ)⁻¹ : ℝ) • (F_s s - F_s s₀)) -
              tubePairingWeight m T η ε α s G₀)
          (𝓝[≠] s₀) (𝓝 0) := by
        refine squeeze_zero_norm'
          (a := fun s ↦ B_wt (s₀ + 1) *
            q_K ((if _hs : 0 ≤ s then ((s - s₀ : ℝ)⁻¹ : ℝ) • (F_s s - F_s s₀) else G₀) - G₀))
          ?_ ?_
        · filter_upwards [inter_mem_nhdsWithin _
            (Metric.ball_mem_nhds s₀ (lt_min hs₀ one_pos))] with s hs_mem
          have hball : |s - s₀| < min s₀ 1 := by
            simpa [Metric.mem_ball, Real.dist_eq] using hs_mem.2
          have hs_nn : 0 ≤ s := by
            have := (abs_lt.mp hball).1
            linarith [min_le_left s₀ 1]
          have hs_le : s ≤ s₀ + 1 := by
            have := (abs_lt.mp hball).2
            linarith [min_le_right s₀ 1]
          rw [dite_eq_left hs_nn, hpair_sub hs_nn]
          exact (hpair_bd hs_nn _).trans
            (mul_le_mul_of_nonneg_right (hB_wt_mono hs_nn hs_le) (apply_nonneg q_K _))
        · have hsub0 : Tendsto (fun s ↦
              (if _hs : 0 ≤ s then ((s - s₀ : ℝ)⁻¹ : ℝ) • (F_s s - F_s s₀) else G₀) - G₀)
              (𝓝[≠] s₀) (𝓝 0) := by
            have h := hQ_tend.sub (tendsto_const_nhds (x := G₀))
            rwa [sub_self] at h
          have ht := (hqK_cont.tendsto (0 : SchwartzMap (SpacetimeN (m + 1)) ℂ)).comp hsub0
          rw [map_zero] at ht
          have hm := ht.const_mul (B_wt (s₀ + 1))
          rwa [mul_zero] at hm
      have hd2 : Tendsto (fun s : ℝ ↦
            tubePairingWeight m T η ε α s (((s - s₀ : ℝ)⁻¹ : ℝ) • (F_s s - F_s s₀)))
          (𝓝[≠] s₀)
          (𝓝 (Complex.I * tubePairingWeight m T η ε α s₀ (weightDerivCLM m α η (F_s s₀)))) := by
        have hsum := hd2_base.add hd2_err
        rw [add_zero, hG₀_eq, hpair_smul] at hsum
        exact hsum.congr fun s ↦ by ring
      have htot := hd1.add hd2
      rw [neg_mul, neg_add_cancel] at htot
      refine htot.congr' ?_
      filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds hs₀)] with s hs_mem
      have hs_nn : 0 ≤ s := hs_mem.2.le
      dsimp [slope, vsub_eq_sub, J]
      have hsm : ((s - s₀)⁻¹ : ℝ) • (F_s s - F_s s₀) =
          (((s - s₀)⁻¹ : ℝ) : ℂ) • (F_s s - F_s s₀) := by
        ext x; simp [Complex.real_smul]
      rw [hsm, hpair_smul, ← hpair_sub hs_nn]
      ring
    -- 3. `J` is constant on `[0, ∞)`
    have hJ_const : ∀ s : ℝ, 0 ≤ s → J s = J 0 := by
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rfl
      · have hcont : ContinuousOn J (Set.Icc 0 s) := fun t ht ↦ by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · exact hJ_cont0.mono fun x hx ↦ hx.1
          · exact (hJ_deriv t ht_pos).continuousAt.continuousWithinAt
        have hre_eq : (J s).re = (J 0).re := by
          obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (J t).re)
            (fun _ ↦ (0 : ℝ)) hs_pos
            (Complex.continuous_re.comp_continuousOn hcont)
            (fun t ht ↦ by
              have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hJ_deriv t ht.1)
              rw [map_zero] at h
              exact h)
          have : (J s).re - (J 0).re = 0 := by
            have := (div_eq_iff (sub_ne_zero.mpr hs_pos.ne')).mp hslope.symm
            rwa [zero_mul] at this
          linarith
        have him_eq : (J s).im = (J 0).im := by
          obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (J t).im)
            (fun _ ↦ (0 : ℝ)) hs_pos
            (Complex.continuous_im.comp_continuousOn hcont)
            (fun t ht ↦ by
              have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hJ_deriv t ht.1)
              rw [map_zero] at h
              exact h)
          have : (J s).im - (J 0).im = 0 := by
            have := (div_eq_iff (sub_ne_zero.mpr hs_pos.ne')).mp hslope.symm
            rwa [zero_mul] at this
          linarith
        exact Complex.ext hre_eq him_eq
    -- 4. Let `s → +∞`: exponential decay of `h_s` beats polynomial growth of `B_wt s`!
    obtain ⟨sf, C_L, -, hL_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ)
      (q_K.comp L_inv.toLinearMap) (hqK_cont.comp L_inv.continuous)
    have hsf_bd : ∀ i : ℕ × ℕ, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ {s : ℝ} (hs : 0 ≤ s),
        SchwartzMap.seminorm ℂ i.1 i.2 (dampedOffConeSchwartz v_e hδ h hsupp hs) ≤
          C_i * (1 + s) ^ i.2 * Real.exp (-(δ * s)) :=
      fun i ↦ dampedOffConeSchwartz_seminorm_le v_e hδ h hsupp i.1 i.2
    choose C_fn hC_fn_nn hC_fn_bd using hsf_bd
    let N_sf : ℕ := sf.sup Prod.snd
    let C_sf : ℝ := ∑ i ∈ sf, C_fn i
    have hCsf_nn : 0 ≤ C_sf := Finset.sum_nonneg fun i _ ↦ hC_fn_nn i
    have hq_exp : ∀ {s : ℝ} (hs : 0 ≤ s),
        q_K (F_s s) ≤ ((C_L : ℝ) * C_sf) * (1 + s) ^ N_sf * Real.exp (-(δ * s)) := by
      intro s hs
      dsimp [F_s]; rw [dite_eq_left hs]
      have h1 : q_K (L_inv (dampedOffConeSchwartz v_e hδ h hsupp hs)) ≤
          (C_L : ℝ) * (sf.sup (schwartzSeminormFamily ℂ V ℂ))
            (dampedOffConeSchwartz v_e hδ h hsupp hs) := by
        have h0 := hL_bd (dampedOffConeSchwartz v_e hδ h hsupp hs)
        change q_K (L_inv (dampedOffConeSchwartz v_e hδ h hsupp hs)) ≤
          (C_L : ℝ) * (sf.sup (schwartzSeminormFamily ℂ V ℂ))
            (dampedOffConeSchwartz v_e hδ h hsupp hs) at h0
        exact h0
      have hsup : (sf.sup (schwartzSeminormFamily ℂ V ℂ))
            (dampedOffConeSchwartz v_e hδ h hsupp hs) ≤
          C_sf * (1 + s) ^ N_sf * Real.exp (-(δ * s)) := by
        refine Seminorm.finset_sup_apply_le (by positivity) fun i hi ↦ ?_
        have hi_le : i.2 ≤ N_sf := Finset.le_sup (f := Prod.snd) hi
        have hCi_le : C_fn i ≤ C_sf :=
          Finset.single_le_sum (fun j _ ↦ hC_fn_nn j) hi
        calc SchwartzMap.seminorm ℂ i.1 i.2 (dampedOffConeSchwartz v_e hδ h hsupp hs)
            ≤ C_fn i * (1 + s) ^ i.2 * Real.exp (-(δ * s)) := hC_fn_bd i hs
          _ ≤ C_sf * (1 + s) ^ N_sf * Real.exp (-(δ * s)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hCi_le (pow_le_pow_right₀ (by linarith) hi_le)
                  (by positivity) hCsf_nn) (Real.exp_pos _).le
      exact h1.trans (by
        calc (C_L : ℝ) * _ ≤ (C_L : ℝ) * (C_sf * (1 + s) ^ N_sf * Real.exp (-(δ * s))) :=
              mul_le_mul_of_nonneg_left hsup C_L.coe_nonneg
          _ = ((C_L : ℝ) * C_sf) * (1 + s) ^ N_sf * Real.exp (-(δ * s)) := by ring)
    let B_poly : ℝ := C * (2 + (ε + A_max) * ‖η‖) ^ (m * M) *
        ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ K * I_deg
    have hB_poly_le : ∀ {s : ℝ}, 0 ≤ s → B_wt s ≤ B_poly * (1 + s) ^ (m * M) := fun {s} hs ↦ by
      dsimp [B_wt, B_poly]
      have hbase : 2 + (ε + s * A_max) * ‖η‖ ≤ (2 + (ε + A_max) * ‖η‖) * (1 + s) := by
        have h1 : 0 ≤ (2 + ε * ‖η‖) * s := by positivity
        have h2 : 0 ≤ A_max * ‖η‖ := by positivity
        nlinarith
      have hpow : (2 + (ε + s * A_max) * ‖η‖) ^ (m * M) ≤
          (2 + (ε + A_max) * ‖η‖) ^ (m * M) * (1 + s) ^ (m * M) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase (m * M)
      calc C * (2 + (ε + s * A_max) * ‖η‖) ^ (m * M) *
              ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ K * I_deg
          ≤ C * ((2 + (ε + A_max) * ‖η‖) ^ (m * M) * (1 + s) ^ (m * M)) *
              ((ε / 2) * coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ K * I_deg :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow hC) (by positivity)) (by positivity)) hIdeg_nn
        _ = _ := by ring
    let P_deg : ℕ := m * M + N_sf
    let C_all : ℝ := B_poly * ((C_L : ℝ) * C_sf) * Real.exp δ * (δ⁻¹) ^ P_deg
    have hJ0_le : ∀ s : ℝ, 0 ≤ s →
        ‖J 0‖ ≤ C_all * ((δ * (1 + s)) ^ P_deg * Real.exp (-(δ * (1 + s)))) := by
      intro s hs
      rw [← hJ_const s hs]
      have h1 := hpair_bd hs (F_s s)
      have h2 := hB_poly_le hs
      have h3 := hq_exp hs
      have h4 : ‖J s‖ ≤ B_poly * ((C_L : ℝ) * C_sf) * (1 + s) ^ P_deg * Real.exp (-(δ * s)) := by
        calc ‖J s‖ ≤ B_wt s * q_K (F_s s) := h1
          _ ≤ (B_poly * (1 + s) ^ (m * M)) *
                (((C_L : ℝ) * C_sf) * (1 + s) ^ N_sf * Real.exp (-(δ * s))) :=
              mul_le_mul h2 h3 (apply_nonneg q_K _) (by dsimp [B_poly]; positivity)
          _ = B_poly * ((C_L : ℝ) * C_sf) *
                ((1 + s) ^ (m * M) * (1 + s) ^ N_sf) * Real.exp (-(δ * s)) := by ring
          _ = B_poly * ((C_L : ℝ) * C_sf) * (1 + s) ^ P_deg * Real.exp (-(δ * s)) := by
              rw [← pow_add]
      refine h4.trans_eq ?_
      have hexp_eq : Real.exp δ * Real.exp (-(δ * (1 + s))) = Real.exp (-(δ * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow_eq : (δ⁻¹) ^ P_deg * (δ * (1 + s)) ^ P_deg = (1 + s) ^ P_deg := by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
      dsimp [C_all]
      calc B_poly * ((C_L : ℝ) * C_sf) * (1 + s) ^ P_deg * Real.exp (-(δ * s))
          = B_poly * ((C_L : ℝ) * C_sf) * ((δ⁻¹) ^ P_deg * (δ * (1 + s)) ^ P_deg) *
              (Real.exp δ * Real.exp (-(δ * (1 + s)))) := by rw [hpow_eq, hexp_eq]
        _ = _ := by ring
    have htend0 : Tendsto
        (fun s : ℝ ↦ C_all * ((δ * (1 + s)) ^ P_deg * Real.exp (-(δ * (1 + s)))))
        atTop (𝓝 0) := by
      have hu : Tendsto (fun s : ℝ ↦ δ * (1 + s)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨max 0 (b / δ), fun s hs ↦ ?_⟩
        have hb : b / δ ≤ s := (le_max_right 0 (b / δ)).trans hs
        have h1 : b ≤ δ * s := (div_le_iff₀' hδ).mp hb
        linarith
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P_deg).comp hu).const_mul C_all
      rwa [mul_zero] at h1
    have hnorm0 : ‖J 0‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (Filter.eventually_atTop.mpr ⟨0, hJ0_le⟩)
    have hJ0_zero : J 0 = 0 := norm_le_zero_iff.mp hnorm0
    rwa [hJ0] at hJ0_zero
  -- Pass to boundary `ε → 0⁺`
  have hlim := tendsto_tubePairing_boundary T hT_holo hT_poly η hη F
  have hzero_lim : Tendsto (fun ε : ℝ ↦ tubePairing m T η ε F)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      (hpair_zero ε hε).symm)
  exact tendsto_nhds_unique hlim hzero_lim

/-- **`VSC2a` (`tubeBoundaryWightman_eq_zero_of_rampFourier_offCone`):**
    All-arity (`∀ m : ℕ`) total-ramp Vladimirov–Paley–Wiener spectrum condition (`W1`). -/
theorem tubeBoundaryWightman_eq_zero_of_rampFourier_offCone
    {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp : ∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
      δ ≤ 2 * Real.pi * inner ℝ q (toEucN (m + 1) (rampShiftVec m η))) :
    tubeBoundaryWightman T hT_holo hT_poly η hη F = 0 := by
  refine tubeBoundaryWightman_eq_zero_of_weightFourier_offCone hT_holo hT_poly hη
    (α := fun _ ↦ 1) (fun _ ↦ zero_le_one) hδ F ?_
  rw [weightShiftVec_ones]
  exact hsupp

/-- **`VSC2b` (`tubeBoundaryWightman_eq_zero_of_gapFourier_offCone`):**
    All-arity (`∀ m : ℕ`) individual-gap Vladimirov–Paley–Wiener spectrum condition (`W1`):
    for EVERY gap `j₀ : Fin m`, EVERY `η ∈ ForwardCone4D`, and EVERY `δ > 0`, any Schwartz test
    function whose Fourier transform vanishes on `{q | 2π ⟨q, toEucN (stepShiftVec m j₀ η)⟩ < δ}`
    (i.e. `⟨p_{j₀+1}^{phys}, η⟩_M > -δ`) pairs to `0` against `tubeBoundaryWightman T`. -/
theorem tubeBoundaryWightman_eq_zero_of_gapFourier_offCone
    {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    (j₀ : Fin m) {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp : ∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
      δ ≤ 2 * Real.pi * inner ℝ q (toEucN (m + 1) (stepShiftVec m j₀ η))) :
    tubeBoundaryWightman T hT_holo hT_poly η hη F = 0 := by
  refine tubeBoundaryWightman_eq_zero_of_weightFourier_offCone hT_holo hT_poly hη
    (α := fun j ↦ if j = j₀ then 1 else 0) (fun j ↦ by split_ifs <;> norm_num) hδ F ?_
  rw [weightShiftVec_single]
  exact hsupp

/-! ## Section 3. Sharp Two-Sided Foil: `exp(-i ζ₀⁰)` Violates `W1` (`VSC3`) -/

/-- **`VSC3` (`exp_neg_I_violates_spectrum_condition_foil`):** The entire kernel
    `T_exp(ζ) = exp(-i ζ₀⁰)` satisfies `DifferentiableOn` and `HasBoundedImTubePolyBound 1`,
    yet pairs to `1 ≠ 0` against an explicit off-cone Fourier-supported Schwartz function `F_bad`.
    Proves global `HasTubePolyBound` is strictly required for the Wightman spectrum condition. -/
theorem exp_neg_I_violates_spectrum_condition_foil :
    let T_exp : (Fin 1 → Fin 4 → ℂ) → ℂ := fun ζ ↦ Complex.exp (-Complex.I * ζ 0 0)
    ∃ (hHolo : DifferentiableOn ℂ T_exp (ForwardTubeSet 1))
      (hBdd : HasBoundedImTubePolyBound 1 T_exp)
      (F_bad : SchwartzMap (SpacetimeN 2) ℂ),
      (∀ q : EuclideanSpace ℝ (Fin 2 × Fin 4),
        𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN 2).symm F_bad) q ≠ 0 →
        (1 / 2 : ℝ) ≤ 2 * Real.pi * inner ℝ q (toEucN 2 (rampShiftVec 1 timeAxisEta))) ∧
      boundedImBoundaryWightman T_exp hHolo hBdd timeAxisEta timeAxisEta_mem_forwardCone4D
        F_bad = 1 := by
  intro T_exp
  have hHolo : DifferentiableOn ℂ T_exp (ForwardTubeSet 1) := by
    have hc : Differentiable ℂ (fun ζ : Fin 1 → Fin 4 → ℂ ↦ ζ 0 0) :=
      Differentiable.comp
        (g := fun v : Fin 4 → ℂ ↦ v 0) (f := fun ζ : Fin 1 → Fin 4 → ℂ ↦ ζ 0)
        (differentiable_apply (0 : Fin 4)) (differentiable_apply (0 : Fin 1))
    exact (((differentiable_const (-Complex.I)).mul hc).cexp).differentiableOn
  have hBdd : HasBoundedImTubePolyBound 1 T_exp := by
    intro R _hR
    refine ⟨Real.exp R, 0, 0, (Real.exp_pos R).le, fun ζ _ hζ_im ↦ ?_⟩
    simp only [Nat.cast_zero, neg_zero, pow_zero, zpow_zero, Finset.prod_const_one, mul_one]
    dsimp [T_exp]
    have hre : (-Complex.I * ζ 0 0).re = (ζ 0 0).im := by simp [Complex.mul_re]
    rw [Complex.norm_exp, hre]
    have him0 : (ζ 0 0).im ≤ ‖imVec4 (ζ 0)‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ 0)) 0)
    exact Real.exp_le_exp.mpr (him0.trans (hζ_im 0))
  let V₂ := EuclideanSpace ℝ (Fin 2 × Fin 4)
  let qstar : V₂ := WithLp.toLp 2 (fun idx : Fin 2 × Fin 4 ↦
    if idx = (0, 0) then -(2 * Real.pi)⁻¹
    else if idx = (1, 0) then (2 * Real.pi)⁻¹ else 0)
  let r : ℝ := (4 * Real.pi)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  let b : ContDiffBump qstar := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let h_bump : SchwartzMap V₂ ℂ := HasCompactSupport.toSchwartzMap
    (f := fun q : V₂ ↦ ((b q : ℝ) : ℂ))
    (b.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g_inv : SchwartzMap V₂ ℂ := 𝓕⁻ h_bump
  let F_bad : SchwartzMap (SpacetimeN 2) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN 2) g_inv
  have htoEuc : ∀ (y : SpacetimeN 2) (i : Fin 2) (μ : Fin 4),
      (toEucN 2 y).ofLp (i, μ) = y i μ := fun _ _ _ ↦ rfl
  have hF_four : 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN 2).symm F_bad) =
      h_bump := by
    have hcomp : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN 2).symm F_bad =
        g_inv := by
      ext q; simp [F_bad]
    rw [hcomp]
    exact FourierTransform.fourier_fourierInv_eq h_bump
  refine ⟨hHolo, hBdd, F_bad, ?_, ?_⟩
  · intro q hq_ne
    rw [hF_four] at hq_ne
    have hdist_lt : dist q qstar < r := by
      by_contra hge
      have h0 : h_bump q = 0 := by
        change ((b q : ℝ) : ℂ) = 0
        rw [ContDiffBump.zero_of_le_dist b (not_lt.mp hge), Complex.ofReal_zero]
      exact hq_ne h0
    let v_e : V₂ := toEucN 2 (rampShiftVec 1 timeAxisEta)
    have hv_norm : ‖v_e‖ = 1 := by
      have hsq : ‖v_e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [v_e, htoEuc, rampShiftVec, timeAxisEta]
      have hnn : 0 ≤ ‖v_e‖ := norm_nonneg _
      nlinarith
    have hinner_star : 2 * Real.pi * inner ℝ qstar v_e = 1 := by
      have hin : inner ℝ qstar v_e = (2 * Real.pi)⁻¹ := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
          Fin.sum_univ_four]
        simp [qstar, v_e, htoEuc, rampShiftVec, timeAxisEta]
      rw [hin, mul_inv_cancel₀ (by positivity)]
    have hdiff : |inner ℝ (q - qstar) v_e| ≤ r := by
      calc |inner ℝ (q - qstar) v_e| ≤ ‖q - qstar‖ * ‖v_e‖ := abs_real_inner_le_norm _ _
        _ = dist q qstar := by rw [hv_norm, mul_one, dist_eq_norm]
        _ ≤ r := hdist_lt.le
    have hsub : inner ℝ q v_e - inner ℝ qstar v_e = inner ℝ (q - qstar) v_e := by
      rw [inner_sub_left]
    have h2πr : 2 * Real.pi * r = 1 / 2 := by
      dsimp [r]; field_simp [Real.pi_ne_zero]; ring
    have hlow : -r ≤ inner ℝ q v_e - inner ℝ qstar v_e := by
      rw [hsub]; exact (abs_le.mp hdiff).1
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * Real.pi)
    rw [mul_neg, mul_sub] at hmul
    linarith
  · have hpair_eq : ∀ ε : ℝ, 0 < ε →
        tubePairing 1 T_exp timeAxisEta ε F_bad = Complex.exp (ε : ℂ) := by
      intro ε _hε
      unfold tubePairing
      have hpt : ∀ x : SpacetimeN 2,
          F_bad x * T_exp (minkowskiTubeDiff 1 timeAxisEta ε x) =
            Complex.exp (ε : ℂ) *
              (Complex.exp ((↑(-2 * Real.pi * inner ℝ (toEucN 2 x) qstar) : ℂ) * Complex.I) •
                g_inv (toEucN 2 x)) := by
        intro x
        have hF_x : F_bad x = g_inv (toEucN 2 x) := rfl
        have hT_x : T_exp (minkowskiTubeDiff 1 timeAxisEta ε x) =
            Complex.exp (ε : ℂ) * Complex.exp (-Complex.I * ((x 1 0 - x 0 0 : ℝ) : ℂ)) := by
          simp only [T_exp, minkowskiTubeDiff, timeAxisEta, Matrix.cons_val_zero, mul_one]
          rw [← Complex.exp_add]
          congr 1
          push_cast
          linear_combination (-(ε : ℂ)) * Complex.I_sq
        have hphase : -2 * Real.pi * inner ℝ (toEucN 2 x) qstar = -(x 1 0 - x 0 0) := by
          have hin : inner ℝ (toEucN 2 x) qstar =
              x 0 0 * (-(2 * Real.pi)⁻¹) + x 1 0 * (2 * Real.pi)⁻¹ := by
            rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
              Fin.sum_univ_four]
            simp [qstar, htoEuc, mul_comm]
          rw [hin]
          field_simp [Real.pi_ne_zero]
          ring
        rw [hF_x, hT_x, hphase, smul_eq_mul]
        have heq_e : Complex.exp ((↑(-(x 1 0 - x 0 0)) : ℂ) * Complex.I) =
            Complex.exp (-Complex.I * ((x 1 0 - x 0 0 : ℝ) : ℂ)) := by
          congr 1; push_cast; ring
        rw [heq_e]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
      have hint := (integral_euclideanSpace_eq_spacetimeN 2
        (fun u : V₂ ↦
          Complex.exp ((↑(-2 * Real.pi * inner ℝ u qstar) : ℂ) * Complex.I) •
            g_inv u)).symm
      change Complex.exp (ε : ℂ) * (∫ x : SpacetimeN 2,
        Complex.exp ((↑(-2 * Real.pi * inner ℝ (spacetimeToEuclid 2 x) qstar) : ℂ) * Complex.I) •
          g_inv (spacetimeToEuclid 2 x)) = _
      rw [hint, ← Real.fourier_eq' (⇑g_inv) qstar, ← SchwartzMap.fourier_coe]
      have hfg : (𝓕 g_inv) qstar = h_bump qstar := by
        dsimp [g_inv]
        rw [FourierTransform.fourier_fourierInv_eq]
      rw [hfg]
      have h1 : h_bump qstar = 1 := by
        change ((b qstar : ℝ) : ℂ) = 1
        rw [ContDiffBump.one_of_mem_closedBall b (Metric.mem_closedBall_self (half_pos hr).le),
          Complex.ofReal_one]
      rw [h1, mul_one]
    have hlim := tendsto_boundedIm_boundary T_exp hHolo hBdd timeAxisEta
      timeAxisEta_mem_forwardCone4D F_bad
    have hexp_lim : Tendsto (fun ε : ℝ ↦ Complex.exp (ε : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ Complex.exp (ε : ℂ)) := by fun_prop
      have ht : Tendsto (fun ε : ℝ ↦ Complex.exp (ε : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Complex.exp ((0 : ℝ) : ℂ))) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rw [Complex.ofReal_zero, Complex.exp_zero] at ht
      exact ht
    have hlim2 := hexp_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      (hpair_eq ε hε).symm)
    exact tendsto_nhds_unique hlim hlim2

/-! ## Section 4. Genuine 4D `SU(2)` Lattice-Measure Realization (`VSC4`) -/

/-- **`VSC4` (`su2_haar_ultralocal_spectrum_zero_momentum`):** Genuine 4D `SU(2)` lattice Wilson
    measure realization (`ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)`, `2 ≤ M`).
    The ultralocal `(m + 1)`-point Haar kernel `T_su2 m p₀` satisfies `VSC2b` (exact vanishing on
    every off-cone gap half-space for every `m, j₀, η, δ > 0`), vanishes identically at `m = 0`,
    and has strictly positive zero-momentum spectral pairing at `m = 1` (`1`) and `m = 3` (`2`). -/
theorem su2_haar_ultralocal_spectrum_zero_momentum
    {M : ℕ} [∀ μ : Fin 4, NeZero (cube4 M μ)] (hM : 2 ≤ M) (p₀ : Plaquette4D (cube4 M)) :
    let T_su2 : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ := fun m _ ↦
      ((ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) ^ (m + 1)) : ℝ) : ℂ)
    ∃ (hHolo : ∀ m : ℕ, DifferentiableOn ℂ (T_su2 m) (ForwardTubeSet m))
      (hPoly : ∀ m : ℕ, HasTubePolyBound m (T_su2 m)),
      (∀ (m : ℕ) (η : Spacetime4) (hη : η ∈ ForwardCone4D) (j₀ : Fin m) {δ : ℝ}, 0 < δ →
        ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
          (∀ q : EuclideanSpace ℝ (Fin (m + 1) × Fin 4),
            𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toEucN (m + 1)).symm F) q ≠ 0 →
            δ ≤ 2 * Real.pi * inner ℝ q (toEucN (m + 1) (stepShiftVec m j₀ η))) →
          tubeBoundaryWightman (T_su2 m) (hHolo m) (hPoly m) η hη F = 0) ∧
      (∀ F : SchwartzMap (SpacetimeN 1) ℂ,
        tubeBoundaryWightman (T_su2 0) (hHolo 0) (hPoly 0) timeAxisEta
          timeAxisEta_mem_forwardCone4D F = 0) ∧
      (∃ F₁ : SchwartzMap (SpacetimeN 2) ℂ,
        0 < (tubeBoundaryWightman (T_su2 1) (hHolo 1) (hPoly 1) timeAxisEta
          timeAxisEta_mem_forwardCone4D F₁).re) ∧
      (∃ F₃ : SchwartzMap (SpacetimeN 4) ℂ,
        0 < (tubeBoundaryWightman (T_su2 3) (hHolo 3) (hPoly 3) timeAxisEta
          timeAxisEta_mem_forwardCone4D F₃).re) := by
  intro T_su2
  have hp₀ : 1 < cube4 M p₀.2.1.2 := by unfold cube4; omega
  have hχ_cont : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  have hval_haar : ∀ m : ℕ,
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) ^ (m + 1)) =
      ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ^ (m + 1) ∂(probHaar SU2Group) :=
    fun m ↦ ymExpect4D_beta_zero_plaquette su2GaugeCarrier.wilsonPlaq p₀ hp₀ (hχ_cont.pow (m + 1))
  have hHolo : ∀ m : ℕ, DifferentiableOn ℂ (T_su2 m) (ForwardTubeSet m) :=
    fun m ↦ (differentiable_const _).differentiableOn
  have hPoly : ∀ m : ℕ, HasTubePolyBound m (T_su2 m) := fun m ↦ by
    refine ⟨(2 : ℝ) ^ (m + 1), 0, 0, by positivity, fun _ _ ↦ ?_⟩
    simp only [Nat.cast_zero, neg_zero, pow_zero, zpow_zero, Finset.prod_const_one, mul_one]
    dsimp [T_su2]
    rw [Complex.norm_real, Real.norm_eq_abs, hval_haar m]
    have hbd : ‖∫ g : SU2Group,
          charPlaq SU2Group su2FundRep g ^ (m + 1) ∂(probHaar SU2Group)‖ ≤
        ∫ _g : SU2Group, (2 : ℝ) ^ (m + 1) ∂(probHaar SU2Group) := by
      refine norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_su2_char_le_two g) (m + 1)
    rw [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at hbd
    exact hbd
  have hconst_bd : ∀ (m : ℕ) (c : ℂ) (hc : ∀ ζ, T_su2 m ζ = c)
      (F : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      tubeBoundaryWightman (T_su2 m) (hHolo m) (hPoly m) timeAxisEta
        timeAxisEta_mem_forwardCone4D F = c * ∫ x : SpacetimeN (m + 1), F x := by
    intro m c hc F
    have hlim := tendsto_tubePairing_boundary (T_su2 m) (hHolo m) (hPoly m) timeAxisEta
      timeAxisEta_mem_forwardCone4D F
    have hpair : ∀ ε : ℝ, tubePairing m (T_su2 m) timeAxisEta ε F =
        c * ∫ x : SpacetimeN (m + 1), F x := fun ε ↦ by
      unfold tubePairing
      simp_rw [hc, mul_comm _ c]
      exact integral_const_mul c F
    have hconst_lim : Tendsto (fun ε : ℝ ↦ tubePairing m (T_su2 m) timeAxisEta ε F)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c * ∫ x : SpacetimeN (m + 1), F x)) :=
      tendsto_const_nhds.congr (fun ε ↦ (hpair ε).symm)
    exact tendsto_nhds_unique hlim hconst_lim
  have hex_pos_bump : ∀ n : ℕ, ∃ F : SchwartzMap (SpacetimeN n) ℂ,
      0 < (∫ x : SpacetimeN n, F x).re := fun n ↦ by
    let b : ContDiffBump (0 : SpacetimeN n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let F : SchwartzMap (SpacetimeN n) ℂ := HasCompactSupport.toSchwartzMap
      (f := fun x : SpacetimeN n ↦ ((b x : ℝ) : ℂ))
      (b.hasCompactSupport.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
    refine ⟨F, ?_⟩
    have hre : (∫ x : SpacetimeN n, F x).re = ∫ x : SpacetimeN n, (b x : ℝ) := by
      have h1 : (∫ x : SpacetimeN n, ((b x : ℝ) : ℂ)) =
          ((∫ x : SpacetimeN n, (b x : ℝ) : ℝ) : ℂ) := integral_ofReal
      change (∫ x : SpacetimeN n, ((b x : ℝ) : ℂ)).re = _
      rw [h1, Complex.ofReal_re]
    rw [hre]
    have hb_int : Integrable (fun x : SpacetimeN n ↦ (b x : ℝ)) (volume : Measure (SpacetimeN n)) :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hball_le : ∫ x in Metric.ball (0 : SpacetimeN n) (1 / 2), (1 : ℝ) ≤
        ∫ x : SpacetimeN n, (b x : ℝ) := by
      calc ∫ x in Metric.ball (0 : SpacetimeN n) (1 / 2), (1 : ℝ)
          ≤ ∫ x in Metric.ball (0 : SpacetimeN n) (1 / 2), (b x : ℝ) := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              hb_int.integrableOn measurableSet_ball fun x hx ↦ ?_
            have h1 : b x = 1 :=
              ContDiffBump.one_of_mem_closedBall b (Metric.ball_subset_closedBall hx)
            rw [h1]
        _ ≤ ∫ x : SpacetimeN n, (b x : ℝ) :=
            setIntegral_le_integral hb_int (Eventually.of_forall fun x ↦ b.nonneg)
    have hball_pos : 0 < ∫ x in Metric.ball (0 : SpacetimeN n) (1 / 2), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
        (measure_ball_lt_top.ne)
    linarith
  refine ⟨hHolo, hPoly, ?_, ?_, ?_, ?_⟩
  · intro m η hη j₀ δ hδ F hsupp
    exact tubeBoundaryWightman_eq_zero_of_gapFourier_offCone (hHolo m) (hPoly m) hη j₀ hδ F hsupp
  · intro F
    have h0 : ∀ ζ, T_su2 0 ζ = 0 := fun _ ↦ by
      dsimp [T_su2]; rw [hval_haar 0, su2_haar_char_moment_one]; simp
    rw [hconst_bd 0 0 h0 F, zero_mul]
  · obtain ⟨F₁, hF₁⟩ := hex_pos_bump 2
    refine ⟨F₁, ?_⟩
    have h1 : ∀ ζ, T_su2 1 ζ = 1 := fun _ ↦ by
      dsimp [T_su2]; rw [hval_haar 1, su2_haar_char_moment_two]; simp
    rw [hconst_bd 1 1 h1 F₁, one_mul]
    exact hF₁
  · obtain ⟨F₃, hF₃⟩ := hex_pos_bump 4
    refine ⟨F₃, ?_⟩
    have h3 : ∀ ζ, T_su2 3 ζ = 2 := fun _ ↦ by
      dsimp [T_su2]; rw [hval_haar 3, su2_haar_char_moment_four]; norm_num
    rw [hconst_bd 3 2 h3 F₃]
    have hre2 : ((2 : ℂ) * ∫ x : SpacetimeN 4, F₃ x).re = 2 * (∫ x : SpacetimeN 4, F₃ x).re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [hre2]
    linarith

end

end Aperanton.AllArityVladimirovSpectrumCondition4D
