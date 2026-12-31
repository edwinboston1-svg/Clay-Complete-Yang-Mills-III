/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.PlaquetteFourthCumulant4D

/-!
# Global All-Arity Forward-Tube Polynomial Temperedness (`GATP1`–`GATP4`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 33 (pre-code stake committed at `8a65839103`, rows `GATP1`–`GATP4`).

## Main Results
- **`GATP1` (`dilateWordSystem`, `dilateWordSystem_tubeHyp`, `dilateWordSystem_coneDecay`,
  `dilateWordSystem_cwTube_eq`, `norm_cwTube_global_poly_le`):** Exact `λ`-dilation invariance of
  `(WordSystem, V, τ)` preserves `WordSystem.TubeHyp` with identical `(ord, nu, c, β, e)` and
  preserves `ConeDecay` with zero constant loss; evaluating `norm_cwTube_poly_le` at fixed `B = 1`
  and `lam = W ≥ 1` eliminates the imaginary-part ceiling `B` completely.
- **`GATP2` (`tubeKernel_hasGlobalTubePolyBound`, `mcTubeKernel_hasGlobalTubePolyBound`,
  `mcSystemTubeKernel_hasGlobalTubePolyBound`, `mcTubeStateKernel_global_poly_le`):** Proves global
  cap-free `HasTubePolyBound m` for ALL arities `m : ℕ` (`m = 0, 1, 2, 3, ...`) on scalar
  `tubeKernel`, general multi-channel `mcTubeKernel`, system-level `mcSystemTubeKernel` (solving
  the `m ≥ 2` problem left open in `Wall-5 §30.3`), and Hilbert-space-valued `mcTubeStateKernel`.
- **`GATP3` (`exp_neg_I_boundedIm_refutes_global_tubePolyBound`):** Sharp two-sided foil proving
  `ζ ↦ exp(-i ζ₀⁰)` satisfies `DifferentiableOn` and `HasBoundedImTubePolyBound 1` yet strictly
  refutes global `HasTubePolyBound 1`.
- **`GATP4` (`su2_haar_ultralocal_global_tubePolyBound`):** Genuine 4D `SU(2)` lattice-measure
  realization on `ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)` (`2 ≤ M`) with
  exact Haar moments `0`, `1`, `2` (`m = 0, 1, 3`).

## Honest Scope Boundary (Law 51)
Strictly unconditional `W = 0` axiomatic/analytic QFT (scale invariance of the Mellin-tube
construction + Vladimirov temperedness) plus a genuine 4D `β = 0` `SU(2)` Haar lattice
realization. Does NOT prove `(UNB)`, `52.8(2)`, or `CLAY_STATEMENT_4D` (all remain `OPEN`).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Metric Finset
open scoped ComplexConjugate InnerProductSpace

namespace Aperanton.GlobalAllArityTubePolyBound4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.Peristrophe Aperanton.LorentzForwardTube4D
open Aperanton.OSReconstructionAndJost4D Aperanton.OSRealTime
open Aperanton.OSWightmanBoundaryAndLocality4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.OffDiagTubePolyBoundAndLocality4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.PlaquetteFourthCumulant4D
open Aperanton.MellinGap (WordSystem ConeDecay IsContrSemi IsSymm halfN tubeSet orthant
  trl eucl eucl_nonneg fourierF avgV)

noncomputable section

/-! ## Section 1. Exact `λ`-Dilation Invariance of `WordSystem` & Global `cwTube` Bound (`GATP1`) -/

/-- Exact `λ`-dilation of a `WordSystem`: rescales time shifts `t ↦ lam * t`. -/
def dilateWordSystem {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Gen ι : Type*} (S : WordSystem K Gen ι) (lam : ℝ) : WordSystem K Gen ι where
  T := fun t ↦ S.T (lam * t)
  vec := S.vec
  base := S.base
  shift := fun t P ↦ S.shift (lam * t) P
  pre := S.pre
  adj := S.adj
  mul := S.mul

/-- Exact `λ`-dilation of spatial translations `y ↦ lam • y`. -/
def dilateV {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}
    (V : (Fin d → ℝ) → K →L[ℂ] K) (lam : ℝ) : (Fin d → ℝ) → K →L[ℂ] K :=
  fun y ↦ V (lam • y)

/-- Exact `λ`-dilation of letter translations `y ↦ lam • y`. -/
def dilateTau {ι : Type*} {d : ℕ} (τ : (Fin d → ℝ) → ι → ι) (lam : ℝ) :
    (Fin d → ℝ) → ι → ι :=
  fun y a ↦ τ (lam • y) a

private lemma dilateWordSystem_wg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Gen ι : Type*} (S : WordSystem K Gen ι) (lam : ℝ) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (t : Fin r → ℝ),
      (dilateWordSystem S lam).wg r a t = S.wg r a (lam • t)
  | 0, _, _ => rfl
  | r + 1, a, t => by
    change S.pre (a 0) (S.shift (lam * t 0)
        ((dilateWordSystem S lam).wg r (Fin.tail a) (Fin.tail t))) =
      S.pre (a 0) (S.shift ((lam • t) 0) (S.wg r (Fin.tail a) (Fin.tail (lam • t))))
    rw [dilateWordSystem_wg S lam r (Fin.tail a) (Fin.tail t)]
    have htail : Fin.tail (lam • t) = lam • Fin.tail t := by
      ext j; rfl
    rw [htail]
    rfl

private lemma trl_dilateTau {ι : Type*} {d : ℕ} (τ : (Fin d → ℝ) → ι → ι) (lam : ℝ) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (y : Fin r → Fin d → ℝ),
      trl (dilateTau τ lam) r a y = trl τ r a (lam • y)
  | 0, _, _ => rfl
  | r + 1, a, y => by
    unfold trl
    rw [trl_dilateTau τ lam r (Fin.tail a) (Fin.tail y)]
    have htail : Fin.tail (lam • y) = lam • Fin.tail y := by
      ext j k; rfl
    rw [htail]
    rfl

private lemma eucl_smul_pos {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (q : Fin d → ℝ) :
    eucl (lam • q) = lam * eucl q := by
  unfold eucl
  have hsum : ∑ k : Fin d, ((lam • q) k) ^ 2 = lam ^ 2 * ∑ k : Fin d, (q k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (lam * q k) ^ 2 = lam ^ 2 * (q k) ^ 2
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]

/-- **`GATP1a` (`dilateWordSystem_tubeHyp`):** For every `0 < lam`, `(dilateWordSystem S lam)`
    satisfies `TubeHyp` with the exact same `(ord, nu, c, β, e)` and zero constant loss. -/
theorem dilateWordSystem_tubeHyp
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Gen ι : Type*} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} {d : ℕ}
    {V : (Fin d → ℝ) → K →L[ℂ] K} {τ : (Fin d → ℝ) → ι → ι} {e : ι}
    (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    {lam : ℝ} (hlam : 0 < lam) :
    (dilateWordSystem S lam).TubeHyp ord nu c β (dilateV V lam) (dilateTau τ lam) e where
  laws :=
    { semi :=
        { add := fun {s t} hs ht ↦ by
            change S.T (lam * (s + t)) = (S.T (lam * s)).comp (S.T (lam * t))
            rw [mul_add]
            exact H.laws.semi.add (mul_pos hlam hs) (mul_pos hlam ht)
          norm_le := fun {t} ht v ↦ H.laws.semi.norm_le (mul_pos hlam ht) v
          cont := fun v ↦
            (H.laws.semi.cont v).comp (continuous_const.mul continuous_id).continuousOn
              (fun t ht ↦ mul_pos hlam ht) }
      vec_shift := fun {t} ht P ↦ H.laws.vec_shift (mul_pos hlam ht) P
      vec_mul := H.laws.vec_mul
      cont := fun r a ↦ by
        have hfun : (fun t : Fin r → ℝ ↦
              (dilateWordSystem S lam).vec ((dilateWordSystem S lam).wg r a t)) =
            (fun t : Fin r → ℝ ↦ S.vec (S.wg r a t)) ∘ (fun t : Fin r → ℝ ↦ lam • t) := by
          funext t
          exact congrArg S.vec (dilateWordSystem_wg S lam r a t)
        rw [hfun]
        exact (H.laws.cont r a).comp (continuous_const_smul lam).continuousOn
          (fun t ht j ↦ mul_pos hlam (ht j)) }
  adj := H.adj
  symm := fun {t} ht u v ↦ H.symm (mul_pos hlam ht) u v
  growth :=
    { one_le := H.growth.one_le
      ord_mul := H.growth.ord_mul
      ord_adj := H.growth.ord_adj
      nu_nonneg := H.growth.nu_nonneg
      nu_mul := H.growth.nu_mul
      nu_adj := H.growth.nu_adj
      bound := fun r a t ht ↦ by
        change ‖S.vec ((dilateWordSystem S lam).wg r a t)‖ ≤ _
        rw [dilateWordSystem_wg S lam r a t]
        exact H.growth.bound r a (lam • t) (fun j ↦ mul_pos hlam (ht j)) }
  dense := H.dense
  trans :=
    { comm := fun {t} ht y v ↦ H.trans.comm (mul_pos hlam ht) (lam • y) v
      base := fun y ↦ H.trans.base (lam • y)
      pre := fun y a P P' hP ↦ H.trans.pre (lam • y) a P P' hP }
  unit := H.unit
  ord_unit := H.ord_unit
  nu_unit := H.nu_unit
  ord_tau := fun y a ↦ H.ord_tau (lam • y) a
  nu_tau := fun y a ↦ H.nu_tau (lam • y) a
  cont := fun r a t ht ↦ by
    have hfun : (fun y : Fin r → Fin d → ℝ ↦
          (dilateWordSystem S lam).vec
            ((dilateWordSystem S lam).wg r (trl (dilateTau τ lam) r a y) t)) =
        (fun y : Fin r → Fin d → ℝ ↦ S.vec (S.wg r (trl τ r a y) (lam • t))) ∘
          (fun y : Fin r → Fin d → ℝ ↦ lam • y) := by
      funext y
      change S.vec ((dilateWordSystem S lam).wg r (trl (dilateTau τ lam) r a y) t) =
        S.vec (S.wg r (trl τ r a (lam • y)) (lam • t))
      rw [dilateWordSystem_wg S lam r _ t, trl_dilateTau τ lam r a y]
    rw [hfun]
    exact (H.cont r a (lam • t) (fun j ↦ mul_pos hlam (ht j))).comp (continuous_const_smul lam)
  V_cont := fun v ↦ (H.V_cont v).comp (continuous_const_smul lam)
  V_norm := fun y v ↦ H.V_norm (lam • y) v

/-- **`GATP1b` (`dilateWordSystem_coneDecay`):** For every `0 < lam`, `ConeDecay` is strictly
    scale-invariant with zero constant loss via `g'(z) = lam⁻¹ ^ d * g (lam⁻¹ • z)`. -/
theorem dilateWordSystem_coneDecay
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Gen ι : Type*} {d : ℕ}
    (S : WordSystem K Gen ι) (V : (Fin d → ℝ) → K →L[ℂ] K)
    (hcone : ConeDecay S.T V) {lam : ℝ} (hlam : 0 < lam) :
    ConeDecay (dilateWordSystem S lam).T (dilateV V lam) := by
  intro s hs g hg κ hκ x
  let g' : (Fin d → ℝ) → ℂ := fun z ↦ (((lam⁻¹ ^ d : ℝ) : ℂ)) * g (lam⁻¹ • z)
  have hg' : Integrable g' :=
    (hg.comp_smul (inv_ne_zero hlam.ne')).const_mul (((lam⁻¹ ^ d : ℝ) : ℂ))
  have hlam_cancel : lam ^ d * lam⁻¹ ^ d = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow]
  have havg : avgV V g' x = avgV (dilateV V lam) g x := by
    unfold avgV dilateV
    let F : (Fin d → ℝ) → K := fun y ↦ (((lam⁻¹ ^ d : ℝ) : ℂ) * g y) • V (lam • y) x
    have hpt : (fun z : Fin d → ℝ ↦ g' z • V z x) = fun z ↦ F (lam⁻¹ • z) := by
      funext z
      dsimp [g', F]
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    have hsmul : ∫ z : Fin d → ℝ, F (lam⁻¹ • z) =
        lam ^ d • ∫ y : Fin d → ℝ, F y := by
      have h := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
        (μ := (volume : Measure (Fin d → ℝ))) F hlam.le
      rwa [Module.finrank_fin_fun ℝ] at h
    have hF_pull : ∫ y : Fin d → ℝ, F y =
        lam⁻¹ ^ d • ∫ y : Fin d → ℝ, g y • V (lam • y) x := by
      have hrew : F = fun y ↦ (lam⁻¹ ^ d : ℝ) • (g y • V (lam • y) x) := by
        funext y
        dsimp [F]
        rw [mul_smul, Complex.coe_smul]
      rw [hrew, MeasureTheory.integral_smul]
    rw [hpt, hsmul, hF_pull, smul_smul, hlam_cancel, one_smul]
  have hfourier : ∀ q : Fin d → ℝ, fourierF g' q = fourierF g (lam • q) := by
    intro q
    unfold fourierF
    let Fq : (Fin d → ℝ) → ℂ := fun y ↦
      (((lam⁻¹ ^ d : ℝ) : ℂ) * g y) *
        Complex.exp (Complex.I * ((∑ k : Fin d, y k * (lam • q) k : ℝ) : ℂ))
    have hpt : (fun z : Fin d → ℝ ↦
          g' z * Complex.exp (Complex.I * ((∑ k : Fin d, z k * q k : ℝ) : ℂ))) =
        fun z ↦ Fq (lam⁻¹ • z) := by
      funext z
      dsimp [g', Fq]
      have hsum : (∑ k : Fin d, z k * q k) = ∑ k : Fin d, (lam⁻¹ • z) k * (lam • q) k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change z k * q k = (lam⁻¹ * z k) * (lam * q k)
        have hc : (lam⁻¹ * z k) * (lam * q k) = (lam⁻¹ * lam) * (z k * q k) := by ring
        rw [hc, inv_mul_cancel₀ hlam.ne', one_mul]
      rw [hsum]
      rfl
    have hsmul : ∫ z : Fin d → ℝ, Fq (lam⁻¹ • z) =
        lam ^ d • ∫ y : Fin d → ℝ, Fq y := by
      have h := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
        (μ := (volume : Measure (Fin d → ℝ))) Fq hlam.le
      rwa [Module.finrank_fin_fun ℝ] at h
    have hFq_pull : ∫ y : Fin d → ℝ, Fq y =
        lam⁻¹ ^ d • ∫ y : Fin d → ℝ,
          g y * Complex.exp (Complex.I * ((∑ k : Fin d, y k * (lam • q) k : ℝ) : ℂ)) := by
      have hrew : Fq = fun y ↦
          (lam⁻¹ ^ d : ℝ) •
            (g y * Complex.exp (Complex.I * ((∑ k : Fin d, y k * (lam • q) k : ℝ) : ℂ))) := by
        funext y
        dsimp [Fq]
        exact mul_assoc _ _ _
      rw [hrew, MeasureTheory.integral_smul]
    rw [hpt, hsmul, hFq_pull, smul_smul, hlam_cancel, one_smul]
  have hκ' : ∀ q : Fin d → ℝ, Real.exp (-((lam * s) * eucl q)) * ‖fourierF g' q‖ ≤ κ := by
    intro q
    rw [hfourier q]
    have hexp : (lam * s) * eucl q = s * eucl (lam • q) := by
      rw [eucl_smul_pos hlam q]
      ring
    rw [hexp]
    exact hκ (lam • q)
  change ‖S.T (lam * s) (avgV (dilateV V lam) g x)‖ ≤ κ * ‖x‖
  rw [← havg]
  exact hcone (lam * s) (mul_pos hlam hs) g' hg' κ hκ' x

private def scaleTP (lam : ℝ) (r : ℕ) (p : TP r) : TP r :=
  (((lam⁻¹ : ℝ) : ℂ) • p.1, ((lam⁻¹ : ℝ) : ℂ) • p.2)

private lemma scaleTP_eq_real_smul (lam : ℝ) (r : ℕ) (p : TP r) :
    scaleTP lam r p = (lam⁻¹ • p.1, lam⁻¹ • p.2) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
  · change ((lam⁻¹ : ℝ) : ℂ) * p.1 j = (lam⁻¹ : ℝ) • p.1 j
    rw [Complex.real_smul]
  · change ((lam⁻¹ : ℝ) : ℂ) * p.2 j k = (lam⁻¹ : ℝ) • p.2 j k
    rw [Complex.real_smul]

private lemma differentiable_scaleTP (lam : ℝ) (r : ℕ) :
    Differentiable ℂ (scaleTP lam r) :=
  Differentiable.prodMk
    (differentiable_fst.const_smul ((lam⁻¹ : ℝ) : ℂ))
    (differentiable_snd.const_smul ((lam⁻¹ : ℝ) : ℂ))

private lemma scaleTP_mem_tubeSet {lam : ℝ} (hlam : 0 < lam) {r : ℕ} {p : TP r}
    (hp : p ∈ tubeSet r 3) : scaleTP lam r p ∈ tubeSet r 3 := by
  intro j
  have h1 : (fun k : Fin 3 ↦ ((scaleTP lam r p).2 j k).im) =
      lam⁻¹ • (fun k : Fin 3 ↦ (p.2 j k).im) := by
    funext k
    change (((lam⁻¹ : ℝ) : ℂ) * p.2 j k).im = lam⁻¹ * (p.2 j k).im
    rw [Complex.im_ofReal_mul]
  have h2 : ((scaleTP lam r p).1 j).re = lam⁻¹ * (p.1 j).re := by
    change (((lam⁻¹ : ℝ) : ℂ) * p.1 j).re = lam⁻¹ * (p.1 j).re
    rw [Complex.re_ofReal_mul]
  rw [h1, h2, eucl_smul_pos (inv_pos.mpr hlam)]
  exact mul_lt_mul_of_pos_left (hp j) (inv_pos.mpr hlam)

private def tubeCoordInv (r : ℕ) (p : TP r) : Fin r → Fin 4 → ℂ :=
  fun j ↦ Fin.cons (Complex.I * p.1 j) (p.2 j)

private lemma tubeCoord_tubeCoordInv (r : ℕ) (p : TP r) :
    tubeCoord r (tubeCoordInv r p) = p := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
  · change -Complex.I * (Complex.I * p.1 j) = p.1 j
    linear_combination (-p.1 j) * Complex.I_sq
  · rfl

private lemma tubeCoordInv_mem_forwardTubeSet {r : ℕ} {p : TP r} (hp : p ∈ tubeSet r 3) :
    tubeCoordInv r p ∈ ForwardTubeSet r :=
  tubeCoord_mem_tubeSet_iff.mp (by rw [tubeCoord_tubeCoordInv]; exact hp)

private lemma differentiable_update_coord {r : ℕ} (ζ₀ : Fin r → Fin 4 → ℂ)
    (j₀ : Fin r) (μ₀ : Fin 4) :
    Differentiable ℂ (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) := by
  refine differentiable_pi.mpr fun j ↦ ?_
  by_cases hj : j = j₀
  · subst hj
    simp only [Function.update_self]
    refine differentiable_pi.mpr fun μ ↦ ?_
    by_cases hμ : μ = μ₀
    · subst hμ; simp only [Function.update_self]; exact differentiable_id
    · simp only [Function.update_of_ne hμ]; exact differentiable_const _
  · simp only [Function.update_of_ne hj]; exact differentiable_const _

/-- **`GATP1c` (`dilateWordSystem_cwTube_eq`):** Exact scaling identity for `WordSystem.cwTube`
    on the entire forward tube `tubeSet r 3` for every `0 < lam`. -/
theorem dilateWordSystem_cwTube_eq
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Gen ι : Type*} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ}
    {V : (Fin 3 → ℝ) → K →L[ℂ] K} {τ : (Fin 3 → ℝ) → ι → ι} {e : ι}
    (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (hcone : ConeDecay S.T V) {lam : ℝ} (hlam : 0 < lam)
    (r : ℕ) (a : Fin (r + 1) → ι)
    {ζ : Fin r → ℂ} {w : Fin r → Fin 3 → ℂ} (hp : (ζ, w) ∈ tubeSet r 3) :
    (dilateWordSystem S lam).cwTube (dilateTau τ lam) r a (lam⁻¹ • ζ) (lam⁻¹ • w) =
      S.cwTube τ r a ζ w := by
  have hH_dil := dilateWordSystem_tubeHyp S H hlam
  have hcone_dil := dilateWordSystem_coneDecay S V hcone hlam
  let F_diff : TP r → K := fun p ↦
    (dilateWordSystem S lam).cwTube (dilateTau τ lam) r a (scaleTP lam r p).1 (scaleTP lam r p).2 -
      S.cwTube τ r a p.1 p.2
  have hF_diff_holo : DifferentiableOn ℂ F_diff (tubeSet r 3) := by
    have h1 : DifferentiableOn ℂ (fun p : TP r ↦
        (dilateWordSystem S lam).cwTube (dilateTau τ lam) r a
          (scaleTP lam r p).1 (scaleTP lam r p).2) (tubeSet r 3) :=
      (hH_dil.differentiableOn_cwTube (dilateWordSystem S lam) hcone_dil r a).comp
        (differentiable_scaleTP lam r).differentiableOn (fun p hp' ↦ scaleTP_mem_tubeSet hlam hp')
    exact h1.sub (H.differentiableOn_cwTube S hcone r a)
  have hopen_FT : IsOpen (ForwardTubeSet r) := by
    have hpre : ForwardTubeSet r = (tubeCoord r) ⁻¹' (tubeSet r 3) := by
      ext z; exact (tubeCoord_mem_tubeSet_iff (z := z)).symm
    rw [hpre]
    exact (Aperanton.MellinGap.isOpen_tubeSet r 3).preimage (differentiable_tubeCoord r).continuous
  have hzero_inner : ∀ ψ : K, inner ℂ ψ (F_diff (ζ, w)) = 0 := by
    intro ψ
    let H_fn : (Fin r → Fin 4 → ℂ) → ℂ := fun z ↦ inner ℂ ψ (F_diff (tubeCoord r z))
    have hH_diff : DifferentiableOn ℂ H_fn (ForwardTubeSet r) := by
      have hfun : H_fn = fun z ↦ (innerSL ℂ ψ) (F_diff (tubeCoord r z)) := by
        funext z
        simp only [H_fn, innerSL_apply_apply]
      rw [hfun]
      exact (innerSL ℂ ψ).differentiable.comp_differentiableOn
        (hF_diff_holo.comp (differentiable_tubeCoord r).differentiableOn
          (fun z hz ↦ tubeCoord_mem_tubeSet_iff.mpr hz))
    have hH_zero : ∀ z ∈ ForwardTubeSet r, H_fn z = 0 := by
      refine eq_zero_on_forwardTubeSet_of_wick_zero ?_ ?_
      · intro j₀ μ₀ ζ₀ hζ₀
        have hat := hH_diff.differentiableAt (hopen_FT.mem_nhds hζ₀)
        have hupd := (differentiable_update_coord ζ₀ j₀ μ₀) (ζ₀ j₀ μ₀)
        have hself : Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ := by
          simp only [Function.update_eq_self]
        rw [← hself] at hat
        change DifferentiableAt ℂ
          (H_fn ∘ fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) (ζ₀ j₀ μ₀)
        exact DifferentiableAt.comp (ζ₀ j₀ μ₀) hat hupd
      · intro τ_r y_r hτ_r
        let y3 : Fin r → Fin 3 → ℝ := fun j k ↦ y_r j k.succ
        have htc1 : (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j))).1 =
            fun j ↦ ((τ_r j : ℝ) : ℂ) := by
          funext j
          change -Complex.I * (Complex.I * (τ_r j : ℂ)) = ((τ_r j : ℝ) : ℂ)
          linear_combination (-(τ_r j : ℂ)) * Complex.I_sq
        have htc2 : (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j))).2 =
            fun j k ↦ ((y3 j k : ℝ) : ℂ) := by
          funext j k
          change wickVec4 (τ_r j) (y_r j) k.succ = ((y3 j k : ℝ) : ℂ)
          simp only [wickVec4, Fin.succ_ne_zero, ↓reduceIte, y3]
        have hsc1 : (scaleTP lam r (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j)))).1 =
            fun j ↦ (((lam⁻¹ • τ_r) j : ℝ) : ℂ) := by
          funext j
          change ((lam⁻¹ : ℝ) : ℂ) * (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j))).1 j = _
          rw [htc1]
          change ((lam⁻¹ : ℝ) : ℂ) * ((τ_r j : ℝ) : ℂ) = ((lam⁻¹ * τ_r j : ℝ) : ℂ)
          rw [Complex.ofReal_mul]
        have hsc2 : (scaleTP lam r (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j)))).2 =
            fun j k ↦ (((lam⁻¹ • y3) j k : ℝ) : ℂ) := by
          funext j k
          change ((lam⁻¹ : ℝ) : ℂ) * (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j))).2 j k = _
          rw [htc2]
          change ((lam⁻¹ : ℝ) : ℂ) * ((y3 j k : ℝ) : ℂ) = ((lam⁻¹ * y3 j k : ℝ) : ℂ)
          rw [Complex.ofReal_mul]
        have hτ_sc : lam⁻¹ • τ_r ∈ orthant r := fun j ↦ mul_pos (inv_pos.mpr hlam) (hτ_r j)
        have hF0 : F_diff (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j))) = 0 := by
          dsimp only [F_diff]
          rw [hsc1, hsc2, htc1, htc2,
            hH_dil.cwTube_ofReal_ofReal (dilateWordSystem S lam) hcone_dil r a hτ_sc (lam⁻¹ • y3),
            H.cwTube_ofReal_ofReal S hcone r a hτ_r y3]
          change S.vec ((dilateWordSystem S lam).wg r (trl (dilateTau τ lam) r a (lam⁻¹ • y3))
              (lam⁻¹ • τ_r)) - S.vec (S.wg r (trl τ r a y3) τ_r) = 0
          rw [dilateWordSystem_wg, trl_dilateTau, smul_smul, smul_smul,
            mul_inv_cancel₀ hlam.ne', one_smul, one_smul, sub_self]
        change inner ℂ ψ (F_diff (tubeCoord r (fun j ↦ wickVec4 (τ_r j) (y_r j)))) = 0
        rw [hF0, inner_zero_right]
    have hval := hH_zero (tubeCoordInv r (ζ, w)) (tubeCoordInv_mem_forwardTubeSet hp)
    dsimp only [H_fn] at hval
    rwa [tubeCoord_tubeCoordInv] at hval
  have hself : inner ℂ (F_diff (ζ, w)) (F_diff (ζ, w)) = 0 := hzero_inner (F_diff (ζ, w))
  have hsub0 : F_diff (ζ, w) = 0 := inner_self_eq_zero.mp hself
  have hEq := sub_eq_zero.mp hsub0
  have hsc := scaleTP_eq_real_smul lam r (ζ, w)
  have hsc1 : (scaleTP lam r (ζ, w)).1 = lam⁻¹ • ζ := congrArg Prod.fst hsc
  have hsc2 : (scaleTP lam r (ζ, w)).2 = lam⁻¹ • w := congrArg Prod.snd hsc
  rwa [hsc1, hsc2] at hEq

/-- **`GATP1d` (`norm_cwTube_global_poly_le`):** Cap-free global polynomial bound on
    `WordSystem.cwTube` with ZERO imaginary-part ceiling `B` (fixed `B = 1`, `lam = W ≥ 1`). -/
theorem norm_cwTube_global_poly_le (β r o : ℕ) :
    ∃ (C_tube : ℝ) (d_c d_g : ℕ), 0 ≤ C_tube ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {Gen ι : Type*} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ}
        {V : (Fin 3 → ℝ) → K →L[ℂ] K} {τ : (Fin 3 → ℝ) → ι → ι} {e : ι}
        (S : WordSystem K Gen ι) (_H : S.TubeHyp ord nu c β V τ e),
        ConeDecay S.T V →
        ∀ {g W : ℝ}, 0 < g → g ≤ 1 → 1 ≤ W →
        ∀ (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ) (w : Fin r → Fin 3 → ℂ),
          ∑ j, ord (a j) = o →
          (∀ j : Fin r, ‖ζ j‖ ≤ W ∧ eucl (fun k ↦ (w j k).im) + g ≤ (ζ j).re) →
          ‖S.cwTube τ r a ζ w‖ ≤
            C_tube * c ^ d_c * W ^ d_g * (g⁻¹) ^ d_g * ∏ j, nu (a j) := by
  obtain ⟨C_tube, d_c, _, d_g, hCt_nn, htube_bd⟩ :=
    norm_cwTube_poly_le (le_rfl : (1 : ℝ) ≤ 1) β r o
  refine ⟨C_tube, d_c, d_g, hCt_nn, ?_⟩
  intro K _ _ _ Gen ι ord nu c V τ e S H hcone g W hg0 hg1 hW a ζ w ho hbox
  have hW_pos : 0 < W := lt_of_lt_of_le one_pos hW
  have hp_mem : (ζ, w) ∈ tubeSet r 3 := fun j ↦ by linarith [(hbox j).2, hg0]
  rw [← dilateWordSystem_cwTube_eq S H hcone hW_pos r a hp_mem]
  have hH_dil := dilateWordSystem_tubeHyp S H hW_pos
  have hcone_dil := dilateWordSystem_coneDecay S V hcone hW_pos
  let g' : ℝ := W⁻¹ * g
  have hg'0 : 0 < g' := mul_pos (inv_pos.mpr hW_pos) hg0
  have hg'1 : g' ≤ 1 := by
    have hWinv : W⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW
    calc W⁻¹ * g ≤ 1 * 1 := mul_le_mul hWinv hg1 hg0.le zero_le_one
      _ = 1 := one_mul 1
  have hbox' : ∀ j : Fin r, ‖(W⁻¹ • ζ) j‖ ≤ 1 ∧ ((W⁻¹ • ζ) j).re ≤ 1 ∧
      eucl (fun k ↦ ((W⁻¹ • w) j k).im) + g' ≤ ((W⁻¹ • ζ) j).re := by
    intro j
    have hnorm_j : ‖(W⁻¹ • ζ) j‖ ≤ 1 := by
      change ‖W⁻¹ • ζ j‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le)]
      calc W⁻¹ * ‖ζ j‖ ≤ W⁻¹ * W := mul_le_mul_of_nonneg_left (hbox j).1 (inv_nonneg.mpr hW_pos.le)
        _ = 1 := inv_mul_cancel₀ hW_pos.ne'
    have hre_j : ((W⁻¹ • ζ) j).re ≤ 1 := (Complex.re_le_norm _).trans hnorm_j
    have hgap_j : eucl (fun k ↦ ((W⁻¹ • w) j k).im) + g' ≤ ((W⁻¹ • ζ) j).re := by
      have him_eq : (fun k : Fin 3 ↦ ((W⁻¹ • w) j k).im) =
          W⁻¹ • (fun k : Fin 3 ↦ (w j k).im) := by
        funext k
        change (W⁻¹ • w j k).im = W⁻¹ * (w j k).im
        rw [Complex.real_smul, Complex.im_ofReal_mul]
      have hre_eq : ((W⁻¹ • ζ) j).re = W⁻¹ * (ζ j).re := by
        change (W⁻¹ • ζ j).re = W⁻¹ * (ζ j).re
        rw [Complex.real_smul, Complex.re_ofReal_mul]
      rw [him_eq, hre_eq, eucl_smul_pos (inv_pos.mpr hW_pos)]
      dsimp [g']
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hbox j).2 (inv_nonneg.mpr hW_pos.le)
    exact ⟨hnorm_j, hre_j, hgap_j⟩
  have hbd := htube_bd (dilateWordSystem S W) hH_dil hcone_dil hg'0 hg'1 le_rfl
    a (W⁻¹ • ζ) (W⁻¹ • w) ho hbox'
  have hginv_eq : g'⁻¹ = W * g⁻¹ := by
    dsimp [g']; rw [mul_inv, inv_inv]
  refine hbd.trans_eq ?_
  rw [one_pow, mul_one, hginv_eq, mul_pow]
  ring

/-! ## Section 2. Global Cap-Free All-Arity `HasTubePolyBound m` (`GATP2`) -/

private lemma finset_one_le_prod_gatp {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_nn_gatp {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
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

/-- Pointwise cap-free cone-gap domination: `coneGap4D (imVec4 v) ≤ 1 + ‖v‖`. -/
private lemma coneGap4D_imVec4_le_one_add_norm (v : Fin 4 → ℂ) :
    coneGap4D (imVec4 v) ≤ 1 + ‖v‖ := by
  have h0 : coneGap4D (imVec4 v) ≤ (v 0).im := by
    unfold coneGap4D imVec4
    linarith [Real.sqrt_nonneg ((v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2)]
  have h1 : (v 0).im ≤ ‖v 0‖ := (le_abs_self _).trans (Complex.abs_im_le_norm (v 0))
  have h2 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
  linarith

/-- Cap-free product inequality absorbing `g_min⁻¹` into `∏ j, (1 + ‖ζ j‖) * coneGap4D⁻¹`. -/
private lemma g_min_inv_pow_le_global_prod {m : ℕ} (hne : Finset.univ (α := Fin m).Nonempty)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) (p : ℕ) :
    let g_min : ℝ := min 1 (Finset.univ.inf' hne fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))
    (g_min⁻¹) ^ p ≤
      (∏ j : Fin m, (1 + ‖ζ j‖) ^ p) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))) := by
  intro g_min
  have hfac_ge1 : ∀ j : Fin m, 1 ≤ (1 + ‖ζ j‖) * (coneGap4D (imVec4 (ζ j)))⁻¹ := by
    intro j
    have hpos := coneGap4D_pos (hζ j)
    rw [← div_eq_mul_inv, one_le_div hpos]
    exact coneGap4D_imVec4_le_one_add_norm (ζ j)
  have hgmin_le : g_min⁻¹ ≤ ∏ j : Fin m, ((1 + ‖ζ j‖) * (coneGap4D (imVec4 (ζ j)))⁻¹) := by
    by_cases h1 : 1 ≤ Finset.univ.inf' hne fun j : Fin m ↦ coneGap4D (imVec4 (ζ j))
    · have hgm1 : g_min = 1 := min_eq_left h1
      rw [hgm1, inv_one]
      exact finset_one_le_prod_gatp fun j _ ↦ hfac_ge1 j
    · have hgm_eq : g_min = Finset.univ.inf' hne fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)) :=
        min_eq_right (not_le.mp h1).le
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' hne
        (fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))
      rw [hgm_eq, hj₀]
      have hpos₀ := coneGap4D_pos (hζ j₀)
      have h1j₀ : (coneGap4D (imVec4 (ζ j₀)))⁻¹ ≤
          (1 + ‖ζ j₀‖) * (coneGap4D (imVec4 (ζ j₀)))⁻¹ :=
        le_mul_of_one_le_left (inv_nonneg.mpr hpos₀.le) (by linarith [norm_nonneg (ζ j₀)])
      have herase : 1 ≤ ∏ j ∈ Finset.univ.erase j₀,
          ((1 + ‖ζ j‖) * (coneGap4D (imVec4 (ζ j)))⁻¹) :=
        finset_one_le_prod_gatp fun j _ ↦ hfac_ge1 j
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin m ↦ (1 + ‖ζ j‖) * (coneGap4D (imVec4 (ζ j)))⁻¹) (Finset.mem_univ j₀)]
      exact h1j₀.trans (le_mul_of_one_le_right
        (mul_nonneg (by positivity) (inv_nonneg.mpr hpos₀.le)) herase)
  have hg_min_pos : 0 < g_min := lt_min one_pos
    ((Finset.lt_inf'_iff _).mpr fun j _ ↦ coneGap4D_pos (hζ j))
  calc (g_min⁻¹) ^ p
      ≤ (∏ j : Fin m, ((1 + ‖ζ j‖) * (coneGap4D (imVec4 (ζ j)))⁻¹)) ^ p :=
        pow_le_pow_left₀ (inv_nonneg.mpr hg_min_pos.le) hgmin_le p
    _ = (∏ j : Fin m, (1 + ‖ζ j‖) ^ p) *
          (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))) := by
        rw [Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [_root_.zpow_neg, zpow_natCast, inv_pow]

/-- Cap-free `W ^ d * (g⁻¹) ^ p_tot` assembly into global `HasTubePolyBound` factors. -/
private lemma W_g_global_prod_le {m : ℕ} (hne : Finset.univ (α := Fin m).Nonempty)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) (d_W p_tot : ℕ) :
    let W_sup : ℝ := Finset.univ.sup' hne fun j : Fin m ↦ ‖ζ j‖
    let W : ℝ := 2 * (1 + W_sup)
    let g_min : ℝ := min 1 (Finset.univ.inf' hne fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))
    let g : ℝ := g_min / 2
    W ^ d_W * (g⁻¹) ^ p_tot ≤
      (2 : ℝ) ^ (d_W + p_tot) * (∏ j : Fin m, (1 + ‖ζ j‖) ^ (d_W + p_tot)) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
  intro W_sup W g_min g
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin m ↦ ‖ζ j‖)
  have hW_prod : W ^ d_W ≤ (2 : ℝ) ^ d_W * ∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W := by
    have h1 : (1 + W_sup) ^ d_W ≤ ∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W := by
      change (1 + Finset.univ.sup' hne _) ^ d_W ≤ _
      rw [hj_max]
      have hsingle : (1 + ‖ζ j_max‖) ^ d_W =
          ∏ j : Fin m, if j = j_max then (1 + ‖ζ j‖) ^ d_W else 1 := by simp
      rw [hsingle]
      exact finset_prod_le_prod_nn_gatp
        (fun j _ ↦ by
          by_cases hj : j = j_max
          · simp only [hj, ↓reduceIte]; positivity
          · simp [hj])
        (fun j _ ↦ by
          by_cases hj : j = j_max
          · simp [hj]
          · simp only [hj, ↓reduceIte]; exact one_le_pow₀ (by linarith [norm_nonneg (ζ j)]))
    calc W ^ d_W = (2 : ℝ) ^ d_W * (1 + W_sup) ^ d_W := by dsimp [W]; rw [mul_pow]
      _ ≤ (2 : ℝ) ^ d_W * ∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hg_min_pos : 0 < g_min := lt_min one_pos
    ((Finset.lt_inf'_iff _).mpr fun j _ ↦ coneGap4D_pos (hζ j))
  have hg_eq : g⁻¹ = 2 * g_min⁻¹ := by dsimp [g]; field_simp [hg_min_pos.ne']
  have hg_prod : (g⁻¹) ^ p_tot ≤
      (2 : ℝ) ^ p_tot * (∏ j : Fin m, (1 + ‖ζ j‖) ^ p_tot) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
    rw [hg_eq, mul_pow]
    calc (2 : ℝ) ^ p_tot * (g_min⁻¹) ^ p_tot
        ≤ (2 : ℝ) ^ p_tot * ((∏ j : Fin m, (1 + ‖ζ j‖) ^ p_tot) *
            (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)))) :=
          mul_le_mul_of_nonneg_left (g_min_inv_pow_le_global_prod hne hζ p_tot) (by positivity)
      _ = _ := by ring
  have hprod_add : (∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W) * (∏ j : Fin m, (1 + ‖ζ j‖) ^ p_tot) =
      ∏ j : Fin m, (1 + ‖ζ j‖) ^ (d_W + p_tot) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (pow_add (1 + ‖ζ j‖) d_W p_tot).symm
  calc W ^ d_W * (g⁻¹) ^ p_tot
      ≤ ((2 : ℝ) ^ d_W * ∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W) *
          ((2 : ℝ) ^ p_tot * (∏ j : Fin m, (1 + ‖ζ j‖) ^ p_tot) *
            (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)))) :=
        mul_le_mul hW_prod hg_prod (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ d_W * (2 : ℝ) ^ p_tot) *
          ((∏ j : Fin m, (1 + ‖ζ j‖) ^ d_W) * (∏ j : Fin m, (1 + ‖ζ j‖) ^ p_tot)) *
          (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by ring
    _ = (2 : ℝ) ^ (d_W + p_tot) * (∏ j : Fin m, (1 + ‖ζ j‖) ^ (d_W + p_tot)) *
          (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
        rw [← pow_add, hprod_add]

/-- **`GATP2a` (`tubeKernel_hasGlobalTubePolyBound`):** Unconditional global cap-free
    `HasTubePolyBound m` on `tubeKernel` for EVERY `OffDiagLimitLaws C₀ S` (`1 ≤ C₀`) and
    EVERY arity `m : ℕ` (`m = 0, 1, 2, 3, ...`). -/
theorem tubeKernel_hasGlobalTubePolyBound
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (m : ℕ) :
    HasTubePolyBound m (tubeKernel hC₀ hlaws ho4 hreal m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨‖tubeKernel hC₀ hlaws ho4 hreal 0 0‖, 0, 0, norm_nonneg _, fun ζ _ ↦ ?_⟩
    have hζ0 : ζ = 0 := Subsingleton.elim ζ 0
    rw [hζ0]; simp
  · have hne : Finset.univ (α := Fin m).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨C_tube, d_c, d_g, hCt_nn, htube_bd⟩ := norm_cwTube_global_poly_le 2 m (m + 1)
    let p_tot : ℕ := 2 * d_c + d_g + 4 * (m + 1)
    let C_pre : ℝ := C_tube * (25 : ℝ) ^ d_c * (4 * C₀ * (625 : ℝ)) ^ (m + 1)
    have hCpre_nn : 0 ≤ C_pre := by dsimp [C_pre]; positivity
    let C_tot : ℝ := C_pre * (2 : ℝ) ^ (d_g + p_tot)
    refine ⟨C_tot, d_g + p_tot, p_tot, by dsimp [C_tot]; positivity, fun ζ hζ ↦ ?_⟩
    let g_min : ℝ := min 1 (Finset.univ.inf' hne fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))
    have hg_min_pos : 0 < g_min := lt_min one_pos
      ((Finset.lt_inf'_iff _).mpr fun j _ ↦ coneGap4D_pos (hζ j))
    have hg_min_le1 : g_min ≤ 1 := min_le_left _ _
    have hg_min_le_j : ∀ j : Fin m, g_min ≤ coneGap4D (imVec4 (ζ j)) := fun j ↦
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    let g : ℝ := g_min / 2
    let s₀ : ℝ := g_min / 4
    let μ : ℝ := s₀ / 2
    have hg0 : 0 < g := half_pos hg_min_pos
    have hg1 : g ≤ 1 := by dsimp [g]; linarith
    have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
    have hμ : 0 < μ := by dsimp [μ]; positivity
    let W_sup : ℝ := Finset.univ.sup' hne fun j : Fin m ↦ ‖ζ j‖
    let W : ℝ := 2 * (1 + W_sup)
    have hW_sup_nn : 0 ≤ W_sup :=
      (norm_nonneg (ζ ⟨0, hm_pos⟩)).trans
        (Finset.le_sup' (fun j : Fin m ↦ ‖ζ j‖) (Finset.mem_univ _))
    have hW1 : 1 ≤ W := by dsimp [W]; linarith
    have hz_s₀ : ∀ j : Fin m, eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (ζ j 0).im := by
      intro j
      have hgap : coneGap4D (imVec4 (ζ j)) =
          (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
        unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
      have hgj := hg_min_le_j j; dsimp [s₀]; linarith
    rw [tubeKernel_eq_Ts0 hC₀ hlaws ho4 hreal hs₀ m hz_s₀]
    let p_pt : TP m := shiftGap s₀ (tubeCoord m ζ)
    have hp_mem : p_pt ∈ tubeSet m 3 := fun j ↦ by
      change eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) < (-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)).re
      rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]; linarith [hz_s₀ j]
    have htend := (Ts0_tendsto hC₀ hlaws ho4 hreal hs₀ m hp_mem).norm
    have hbox_p : ∀ j : Fin m, ‖p_pt.1 j‖ ≤ W ∧
        eucl (fun k : Fin 3 ↦ (p_pt.2 j k).im) + g ≤ (p_pt.1 j).re := by
      intro j
      have hj_sup : ‖ζ j‖ ≤ W_sup := Finset.le_sup' (fun l : Fin m ↦ ‖ζ l‖) (Finset.mem_univ j)
      have h2 : ‖ζ j 0‖ ≤ W_sup := (norm_le_pi_norm (ζ j) 0).trans hj_sup
      have hs₀_le : 2 * s₀ ≤ 1 / 2 := by dsimp [s₀]; linarith [hg_min_le1]
      refine ⟨?_, ?_⟩
      · change ‖-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ W
        have h1 : ‖-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ ‖ζ j 0‖ + 2 * s₀ :=
          (norm_sub_le _ _).trans_eq (by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by positivity)])
        dsimp [W]; linarith
      · change eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + g ≤
          (-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)).re
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have hgap : coneGap4D (imVec4 (ζ j)) =
            (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
          unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
        have hgj := hg_min_le_j j; dsimp [g, s₀]; linarith
    have hGn_le : ∀ n : ℕ, ‖Gn (hlaws.osHyp hC₀) hs₀ m n p_pt‖ ≤
        C_pre * (W ^ d_g * (g⁻¹) ^ p_tot) := fun n ↦ by
      let Λ_n : LetterM μ := bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
      have hH := wordSys_tubeHyp hC₀ hlaws hμ
      have hcone := datum_coneDecay (hlaws.osHyp hC₀) ho4
      have ho_len : ∑ _j : Fin (m + 1), ([Λ_n] : List (LetterM μ)).length = m + 1 := by simp
      have hcw := htube_bd (wordSys (hlaws.osHyp hC₀) μ) hH hcone hg0 hg1 hW1
        (fun _ ↦ [Λ_n]) p_pt.1 p_pt.2 ho_len hbox_p
      have hnu_eq : ∏ _j : Fin (m + 1),
          nuL (growA C₀ μ) (lettersOf ([Λ_n] : List (LetterM μ))) = growA C₀ μ ^ (m + 1) := by
        have hl1 : l1n Λ_n.1.g = 1 :=
          l1n_bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
        have e : nuL (growA C₀ μ) (lettersOf ([Λ_n] : List (LetterM μ))) = growA C₀ μ := by
          change nuL (growA C₀ μ) [Λ_n.1] = growA C₀ μ
          rw [nuL_cons, nuL_nil, hl1, mul_one, mul_one]
        rw [Finset.prod_const, e, Finset.card_univ, Fintype.card_fin]
      rw [hnu_eq] at hcw
      have hginv1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).mpr hg1
      have h2μ : (2 * μ)⁻¹ = 2 * g⁻¹ := by
        dsimp [μ, s₀, g]; field_simp [hg_min_pos.ne']; ring
      have hgrowC : growC μ ≤ 25 * (g⁻¹) ^ 2 := by
        unfold growC; rw [h2μ]
        have : 1 + 2 * g⁻¹ ≤ 5 * g⁻¹ := by linarith
        calc (1 + 2 * g⁻¹) ^ 2 ≤ (5 * g⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = 25 * (g⁻¹) ^ 2 := by ring
      have hgrowA : growA C₀ μ ≤ (4 * C₀ * 625) * (g⁻¹) ^ 4 := by
        unfold growA; rw [h2μ]
        have : 1 + 2 * g⁻¹ ≤ 5 * g⁻¹ := by linarith
        calc 4 * C₀ * (1 + 2 * g⁻¹) ^ 4
            ≤ 4 * C₀ * (5 * g⁻¹) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 4) (by positivity)
          _ = (4 * C₀ * 625) * (g⁻¹) ^ 4 := by ring
      have hc_pow : (growC μ) ^ d_c ≤ (25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c) := by
        calc (growC μ) ^ d_c ≤ (25 * (g⁻¹) ^ 2) ^ d_c :=
              pow_le_pow_left₀ (by unfold growC; positivity) hgrowC d_c
          _ = (25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c) := by rw [mul_pow, ← pow_mul]
      have hA_pow : (growA C₀ μ) ^ (m + 1) ≤
          (4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1)) := by
        calc (growA C₀ μ) ^ (m + 1) ≤ ((4 * C₀ * 625) * (g⁻¹) ^ 4) ^ (m + 1) :=
              pow_le_pow_left₀ (by unfold growA; positivity) hgrowA (m + 1)
          _ = (4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1)) := by rw [mul_pow, ← pow_mul]
      have hnorm_G : ‖Gn (hlaws.osHyp hC₀) hs₀ m n p_pt‖ ≤
          ‖(wordSys (hlaws.osHyp hC₀) μ).cwTube tauM m (fun _ ↦ [Λ_n]) p_pt.1 p_pt.2‖ := by
        change ‖inner ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))) _‖ ≤ _
        have h := norm_inner_le_norm (𝕜 := ℂ) (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))
          ((wordSys (hlaws.osHyp hC₀) μ).cwTube tauM m (fun _ ↦ [Λ_n]) p_pt.1 p_pt.2)
        rwa [norm_osVacuumC, one_mul] at h
      refine hnorm_G.trans (hcw.trans ?_)
      calc C_tube * growC μ ^ d_c * W ^ d_g * (g⁻¹) ^ d_g * growA C₀ μ ^ (m + 1)
          ≤ C_tube * ((25 : ℝ) ^ d_c * (g⁻¹) ^ (2 * d_c)) * W ^ d_g * (g⁻¹) ^ d_g *
              ((4 * C₀ * 625) ^ (m + 1) * (g⁻¹) ^ (4 * (m + 1))) := by
            refine mul_le_mul ?_ hA_pow (by unfold growA; positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc_pow hCt_nn) (by positivity)) (by positivity)
        _ = C_pre * (W ^ d_g * (g⁻¹) ^ p_tot) := by
            dsimp [C_pre, p_tot]
            rw [pow_add (g⁻¹) (2 * d_c + d_g) (4 * (m + 1)), pow_add (g⁻¹) (2 * d_c) d_g]
            ring
    have hTs0_le := le_of_tendsto htend (Eventually.of_forall hGn_le)
    refine hTs0_le.trans ?_
    have hWg := W_g_global_prod_le hne hζ d_g p_tot
    calc C_pre * (W ^ d_g * (g⁻¹) ^ p_tot)
        ≤ C_pre * ((2 : ℝ) ^ (d_g + p_tot) * (∏ j : Fin m, (1 + ‖ζ j‖) ^ (d_g + p_tot)) *
            (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)))) :=
          mul_le_mul_of_nonneg_left hWg hCpre_nn
      _ = C_tot * (∏ j : Fin m, (1 + ‖ζ j‖) ^ (d_g + p_tot)) *
            (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
          dsimp [C_tot]; ring

/-- **`GATP2b` (`mcTubeKernel_hasGlobalTubePolyBound`):** Unconditional global cap-free
    `HasTubePolyBound m` on `mcTubeKernel` for EVERY arity `m : ℕ` (`m = 0, 1, 2, 3, ...`) and
    EVERY channel tuple `αs : Fin (m + 1) → ι`. -/
theorem mcTubeKernel_hasGlobalTubePolyBound {ι : Type*}
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign)
    (hPerm : ∀ (n : ℕ) (αs : Fin n → ι) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F) = S_mix n αs F)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hReal : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S_mix n αs F).im = 0)
    (w : ι → ℂ) (hw_norm : ∀ α : ι, ‖w α‖ = 1)
    (hw_dual : ∀ α : ι, star (w α) * (θ_sign α : ℂ) = w α)
    {C_chan : ι → ℝ} (hC_ge1 : ∀ α : ι, 1 ≤ C_chan α)
    {p_chan : ι → ℕ}
    (hShell_growth : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (p_chan (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F.1 x‖)
    (V : (Fin 3 → ℝ) → OSHilbertC (mcOSData hmc) →L[ℂ] OSHilbertC (mcOSData hmc))
    (hV_comm : ∀ {t : ℝ}, 0 < t → ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)),
      osSemigroupC (mcOSData hmc) t (V y v) = V y (osSemigroupC (mcOSData hmc) t v))
    (hV_wick : ∀ (y : Fin 3 → ℝ) (Q : MCPChain ι),
      V y (mcWickVec hmc w Q) = mcWickVec hmc w (mcStransChain y Q))
    (hV_cont : ∀ v : OSHilbertC (mcOSData hmc), Continuous (fun y : Fin 3 → ℝ ↦ V y v))
    (hV_norm : ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)), ‖V y v‖ ≤ ‖v‖)
    (hcone : ConeDecay (osSemigroupC (mcOSData hmc)) V)
    (m : ℕ) (αs : Fin (m + 1) → ι) :
    HasTubePolyBound m (mcTubeKernel hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1
      hShell_growth V hV_comm hV_wick hV_cont hV_norm hcone m αs) := by
  let T_ker := mcTubeKernel hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1
    hShell_growth V hV_comm hV_wick hV_cont hV_norm hcone m αs
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨‖T_ker 0‖, 0, 0, norm_nonneg _, fun ζ _ ↦ ?_⟩
    have hζ0 : ζ = 0 := Subsingleton.elim ζ 0
    rw [hζ0]; simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; exact le_rfl
  · have hne : Finset.univ (α := Fin m).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨C_tube, d_c, d_g, hCt_nn, htube_bd⟩ := norm_cwTube_global_poly_le 2 m (m + 1)
    let P_sum : ℕ := ∑ i : Fin (m + 1), p_chan (αs i)
    let p_tot : ℕ := d_g + P_sum
    let C_α : ℝ := ∏ i : Fin (m + 1), (4 * C_chan (αs i) * (2 : ℝ) ^ (p_chan (αs i)))
    have hCα_nn : 0 ≤ C_α := Finset.prod_nonneg fun i _ ↦ by
      have := hC_ge1 (αs i); positivity
    let C_pre : ℝ := C_tube * (2 : ℝ) ^ d_c * C_α
    have hCpre_nn : 0 ≤ C_pre := by dsimp [C_pre]; positivity
    let C_tot : ℝ := C_pre * (2 : ℝ) ^ (d_g + p_tot)
    refine ⟨C_tot, d_g + p_tot, p_tot, by dsimp [C_tot]; positivity, fun ζ hζ ↦ ?_⟩
    let g_min : ℝ := min 1 (Finset.univ.inf' hne fun j : Fin m ↦ coneGap4D (imVec4 (ζ j)))
    have hg_min_pos : 0 < g_min := lt_min one_pos
      ((Finset.lt_inf'_iff _).mpr fun j _ ↦ coneGap4D_pos (hζ j))
    have hg_min_le1 : g_min ≤ 1 := min_le_left _ _
    have hg_min_le_j : ∀ j : Fin m, g_min ≤ coneGap4D (imVec4 (ζ j)) := fun j ↦
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    let g : ℝ := g_min / 2
    let s₀ : ℝ := g_min / 4
    let μ : ℝ := s₀ / 2
    have hg0 : 0 < g := half_pos hg_min_pos
    have hg1 : g ≤ 1 := by dsimp [g]; linarith
    have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
    have hμ : 0 < μ := by dsimp [μ]; positivity
    let W_sup : ℝ := Finset.univ.sup' hne fun j : Fin m ↦ ‖ζ j‖
    let W : ℝ := 2 * (1 + W_sup)
    have hW_sup_nn : 0 ≤ W_sup :=
      (norm_nonneg (ζ ⟨0, hm_pos⟩)).trans
        (Finset.le_sup' (fun j : Fin m ↦ ‖ζ j‖) (Finset.mem_univ _))
    have hW1 : 1 ≤ W := by dsimp [W]; linarith
    have hz_s₀ : ∀ j : Fin m, eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (ζ j 0).im := by
      intro j
      have hgap : coneGap4D (imVec4 (ζ j)) =
          (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
        unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
      have hgj := hg_min_le_j j; dsimp [s₀]; linarith
    change ‖T_ker ζ‖ ≤ _
    dsimp [T_ker]
    rw [mcTubeKernel_eq_mcTs0 hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1 hShell_growth
      V hV_comm hV_wick hV_cont hV_norm hcone hs₀ m αs hz_s₀]
    let p_pt : TP m := shiftGap s₀ (tubeCoord m ζ)
    have hp_mem : p_pt ∈ tubeSet m 3 := fun j ↦ by
      change eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) < (-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)).re
      rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]; linarith [hz_s₀ j]
    have htend := (mcTs0_tendsto hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1 hShell_growth
      V hV_comm hV_wick hV_cont hV_norm hcone hs₀ m αs hp_mem).norm
    have hbox_p : ∀ j : Fin m, ‖p_pt.1 j‖ ≤ W ∧
        eucl (fun k : Fin 3 ↦ (p_pt.2 j k).im) + g ≤ (p_pt.1 j).re := by
      intro j
      have hj_sup : ‖ζ j‖ ≤ W_sup := Finset.le_sup' (fun l : Fin m ↦ ‖ζ l‖) (Finset.mem_univ j)
      have h2 : ‖ζ j 0‖ ≤ W_sup := (norm_le_pi_norm (ζ j) 0).trans hj_sup
      have hs₀_le : 2 * s₀ ≤ 1 / 2 := by dsimp [s₀]; linarith [hg_min_le1]
      refine ⟨?_, ?_⟩
      · change ‖-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ W
        have h1 : ‖-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ ‖ζ j 0‖ + 2 * s₀ :=
          (norm_sub_le _ _).trans_eq (by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by positivity)])
        dsimp [W]; linarith
      · change eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + g ≤
          (-Complex.I * ζ j 0 - ((2 * s₀ : ℝ) : ℂ)).re
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have hgap : coneGap4D (imVec4 (ζ j)) =
            (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
          unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
        have hgj := hg_min_le_j j; dsimp [g, s₀]; linarith
    have hmin_eq : min 1 (2 * μ) = g / 2 := by
      have hle : 2 * μ ≤ 1 := by dsimp [μ, s₀]; linarith [hg_min_le1]
      rw [min_eq_right hle]; dsimp [μ, s₀, g]; ring
    have hnu_prod : ∀ n : ℕ,
        (∏ i : Fin (m + 1),
          mcNuL C_chan p_chan μ (mcLettersOf
            [(αs i, bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n))])) =
          C_α * (g⁻¹) ^ P_sum := fun n ↦ by
      have hginv : (min 1 (2 * μ))⁻¹ = 2 * g⁻¹ := by
        rw [hmin_eq]; field_simp [hg0.ne']
      calc (∏ i : Fin (m + 1),
            mcNuL C_chan p_chan μ (mcLettersOf
              [(αs i, bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n))]))
          = ∏ i : Fin (m + 1),
              (4 * C_chan (αs i) * (2 : ℝ) ^ (p_chan (αs i))) * (g⁻¹) ^ (p_chan (αs i)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            change mcNuL C_chan p_chan μ [(αs i, _)] = _
            unfold mcNuL
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              l1n_bumpLetterM]
            rw [hginv, mul_pow]
            ring
        _ = C_α * (g⁻¹) ^ P_sum := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hGn_le : ∀ n : ℕ, ‖mcGn hmc w hs₀ m n αs p_pt‖ ≤
        C_pre * (W ^ d_g * (g⁻¹) ^ p_tot) := fun n ↦ by
      let Λ := bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)
      have hTH := mcWordSys_tubeHyp hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1
        hShell_growth V hV_comm hV_wick hV_cont hV_norm hμ
      have ho_len : (∑ _i : Fin (m + 1), ([(αs _i, Λ)] : List (MCLetterM ι μ)).length) =
          m + 1 := by simp
      have hcw := htube_bd (mcWordSys hmc w μ) hTH hcone hg0 hg1 hW1
        (fun i ↦ [(αs i, Λ)]) p_pt.1 p_pt.2 ho_len hbox_p
      rw [hnu_prod n] at hcw
      have hinn : ‖mcGn hmc w hs₀ m n αs p_pt‖ ≤
          ‖(mcWordSys hmc w μ).cwTube mcTauM m (fun i ↦ [(αs i, Λ)]) p_pt.1 p_pt.2‖ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (osVacuumC (mcOSData hmc))
          ((mcWordSys hmc w μ).cwTube mcTauM m (fun i ↦ [(αs i, Λ)]) p_pt.1 p_pt.2)
        rwa [norm_osVacuumC, one_mul] at h
      refine (hinn.trans hcw).trans_eq ?_
      dsimp [C_pre, p_tot]
      rw [pow_add (g⁻¹) d_g P_sum]; ring
    have hTs0_le := le_of_tendsto htend (Eventually.of_forall hGn_le)
    refine hTs0_le.trans ?_
    have hWg := W_g_global_prod_le hne hζ d_g p_tot
    calc C_pre * (W ^ d_g * (g⁻¹) ^ p_tot)
        ≤ C_pre * ((2 : ℝ) ^ (d_g + p_tot) * (∏ j : Fin m, (1 + ‖ζ j‖) ^ (d_g + p_tot)) *
            (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)))) :=
          mul_le_mul_of_nonneg_left hWg hCpre_nn
      _ = C_tot * (∏ j : Fin m, (1 + ‖ζ j‖) ^ (d_g + p_tot)) *
            (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
          dsimp [C_tot]; ring

/-- **`GATP2c` (`mcSystemTubeKernel_hasGlobalTubePolyBound`):** Unconditional global cap-free
    `HasTubePolyBound m` on `mcSystemTubeKernel` for EVERY `MCTensorSO4System`, EVERY arity
    `m : ℕ` (`m = 0, 1, 2, 3, ...`), and EVERY channel tuple `αs : Fin (m + 1) → FullChannelIdx4D`
    (completely resolving the `m ≥ 2` wall left open in `Wall-5 §30.3`). -/
theorem mcSystemTubeKernel_hasGlobalTubePolyBound
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D) :
    HasTubePolyBound m (mcSystemTubeKernel sys hTimeRefl m αs) :=
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  let hw_norm : ∀ α, ‖w α‖ = 1 :=
    fun α ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) α).1
  let hw_dual : ∀ α, star (w α) * (θ_sign α : ℂ) = w α :=
    fun α ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot α).1
  let hV := mcSpaceOpC_laws sys.hmc_os w
  mcTubeKernel_hasGlobalTubePolyBound sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm
    hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) m αs

/-- **`GATP2d` (`mcTubeStateKernel_global_poly_le`):** Unconditional global cap-free polynomial
    temperedness of the Hilbert-space-valued `mcTubeStateKernel` on ALL of `ForwardTubeSet (m + 1)`
    with ZERO `‖imVec4 (ζ j)‖ ≤ R` cap! -/
theorem mcTubeStateKernel_global_poly_le {ι : Type*}
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign)
    (hPerm : ∀ (n : ℕ) (αs : Fin n → ι) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F) = S_mix n αs F)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hReal : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S_mix n αs F).im = 0)
    (w : ι → ℂ) (hw_norm : ∀ α : ι, ‖w α‖ = 1)
    (hw_dual : ∀ α : ι, star (w α) * (θ_sign α : ℂ) = w α)
    {C_chan : ι → ℝ} (hC_ge1 : ∀ α : ι, 1 ≤ C_chan α)
    {p_chan : ι → ℕ}
    (hShell_growth : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (p_chan (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F.1 x‖)
    (V : (Fin 3 → ℝ) → OSHilbertC (mcOSData hmc) →L[ℂ] OSHilbertC (mcOSData hmc))
    (hV_comm : ∀ {t : ℝ}, 0 < t → ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)),
      osSemigroupC (mcOSData hmc) t (V y v) = V y (osSemigroupC (mcOSData hmc) t v))
    (hV_wick : ∀ (y : Fin 3 → ℝ) (Q : MCPChain ι),
      V y (mcWickVec hmc w Q) = mcWickVec hmc w (mcStransChain y Q))
    (hV_cont : ∀ v : OSHilbertC (mcOSData hmc), Continuous (fun y : Fin 3 → ℝ ↦ V y v))
    (hV_norm : ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)), ‖V y v‖ ≤ ‖v‖)
    (hcone : ConeDecay (osSemigroupC (mcOSData hmc)) V)
    (m : ℕ) (αs : Fin (m + 1) → ι) :
    ∃ (C : ℝ) (M p : ℕ), 0 ≤ C ∧
      ∀ ζ : Fin (m + 1) → Fin 4 → ℂ, ζ ∈ ForwardTubeSet (m + 1) →
        ‖mcTubeStateKernel hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1 hShell_growth
            V hV_comm hV_wick hV_cont hV_norm hcone m αs ζ‖ ≤
          C * (∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ M) *
            (∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))) := by
  obtain ⟨C_tube, d_c, d_g, hCt_nn, htube_bd⟩ := norm_cwTube_global_poly_le 2 (m + 1) (m + 1)
  let P_sum : ℕ := ∑ i : Fin (m + 1), p_chan (αs i)
  let p_tot : ℕ := d_g + P_sum
  let C_α : ℝ := ∏ i : Fin (m + 1), (4 * C_chan (αs i) * (2 : ℝ) ^ (p_chan (αs i)))
  have hCα_nn : 0 ≤ C_α := Finset.prod_nonneg fun i _ ↦ by
    have := hC_ge1 (αs i); positivity
  let C_pre : ℝ := C_tube * (2 : ℝ) ^ d_c * C_α
  have hCpre_nn : 0 ≤ C_pre := by dsimp [C_pre]; positivity
  let C_tot : ℝ := C_pre * (2 : ℝ) ^ (d_g + p_tot)
  refine ⟨C_tot, d_g + p_tot, p_tot, by dsimp [C_tot]; positivity, fun ζ hζ ↦ ?_⟩
  let g_min : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty
    (fun j : Fin (m + 1) ↦ coneGap4D (imVec4 (ζ j))))
  have hg_min_pos : 0 < g_min := lt_min one_pos
    ((Finset.lt_inf'_iff _).mpr fun j _ ↦ coneGap4D_pos (hζ j))
  have hg_min_le1 : g_min ≤ 1 := min_le_left _ _
  have hg_min_le_j : ∀ j : Fin (m + 1), g_min ≤ coneGap4D (imVec4 (ζ j)) := fun j ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  let g : ℝ := g_min / 2
  let s₀ : ℝ := g_min / 4
  let μ : ℝ := s₀ / 2
  have hg0 : 0 < g := half_pos hg_min_pos
  have hg1 : g ≤ 1 := by dsimp [g]; linarith
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let W_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) ↦ ‖ζ j‖)
  let W : ℝ := 2 * (1 + W_sup)
  have hW_sup_nn : 0 ≤ W_sup :=
    (norm_nonneg (ζ 0)).trans (Finset.le_sup' (fun j : Fin (m + 1) ↦ ‖ζ j‖) (Finset.mem_univ 0))
  have hW1 : 1 ≤ W := by dsimp [W]; linarith
  have hz_s₀ : ∀ j : Fin (m + 1),
      eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (ζ j 0).im := fun j ↦ by
    have hgap : coneGap4D (imVec4 (ζ j)) =
        (ζ j 0).im - eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) := by
      unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
    have hgj := hg_min_le_j j; dsimp [s₀]; linarith
  rw [mcTubeStateKernel_eq_mcVs0 hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1 hShell_growth
    V hV_comm hV_wick hV_cont hV_norm hcone hs₀ m αs hz_s₀]
  let p_pt : TP (m + 1) := shiftGapState s₀ (tubeCoord (m + 1) ζ)
  have hp_mem : p_pt ∈ tubeSet (m + 1) 3 :=
    shiftGapState_mem_tubeSet_of_narrow hs₀.le fun j ↦ by
      change eucl (fun k : Fin 3 ↦ (ζ j k.succ).im) + 2 * s₀ < (-Complex.I * ζ j 0).re
      rw [re_neg_I_mul]; exact hz_s₀ j
  have htend := (mcVs0_tendsto hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1 hShell_growth
    V hV_comm hV_wick hV_cont hV_norm hcone hs₀ m αs hp_mem).norm
  have hbox_p : ∀ j : Fin (m + 1), ‖p_pt.1 j‖ ≤ W ∧
      eucl (fun k : Fin 3 ↦ (p_pt.2 j k).im) + g ≤ (p_pt.1 j).re := by
    intro j
    have hs₀_le : 2 * s₀ ≤ 1 / 2 := by dsimp [s₀]; linarith [hg_min_le1]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · refine ⟨?_, ?_⟩
      · change ‖-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)‖ ≤ W
        have h1 : ‖-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)‖ ≤ ‖ζ 0 0‖ + s₀ :=
          (norm_sub_le _ _).trans_eq (by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hs₀])
        have h20 : ‖ζ 0 0‖ ≤ W_sup := (norm_le_pi_norm (ζ 0) 0).trans
          (Finset.le_sup' (fun l : Fin (m + 1) ↦ ‖ζ l‖) (Finset.mem_univ 0))
        dsimp [W]; linarith
      · change eucl (fun k : Fin 3 ↦ (ζ 0 k.succ).im) + g ≤
          (-Complex.I * ζ 0 0 - ((s₀ : ℝ) : ℂ)).re
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have hgap0 : coneGap4D (imVec4 (ζ 0)) =
            (ζ 0 0).im - eucl (fun k : Fin 3 ↦ (ζ 0 k.succ).im) := by
          unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
        have hgj0 := hg_min_le_j 0; dsimp [g, s₀]; linarith
    · refine ⟨?_, ?_⟩
      · change ‖-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ W
        have h1 : ‖-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)‖ ≤ ‖ζ i.succ 0‖ + 2 * s₀ :=
          (norm_sub_le _ _).trans_eq (by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by positivity)])
        have h2i : ‖ζ i.succ 0‖ ≤ W_sup := (norm_le_pi_norm (ζ i.succ) 0).trans
          (Finset.le_sup' (fun l : Fin (m + 1) ↦ ‖ζ l‖) (Finset.mem_univ i.succ))
        dsimp [W]; linarith
      · change eucl (fun k : Fin 3 ↦ (ζ i.succ k.succ).im) + g ≤
          (-Complex.I * ζ i.succ 0 - ((2 * s₀ : ℝ) : ℂ)).re
        rw [Complex.sub_re, re_neg_I_mul, Complex.ofReal_re]
        have hgapi : coneGap4D (imVec4 (ζ i.succ)) =
            (ζ i.succ 0).im - eucl (fun k : Fin 3 ↦ (ζ i.succ k.succ).im) := by
          unfold coneGap4D eucl imVec4; rw [Fin.sum_univ_three]; rfl
        have hgji := hg_min_le_j i.succ; dsimp [g, s₀]; linarith
  have hmin_eq : min 1 (2 * μ) = g / 2 := by
    have hle : 2 * μ ≤ 1 := by dsimp [μ, s₀]; linarith [hg_min_le1]
    rw [min_eq_right hle]; dsimp [μ, s₀, g]; ring
  have hnu_prod : ∀ n : ℕ,
      (∏ j : Fin (m + 1 + 1),
        mcNuL C_chan p_chan μ (mcLettersOf (mcStateLetters s₀ hs₀ m n αs j))) =
      C_α * (g⁻¹) ^ P_sum := fun n ↦ by
    rw [mcStateLetters_nu_prod C_chan p_chan s₀ hs₀ m n αs]
    have hginv : (min 1 (2 * (s₀ / 2)))⁻¹ = 2 * g⁻¹ := by
      change (min 1 (2 * μ))⁻¹ = 2 * g⁻¹
      rw [hmin_eq]; field_simp [hg0.ne']
    calc (∏ i : Fin (m + 1),
          (4 * C_chan (αs i) * ((min 1 (2 * (s₀ / 2)))⁻¹) ^ (p_chan (αs i))))
        = ∏ i : Fin (m + 1),
            (4 * C_chan (αs i) * (2 : ℝ) ^ (p_chan (αs i))) * (g⁻¹) ^ (p_chan (αs i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hginv, mul_pow]; ring
      _ = C_α * (g⁻¹) ^ P_sum := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hVn_le : ∀ n : ℕ, ‖mcVn hmc w hs₀ m n αs p_pt‖ ≤
      C_pre * (W ^ d_g * (g⁻¹) ^ p_tot) := fun n ↦ by
    have hTH := mcWordSys_tubeHyp hmc hPerm hTimeRefl hReal w hw_norm hw_dual hC_ge1
      hShell_growth V hV_comm hV_wick hV_cont hV_norm hμ
    have ho_len := mcStateLetters_ord_sum s₀ hs₀ m n αs
    have hcw := htube_bd (mcWordSys hmc w μ) hTH hcone hg0 hg1 hW1
      (mcStateLetters s₀ hs₀ m n αs) p_pt.1 p_pt.2 ho_len hbox_p
    rw [hnu_prod n] at hcw
    refine hcw.trans_eq ?_
    dsimp [C_pre, p_tot]
    rw [pow_add (g⁻¹) d_g P_sum]; ring
  have hVs0_le := le_of_tendsto htend (Eventually.of_forall hVn_le)
  refine hVs0_le.trans ?_
  have hWg := W_g_global_prod_le Finset.univ_nonempty hζ d_g p_tot
  calc C_pre * (W ^ d_g * (g⁻¹) ^ p_tot)
      ≤ C_pre * ((2 : ℝ) ^ (d_g + p_tot) * (∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ (d_g + p_tot)) *
          (∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ)))) :=
        mul_le_mul_of_nonneg_left hWg hCpre_nn
    _ = C_tot * (∏ j : Fin (m + 1), (1 + ‖ζ j‖) ^ (d_g + p_tot)) *
          (∏ j : Fin (m + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p_tot : ℤ))) := by
        dsimp [C_tot]; ring

/-! ## Section 3. Sharp Separation Foil: Bounded-Im vs. Global Poly Bound (`GATP3`) -/

/-- **`GATP3` (`exp_neg_I_boundedIm_refutes_global_tubePolyBound`):** The entire kernel
    `T_exp(ζ) = exp(-i ζ₀⁰)` satisfies `DifferentiableOn` and `HasBoundedImTubePolyBound 1`,
    yet strictly refutes global `HasTubePolyBound 1` along `ζ(t) = (i t, 0, 0, 0)` as `t → ∞`. -/
theorem exp_neg_I_boundedIm_refutes_global_tubePolyBound :
    let T_exp : (Fin 1 → Fin 4 → ℂ) → ℂ := fun ζ ↦ Complex.exp (-Complex.I * ζ 0 0)
    DifferentiableOn ℂ T_exp (ForwardTubeSet 1) ∧
      HasBoundedImTubePolyBound 1 T_exp ∧
      ¬ HasTubePolyBound 1 T_exp := by
  intro T_exp
  refine ⟨?_, ?_, ?_⟩
  · have hcoord : Differentiable ℂ (fun ζ : Fin 1 → Fin 4 → ℂ ↦ ζ 0 0) :=
      Differentiable.comp
        (g := fun v : Fin 4 → ℂ ↦ v 0) (f := fun ζ : Fin 1 → Fin 4 → ℂ ↦ ζ 0)
        (differentiable_apply (0 : Fin 4)) (differentiable_apply (0 : Fin 1))
    exact (((differentiable_const (-Complex.I)).mul hcoord).cexp).differentiableOn
  · intro R _hR
    refine ⟨Real.exp R, 0, 0, (Real.exp_pos R).le, fun ζ _ hζ_im ↦ ?_⟩
    simp only [Nat.cast_zero, neg_zero, pow_zero, zpow_zero, Finset.prod_const_one, mul_one]
    dsimp [T_exp]
    rw [Complex.norm_exp, re_neg_I_mul]
    have him0 : (ζ 0 0).im ≤ ‖imVec4 (ζ 0)‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (imVec4 (ζ 0)) 0)
    exact Real.exp_le_exp.mpr (him0.trans (hζ_im 0))
  · rintro ⟨C, M, p, hC, hbd⟩
    have hdom : ∀ t : ℝ, 1 ≤ t → 1 ≤ (C * (2 : ℝ) ^ M) * (t ^ M * Real.exp (-t)) := by
      intro t ht1
      have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
      let ζ_t : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 t (fun _ ↦ 0)
      have hmem : ζ_t ∈ ForwardTubeSet 1 := fun _ ↦ imVec4_wickVec4 ht0 (fun _ ↦ 0)
      have hstep := hbd ζ_t hmem
      simp only [Fin.prod_univ_one] at hstep
      have hTnorm : ‖T_exp ζ_t‖ = Real.exp t := by
        dsimp [T_exp, ζ_t, wickVec4]
        simp only [Complex.norm_exp]
        have hre : (-Complex.I * (Complex.I * (t : ℂ))).re = t := by
          have heq : -Complex.I * (Complex.I * (t : ℂ)) = (t : ℂ) := by
            linear_combination (-(t : ℂ)) * Complex.I_sq
          rw [heq, Complex.ofReal_re]
        rw [hre]
      have hznorm : ‖ζ_t 0‖ ≤ t := by
        refine (pi_norm_le_iff_of_nonneg ht0.le).mpr fun μ ↦ ?_
        fin_cases μ
        · change ‖Complex.I * (t : ℂ)‖ ≤ t
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        · simp [ζ_t, wickVec4, ht0.le]
        · simp [ζ_t, wickVec4, ht0.le]
        · simp [ζ_t, wickVec4, ht0.le]
      have hgap : coneGap4D (imVec4 (ζ_t 0)) = t := by
        unfold coneGap4D imVec4
        simp [ζ_t, wickVec4, Real.sqrt_zero]
      have h1plus : (1 + ‖ζ_t 0‖) ^ M ≤ (2 : ℝ) ^ M * t ^ M := by
        have hle : 1 + ‖ζ_t 0‖ ≤ 2 * t := by linarith
        calc (1 + ‖ζ_t 0‖) ^ M ≤ (2 * t) ^ M := pow_le_pow_left₀ (by positivity) hle M
          _ = (2 : ℝ) ^ M * t ^ M := mul_pow 2 t M
      have hgap_inv : (coneGap4D (imVec4 (ζ_t 0))) ^ (-(p : ℤ)) ≤ 1 := by
        rw [hgap, _root_.zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
      have hexp_le : Real.exp t ≤ C * ((2 : ℝ) ^ M * t ^ M) := by
        rw [hTnorm] at hstep
        refine hstep.trans ?_
        calc C * (1 + ‖ζ_t 0‖) ^ M * (coneGap4D (imVec4 (ζ_t 0))) ^ (-(p : ℤ))
            ≤ C * ((2 : ℝ) ^ M * t ^ M) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1plus hC) hgap_inv
                (by rw [hgap, _root_.zpow_neg, zpow_natCast]; positivity) (by positivity)
          _ = C * ((2 : ℝ) ^ M * t ^ M) := mul_one _
      have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-t)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have htend : Tendsto (fun t : ℝ ↦ (C * (2 : ℝ) ^ M) * (t ^ M * Real.exp (-t)))
        atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).const_mul (C * (2 : ℝ) ^ M)
      rwa [mul_zero] at h
    have hge1 : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.eventually_atTop.mpr ⟨1, hdom⟩)
    linarith

/-! ## Section 4. Genuine 4D `SU(2)` Lattice-Measure `ymExpect4D` Realization (`GATP4`) -/

/-- **`GATP4` (`su2_haar_ultralocal_global_tubePolyBound`):** Genuine 4D `SU(2)` lattice Wilson
    measure realization (`ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)`, `2 ≤ M`).
    For every plaquette `p₀` on the periodic 4D torus `(cube4 M)`, the ultralocal `(m + 1)`-point
    kernel `T_su2 m p₀ ζ := ((ymExpect4D ... (charPlaq ^ (m + 1)) : ℝ) : ℂ)` satisfies:
    (1) holomorphicity on `ForwardTubeSet m`,
    (2) global cap-free `HasTubePolyBound m` with sharp constant `2 ^ (m + 1)` (`M = 0, p = 0`),
    (3) exact Haar moments `T_su2 0 = 0`, `T_su2 1 = 1`, and `T_su2 3 = 2` (exact non-Gaussian
        fourth cumulant `-1`). -/
theorem su2_haar_ultralocal_global_tubePolyBound
    {M : ℕ} [∀ μ : Fin 4, NeZero (cube4 M μ)] (hM : 2 ≤ M) (p₀ : Plaquette4D (cube4 M)) :
    let T_su2 : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ := fun m _ ↦
      ((ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) ^ (m + 1)) : ℝ) : ℂ)
    (∀ m : ℕ, DifferentiableOn ℂ (T_su2 m) (ForwardTubeSet m)) ∧
      (∀ m : ℕ, HasTubePolyBound m (T_su2 m)) ∧
      (∀ ζ : Fin 0 → Fin 4 → ℂ, T_su2 0 ζ = 0) ∧
      (∀ ζ : Fin 1 → Fin 4 → ℂ, T_su2 1 ζ = 1) ∧
      (∀ ζ : Fin 3 → Fin 4 → ℂ, T_su2 3 ζ = 2) := by
  have hp₀ : 1 < cube4 M p₀.2.1.2 := by unfold cube4; omega
  have hχ_cont : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  intro T_su2
  have hval_haar : ∀ m : ℕ,
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) ^ (m + 1)) =
      ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ^ (m + 1) ∂(probHaar SU2Group) :=
    fun m ↦ ymExpect4D_beta_zero_plaquette su2GaugeCarrier.wilsonPlaq p₀ hp₀ (hχ_cont.pow (m + 1))
  refine ⟨fun m ↦ (differentiable_const _).differentiableOn, fun m ↦ ?_, fun _ ↦ ?_,
    fun _ ↦ ?_, fun _ ↦ ?_⟩
  · refine ⟨(2 : ℝ) ^ (m + 1), 0, 0, by positivity, fun _ _ ↦ ?_⟩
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
  · dsimp [T_su2]
    rw [hval_haar 0, su2_haar_char_moment_one, Complex.ofReal_zero]
  · dsimp [T_su2]
    rw [hval_haar 1, su2_haar_char_moment_two, Complex.ofReal_one]
  · dsimp [T_su2]
    rw [hval_haar 3, su2_haar_char_moment_four]
    norm_num

end

end Aperanton.GlobalAllArityTubePolyBound4D
