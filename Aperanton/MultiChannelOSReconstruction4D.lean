/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOffDiagExtraction4D
import Aperanton.RadialTwoPointAndStressWard4D
import Aperanton.MultiChannelWightmanAndEMT4D
import Aperanton.OSGlobalPoincareGroupLaw4D
import Aperanton.OSBoostForwardCone4D
import Aperanton.OSEnergyRealTime4D

/-!
# Multi-Channel Borchers–GNS Reconstruction, Bochner–Poisson Forward-Tube Holomorphy, Complex
`SO(4, ℂ)` Tensor Covariance, and Slab-Ordered `OSData` in 4D

Serves `DOCS/III-MULTI-CHANNEL-CURVATURE-EMT-AND-QUOTIENT-SYNTHESIS-4D-PREREGISTRATION.md` (§3.3)
and `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`
(`MCR1`–`MCR6`).

## Summary of Sections

1. **Graded Multi-Channel Borchers Algebra and GNS Hilbert Space (`mcGNSHilbert`, `mcGNSState`,
   `mcGNSChannelState`, `separableSpace_mcGNSHilbert`, `exists_mcGNSIotaCore`):**
   Complete separable complex Hilbert space from `MCBorchersPosDef` with scalar core embedding.
2. **Bochner Four-Momentum Measure and Forward-Cone / Mass-Hyperboloid Spectral Support
   (`bochnerMomMeasure_cone_and_shell_of_osIsometry`):**
   Pullback of Osterwalder–Schrader energy positivity and mass gap across Lorentz boosts.
3. **Cauchy–Poisson Forward-Tube Contraction Semigroup and `CP-10` Holomorphy
   (`poincareTubeOp_laws_and_cp10`, `poincareTubeOp_intertwines_isometry`):**
   Semigroup law, Lorentz covariance, exponential proper-time damping, closed-cone weak continuity,
   and open-cone coordinatewise complex differentiability.
4. **Complex Orthogonal `SO(4, ℂ)` Analytic Continuation and Multi-Channel `mcOSData`
   (`global_so13_tensor_tube_covariance`, `mcOSData`, `separableSpace_mcOSHilbertC`):**
   Continuation of Euclidean `SO(4, ℝ)` tensor laws to `SO⁺(1, 3)` and slab-ordered OS Hilbert
   space.

Classical Osterwalder–Schrader reconstruction, Bochner's theorem, and Jost's complex Lorentz
analyticity carry `W = 0`; the graded 4D multi-channel GNS/OS Hilbert spaces, Poisson tube
semigroup, and rank-`k` Wick tensor continuation are machine-checked here with zero `sorry` and
zero custom axioms.

## What this file does not prove

* No statement of this file reads the lattice measure: `ymExpect4D`, `latticeSchwinger`,
  `latticeMixedSchwinger` and `swapDefect4D` do not occur in it. Every construction starts from a
  family of distributions or of functionals that is handed to it.
* `mcGNSHilbert`, `mcGNSVacuum`, `mcGNSState` and the statements about them are built GIVEN
  `hpos : MCBorchersPosDef W_mix`, the positivity of the Borchers form of the family `W_mix`. That
  positivity is not proved here for any family.
* `mcOSData`, `mcOS_hcont` and `separableSpace_mcOSHilbertC` are built GIVEN
  `hmc : MCOffDiagOSHyp S_mix θ_sign`, the reflection positivity of a mixed Schwinger family. It is
  not proved here for any family.
* `bochnerMomMeasure_cone_and_shell_of_osIsometry` takes the mass gap `hgap : OSHasMassGap D Δ` as a
  hypothesis and carries it to the support of the momentum measure. No gap is proved.
* `poincareTubeOp_laws_and_cp10` takes the support of the momentum measure in the forward cone
  (`hcone`) and on the mass shell (`hshell`) as hypotheses.
* `global_so13_tensor_tube_covariance` and `boundaryDist_tensor_lorentz_of_tube` take the
  holomorphy, the polynomial bound and the Euclidean covariance of the tube functions as
  hypotheses.
* Rows `MCH1` to `MCH4` of the Wall-5 page name `MCChain`, `MCTimeOrd`, `mcNullSubmodule`,
  `mcOSHilbert`, `mcOSVac`, `mcOSShiftCLM` and `mcOSCoreEmbed`. None of these names is in this file
  or in any other; what is here under neighbouring names is `MCPChain`, `mcShift`, `mcPairVal`,
  `MCOffDiagOSHyp` and `mcOSData`. That page scores the rows.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

namespace Aperanton.MultiChannelOSReconstruction4D

open Aperanton.MultiChannelOffDiagExtraction4D


open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate FourierTransform ENNReal NNReal
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OSRealTime Aperanton.BochnerUnitary
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D

noncomputable section

/-!
## Section 1 (`MCG1`): Multi-Channel Borchers Algebra, Quotient Completion, Separability, and
`mcGNSIotaCore`

We index multi-channel test words by `MCWordIdx ι := Σ r : ℕ, Fin r → ι` and construct the graded
direct sum `MCBorchersAlg ι`, its sesquilinear pairing `mcBorchersForm`, null radical
`mcBorchersNull`,
completed Hilbert space `mcGNSHilbert`, continuous state maps `mcGNSState` and `mcGNSChannelState`,
separability from countable `ι`, and canonical scalar isometric embedding `mcGNSIotaCore`.
-/

section MultiChannelBorchersGNS

/-- Ordered multi-channel word index `(r, αs : Fin r → ι)` specifying arity `r` and species tuple
    `αs`. -/
structure MCWordIdx (ι : Type*) where
  /-- Spacetime test-function arity `r : ℕ`. -/
  fst : ℕ
  /-- Ordered channel tuple `αs : Fin fst → ι`. -/
  snd : Fin fst → ι

instance instCountableMCWordIdx {ι : Type*} [Countable ι] : Countable (MCWordIdx ι) :=
  Countable.of_equiv (Σ r : ℕ, Fin r → ι)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun w ↦ ⟨w.1, w.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

noncomputable instance instDecidableEqMCWordIdx (ι : Type*) : DecidableEq (MCWordIdx ι) :=
  Classical.decEq _

/-- Graded multi-channel Borchers test-function direct sum
    `⨁_{w : MCWordIdx ι} 𝓢((ℝ⁴)^{w.1}, ℂ)`. -/
abbrev MCBorchersAlg (ι : Type*) : Type _ :=
  DFinsupp (fun w : MCWordIdx ι ↦ SchwartzMap (SpacetimeN w.1) ℂ)

private lemma mul_star_eq_norm_sq' (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_eq_norm_sq' (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq']

open Classical in
private lemma mc_dfinsupp_sum_smul {ι : Type*} {c : ℂ} (φ : MCBorchersAlg ι)
    (g : ∀ w : MCWordIdx ι, SchwartzMap (SpacetimeN w.1) ℂ → ℂ) (hg0 : ∀ w, g w 0 = 0) :
    (c • φ).sum g = ∑ w ∈ φ.support, g w (c • φ w) := by
  rw [DFinsupp.sum]
  refine Finset.sum_subset (DFinsupp.support_smul (b := c) (v := φ)) fun w _ hw ↦ ?_
  have h0 : (c • φ) w = 0 := DFinsupp.notMem_support_iff.mp hw
  rw [h0, hg0]

open Classical in
/-- Sesquilinear multi-channel Borchers pairing
    `B_W(φ, ψ) = ∑_{w₁, w₂} W_{w₁.1 + w₂.1} (append (rev w₁.2) w₂.2) (F^* ⊗ G)`. -/
def mcBorchersForm {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (φ ψ : MCBorchersAlg ι) : ℂ :=
  φ.sum fun w₁ F ↦ ψ.sum fun w₂ G ↦
    W_mix (w₁.1 + w₂.1) (Fin.append (fun k : Fin w₁.1 ↦ w₁.2 (Fin.rev k)) w₂.2)
      (schwartzStarRevProd w₁.1 w₂.1 F G)

/-- Multi-channel Borchers Hermitian symmetry and positive semidefiniteness on `MCBorchersAlg ι`. -/
def MCBorchersPosDef {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ) : Prop :=
  (∀ (r s : ℕ) (αs : Fin r → ι) (βs : Fin s → ι)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
    star (W_mix (s + r) (Fin.append (fun k : Fin s ↦ βs (Fin.rev k)) αs)
      (schwartzStarRevProd s r G F)) =
    W_mix (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
      (schwartzStarRevProd r s F G)) ∧
  (∀ φ : MCBorchersAlg ι, 0 ≤ (mcBorchersForm W_mix φ φ).re)

theorem mcBorchersForm_single {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (w₁ w₂ : MCWordIdx ι)
    (F : SchwartzMap (SpacetimeN w₁.1) ℂ) (G : SchwartzMap (SpacetimeN w₂.1) ℂ) :
    mcBorchersForm W_mix (DFinsupp.single w₁ F) (DFinsupp.single w₂ G) =
      W_mix (w₁.1 + w₂.1) (Fin.append (fun k : Fin w₁.1 ↦ w₁.2 (Fin.rev k)) w₂.2)
        (schwartzStarRevProd w₁.1 w₂.1 F G) := by
  classical
  unfold mcBorchersForm
  rw [DFinsupp.sum_single_index]
  · rw [DFinsupp.sum_single_index]
    rw [schwartzStarRevProd_zero_right, map_zero]
  · rw [DFinsupp.sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [schwartzStarRevProd_zero_left, map_zero]

private lemma mcBorchersForm_add_left {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (φ₁ φ₂ ψ : MCBorchersAlg ι) :
    mcBorchersForm W_mix (φ₁ + φ₂) ψ = mcBorchersForm W_mix φ₁ ψ + mcBorchersForm W_mix φ₂ ψ := by
  classical
  unfold mcBorchersForm
  refine DFinsupp.sum_add_index ?_ ?_
  · intro w₁; rw [DFinsupp.sum]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [schwartzStarRevProd_zero_left, map_zero]
  · intro w₁ F₁ F₂
    rw [DFinsupp.sum, DFinsupp.sum, DFinsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [schwartzStarRevProd_add_left, map_add]

private lemma mcBorchersForm_add_right {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (φ ψ₁ ψ₂ : MCBorchersAlg ι) :
    mcBorchersForm W_mix φ (ψ₁ + ψ₂) = mcBorchersForm W_mix φ ψ₁ + mcBorchersForm W_mix φ ψ₂ := by
  classical
  unfold mcBorchersForm
  rw [DFinsupp.sum, DFinsupp.sum, DFinsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  refine DFinsupp.sum_add_index ?_ ?_
  · intro _; rw [schwartzStarRevProd_zero_right, map_zero]
  · intro _ _ _; rw [schwartzStarRevProd_add_right, map_add]

private lemma mcBorchersForm_smul_left {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (c : ℂ) (φ ψ : MCBorchersAlg ι) :
    mcBorchersForm W_mix (c • φ) ψ = star c * mcBorchersForm W_mix φ ψ := by
  classical
  unfold mcBorchersForm
  rw [mc_dfinsupp_sum_smul φ _ (fun _ ↦ by
    rw [DFinsupp.sum]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [schwartzStarRevProd_zero_left, map_zero])]
  rw [DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [DFinsupp.sum, DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [schwartzStarRevProd_smul_left, map_smul, smul_eq_mul]

private lemma mcBorchersForm_smul_right {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (c : ℂ) (φ ψ : MCBorchersAlg ι) :
    mcBorchersForm W_mix φ (c • ψ) = c * mcBorchersForm W_mix φ ψ := by
  classical
  unfold mcBorchersForm
  rw [DFinsupp.sum, DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mc_dfinsupp_sum_smul ψ _ (fun _ ↦ by rw [schwartzStarRevProd_zero_right, map_zero])]
  rw [DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [schwartzStarRevProd_smul_right, map_smul, smul_eq_mul]

private lemma mcBorchersForm_conj_symm {ι : Type*}
    {W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : MCBorchersPosDef W_mix) (φ ψ : MCBorchersAlg ι) :
    star (mcBorchersForm W_mix ψ φ) = mcBorchersForm W_mix φ ψ := by
  classical
  unfold mcBorchersForm
  rw [Complex.star_def, DFinsupp.sum, DFinsupp.sum, map_sum]
  simp_rw [DFinsupp.sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
  rw [← Complex.star_def]
  exact hpos.1 w₁.1 w₂.1 w₁.2 w₂.2 _ _

private lemma mcBorchersForm_zero_left {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (ψ : MCBorchersAlg ι) : mcBorchersForm W_mix 0 ψ = 0 := by
  simpa using mcBorchersForm_smul_left W_mix 0 0 ψ

private lemma mcBorchersForm_zero_right {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (φ : MCBorchersAlg ι) : mcBorchersForm W_mix φ 0 = 0 := by
  simpa using mcBorchersForm_smul_right W_mix 0 φ 0

private lemma mcBorchers_cauchy_schwarz {ι : Type*}
    {W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : MCBorchersPosDef W_mix) (φ ψ : MCBorchersAlg ι) :
    ‖mcBorchersForm W_mix φ ψ‖ ^ 2 ≤
      (mcBorchersForm W_mix φ φ).re * (mcBorchersForm W_mix ψ ψ).re := by
  have hquad : ∀ c : ℂ, 0 ≤ (mcBorchersForm W_mix φ φ).re +
      2 * (c * mcBorchersForm W_mix φ ψ).re + ‖c‖ ^ 2 * (mcBorchersForm W_mix ψ ψ).re := by
    intro c
    have h := hpos.2 (φ + c • ψ)
    rw [mcBorchersForm_add_left, mcBorchersForm_add_right, mcBorchersForm_add_right,
      mcBorchersForm_smul_left, mcBorchersForm_smul_right, mcBorchersForm_smul_left,
      mcBorchersForm_smul_right] at h
    have hsym : mcBorchersForm W_mix ψ φ = star (mcBorchersForm W_mix φ ψ) := by
      have := mcBorchersForm_conj_symm hpos φ ψ
      rw [← this, star_star]
    rw [hsym] at h
    have h1 : (star c * star (mcBorchersForm W_mix φ ψ)).re =
        (c * mcBorchersForm W_mix φ ψ).re := by
      rw [← star_mul, mul_comm, Complex.star_def, Complex.conj_re]
    have h2 : (star c * (c * mcBorchersForm W_mix ψ ψ)).re =
        ‖c‖ ^ 2 * (mcBorchersForm W_mix ψ ψ).re := by
      rw [← mul_assoc, star_mul_self_eq_norm_sq', Complex.re_ofReal_mul]
    simp only [Complex.add_re] at h
    rw [h1, h2] at h
    linarith
  rcases eq_or_lt_of_le (hpos.2 ψ) with hψ0 | hψpos
  · have h0 : mcBorchersForm W_mix φ ψ = 0 := by
      by_contra hne
      let c : ℂ := -(((mcBorchersForm W_mix φ φ).re + 1 : ℝ) : ℂ) / (2 * mcBorchersForm W_mix φ ψ)
      have hq := hquad c
      rw [← hψ0, mul_zero, add_zero] at hq
      have h2ne : 2 * mcBorchersForm W_mix φ ψ ≠ 0 := mul_ne_zero two_ne_zero hne
      have hc_mul : 2 * (c * mcBorchersForm W_mix φ ψ).re =
          -((mcBorchersForm W_mix φ φ).re + 1) := by
        have hmul : c * (2 * mcBorchersForm W_mix φ ψ) =
            -(((mcBorchersForm W_mix φ φ).re + 1 : ℝ) : ℂ) :=
          div_mul_cancel₀ _ h2ne
        have hre := congrArg Complex.re hmul
        have heq : (c * (2 * mcBorchersForm W_mix φ ψ)).re =
            2 * (c * mcBorchersForm W_mix φ ψ).re := by
          have : c * (2 * mcBorchersForm W_mix φ ψ) =
              (2 : ℝ) * (c * mcBorchersForm W_mix φ ψ) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul]
        rw [heq, Complex.neg_re, Complex.ofReal_re] at hre
        exact hre
      linarith
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hψ0, mul_zero]
  · let t : ℝ := (mcBorchersForm W_mix ψ ψ).re
    have ht_pos : 0 < t := hψpos
    have ht_ne : t ≠ 0 := ht_pos.ne'
    let c : ℂ := -(star (mcBorchersForm W_mix φ ψ) / (t : ℂ))
    have hq := hquad c
    have h1 : (c * mcBorchersForm W_mix φ ψ).re = -(‖mcBorchersForm W_mix φ ψ‖ ^ 2 / t) := by
      have hmul : c * mcBorchersForm W_mix φ ψ =
          ((-(‖mcBorchersForm W_mix φ ψ‖ ^ 2 / t) : ℝ) : ℂ) := by
        dsimp only [c]
        rw [neg_mul, div_mul_eq_mul_div, star_mul_self_eq_norm_sq']
        push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have h2 : ‖c‖ ^ 2 * t = ‖mcBorchersForm W_mix φ ψ‖ ^ 2 / t := by
      dsimp only [c]
      rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
        div_pow]
      field_simp [ht_ne]
    rw [h1, h2] at hq
    have hm : 0 ≤ t * ((mcBorchersForm W_mix φ φ).re +
        2 * -(‖mcBorchersForm W_mix φ ψ‖ ^ 2 / t) +
        ‖mcBorchersForm W_mix φ ψ‖ ^ 2 / t) := mul_nonneg ht_pos.le hq
    have hid : t * ((mcBorchersForm W_mix φ φ).re +
        2 * -(‖mcBorchersForm W_mix φ ψ‖ ^ 2 / t) +
        ‖mcBorchersForm W_mix φ ψ‖ ^ 2 / t) =
        (mcBorchersForm W_mix φ φ).re * t - ‖mcBorchersForm W_mix φ ψ‖ ^ 2 := by
      field_simp [ht_ne]; ring
    linarith

private lemma mcBorchers_null_left {ι : Type*}
    {W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : MCBorchersPosDef W_mix) {φ : MCBorchersAlg ι}
    (hφ : (mcBorchersForm W_mix φ φ).re = 0) (ψ : MCBorchersAlg ι) :
    mcBorchersForm W_mix φ ψ = 0 := by
  have hcs := mcBorchers_cauchy_schwarz hpos φ ψ
  rw [hφ, zero_mul] at hcs
  have h0 : ‖mcBorchersForm W_mix φ ψ‖ = 0 := by nlinarith [norm_nonneg (mcBorchersForm W_mix φ ψ)]
  exact norm_eq_zero.mp h0

private lemma mcBorchers_null_right {ι : Type*}
    {W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : MCBorchersPosDef W_mix) (φ : MCBorchersAlg ι) {ψ : MCBorchersAlg ι}
    (hψ : (mcBorchersForm W_mix ψ ψ).re = 0) :
    mcBorchersForm W_mix φ ψ = 0 := by
  rw [← mcBorchersForm_conj_symm hpos φ ψ, mcBorchers_null_left hpos hψ φ, star_zero]

/-- Null submodule `𝒩_{W_mix} = {φ ∈ MCBorchersAlg ι | Re B_{W_mix}(φ, φ) = 0}`. -/
def mcBorchersNull {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) : Submodule ℂ (MCBorchersAlg ι) where
  carrier := {φ | (mcBorchersForm W_mix φ φ).re = 0}
  zero_mem' := by simp [mcBorchersForm_zero_left]
  add_mem' := by
    intro φ ψ hφ hψ
    change (mcBorchersForm W_mix (φ + ψ) (φ + ψ)).re = 0
    rw [mcBorchersForm_add_left, mcBorchersForm_add_right, mcBorchersForm_add_right,
      mcBorchers_null_left hpos hφ ψ, mcBorchers_null_right hpos ψ hφ]
    simp only [Complex.add_re, add_zero, zero_add]
    exact (add_eq_zero_iff_of_nonneg (hpos.2 φ) (hpos.2 ψ)).mpr ⟨hφ, hψ⟩
  smul_mem' := by
    intro c φ hφ
    change (mcBorchersForm W_mix (c • φ) (c • φ)).re = 0
    rw [mcBorchersForm_smul_left, mcBorchersForm_smul_right, ← mul_assoc,
      star_mul_self_eq_norm_sq', Complex.re_ofReal_mul, hφ, mul_zero]

/-- Pre-Hilbert multi-channel Borchers quotient `MCBorchersAlg ι ⧸ mcBorchersNull W_mix hpos`. -/
abbrev MCBorchersQuot {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) : Type _ :=
  MCBorchersAlg ι ⧸ mcBorchersNull W_mix hpos

private def mcBorchersQuotForm {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (q₁ q₂ : MCBorchersQuot W_mix hpos) : ℂ :=
  Quotient.liftOn₂' q₁ q₂ (mcBorchersForm W_mix) fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
    have hd1 : (mcBorchersForm W_mix (φ₁ - φ₂) (φ₁ - φ₂)).re = 0 := by
      have hm : φ₁ - φ₂ ∈ mcBorchersNull W_mix hpos := by
        simpa [sub_eq_add_neg] using (Submodule.quotientRel_def (mcBorchersNull W_mix hpos)).mp h₁
      exact hm
    have hd2 : (mcBorchersForm W_mix (ψ₁ - ψ₂) (ψ₁ - ψ₂)).re = 0 := by
      have hm : ψ₁ - ψ₂ ∈ mcBorchersNull W_mix hpos := by
        simpa [sub_eq_add_neg] using (Submodule.quotientRel_def (mcBorchersNull W_mix hpos)).mp h₂
      exact hm
    have hL : mcBorchersForm W_mix φ₁ ψ₁ - mcBorchersForm W_mix φ₂ ψ₁ = 0 := by
      have hsub : mcBorchersForm W_mix (φ₁ - φ₂) ψ₁ =
          mcBorchersForm W_mix φ₁ ψ₁ - mcBorchersForm W_mix φ₂ ψ₁ := by
        rw [sub_eq_add_neg, mcBorchersForm_add_left, ← neg_one_smul ℂ φ₂, mcBorchersForm_smul_left]
        simp [sub_eq_add_neg]
      rw [← hsub]
      exact mcBorchers_null_left hpos hd1 ψ₁
    have hR : mcBorchersForm W_mix φ₂ ψ₁ - mcBorchersForm W_mix φ₂ ψ₂ = 0 := by
      have hsub : mcBorchersForm W_mix φ₂ (ψ₁ - ψ₂) =
          mcBorchersForm W_mix φ₂ ψ₁ - mcBorchersForm W_mix φ₂ ψ₂ := by
        rw [sub_eq_add_neg, mcBorchersForm_add_right, ← neg_one_smul ℂ ψ₂,
            mcBorchersForm_smul_right]
        simp [sub_eq_add_neg]
      rw [← hsub]
      exact mcBorchers_null_right hpos φ₂ hd2
    linear_combination hL + hR

@[instance_reducible]
private def mcBorchersQuotPreCore {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) : PreInnerProductSpace.Core ℂ (MCBorchersQuot W_mix hpos) where
  inner := mcBorchersQuotForm W_mix hpos
  conj_inner_symm q₁ q₂ :=
    Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ mcBorchersForm_conj_symm hpos φ ψ
  re_inner_nonneg q :=
    Quotient.inductionOn' q fun φ ↦ hpos.2 φ
  add_left q₁ q₂ q₃ :=
    Quotient.inductionOn₃' q₁ q₂ q₃ fun φ₁ φ₂ ψ ↦ mcBorchersForm_add_left W_mix φ₁ φ₂ ψ
  smul_left q₁ q₂ c :=
    Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ mcBorchersForm_smul_left W_mix c φ ψ

instance instSeminormedAddCommGroupMCBorchersQuot {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) :
    SeminormedAddCommGroup (MCBorchersQuot W_mix hpos) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (MCBorchersQuot W_mix hpos) _ _ _
    (mcBorchersQuotPreCore W_mix hpos)

instance instInnerProductSpaceMCBorchersQuot {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) :
    InnerProductSpace ℂ (MCBorchersQuot W_mix hpos) :=
  @InnerProductSpace.ofCore ℂ (MCBorchersQuot W_mix hpos) _ _ _
    (mcBorchersQuotPreCore W_mix hpos)

/-- Completed multi-channel Borchers–GNS complex Hilbert space. -/
abbrev mcGNSHilbert {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) : Type _ :=
  UniformSpace.Completion (MCBorchersQuot W_mix hpos)

/-- Canonical `ℂ`-linear GNS quotient-and-completion map `MCBorchersAlg ι →ₗ[ℂ] mcGNSHilbert W_mix
    hpos`. -/
def mcGNSEmbed {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) : MCBorchersAlg ι →ₗ[ℂ] mcGNSHilbert W_mix hpos :=
  (UniformSpace.Completion.toComplL (α := MCBorchersQuot W_mix hpos) (S := ℂ)).toLinearMap.comp
    (Submodule.mkQ (mcBorchersNull W_mix hpos))

@[simp]
theorem mcGNSEmbed_inner {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (φ ψ : MCBorchersAlg ι) :
    ⟪mcGNSEmbed W_mix hpos φ, mcGNSEmbed W_mix hpos ψ⟫_ℂ = mcBorchersForm W_mix φ ψ := by
  change ⟪((Submodule.Quotient.mk φ : MCBorchersQuot W_mix hpos) : mcGNSHilbert W_mix hpos),
    ((Submodule.Quotient.mk ψ : MCBorchersQuot W_mix hpos) : mcGNSHilbert W_mix hpos)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe]
  rfl

theorem mcGNSEmbed_norm_sq {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (φ : MCBorchersAlg ι) :
    ‖mcGNSEmbed W_mix hpos φ‖ ^ 2 = (mcBorchersForm W_mix φ φ).re := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (mcGNSEmbed W_mix hpos φ)
  have hre := congrArg Complex.re h
  simp only [mcGNSEmbed_inner, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  exact hre.symm

/-- Canonical vacuum word `⟨0, Fin.elim0⟩` in `MCWordIdx ι`. -/
abbrev mcVacWord (ι : Type*) : MCWordIdx ι := ⟨0, Fin.elim0⟩

/-- Multi-channel GNS vacuum vector `Ω = mcGNSEmbed (single ⟨0, Fin.elim0⟩ vacTest0)`. -/
def mcGNSVacuum {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) : mcGNSHilbert W_mix hpos :=
  mcGNSEmbed W_mix hpos (DFinsupp.single (mcVacWord ι) vacTest0)

theorem mcGNSVacuum_norm {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (hW0 : ∀ (αs : Fin 0 → ι) (F : SchwartzMap (SpacetimeN 0) ℂ), W_mix 0 αs F = F 0) :
    ‖mcGNSVacuum W_mix hpos‖ = 1 := by
  have hsq : ‖mcGNSVacuum W_mix hpos‖ ^ 2 = 1 := by
    rw [mcGNSVacuum, mcGNSEmbed_norm_sq, mcBorchersForm_single]
    change (W_mix 0 _ (schwartzStarRevProd 0 0 vacTest0 vacTest0)).re = 1
    rw [hW0, schwartzStarRevProd_apply, vacTest0_apply, vacTest0_apply]
    simp
  nlinarith [norm_nonneg (mcGNSVacuum W_mix hpos)]

private def mcSingleLM {ι : Type*} (w : MCWordIdx ι) :
    SchwartzMap (SpacetimeN w.1) ℂ →ₗ[ℂ] MCBorchersAlg ι where
  toFun F := by classical exact DFinsupp.single w F
  map_add' F₁ F₂ := by
    classical
    exact DFinsupp.single_add (β := fun u : MCWordIdx ι ↦ SchwartzMap (SpacetimeN u.1) ℂ) w F₁ F₂
  map_smul' c F := by
    classical
    refine DFinsupp.ext fun u ↦ ?_
    simp

/-- Continuous linear multi-channel state map `mcGNSState W_mix hpos r αs : 𝓢((ℝ⁴)^r, ℂ) →L[ℂ]
    mcGNSHilbert`. -/
def mcGNSState {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (r : ℕ) (αs : Fin r → ι) :
    SchwartzMap (SpacetimeN r) ℂ →L[ℂ] mcGNSHilbert W_mix hpos where
  toLinearMap := (mcGNSEmbed W_mix hpos).comp (mcSingleLM ⟨r, αs⟩)
  cont := by
    classical
    let w : MCWordIdx ι := ⟨r, αs⟩
    let L : SchwartzMap (SpacetimeN r) ℂ →ₗ[ℂ] mcGNSHilbert W_mix hpos :=
      (mcGNSEmbed W_mix hpos).comp (mcSingleLM w)
    let W_rr := W_mix (r + r) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) αs)
    have hW_cont : Continuous (fun H : SchwartzMap (SpacetimeN (r + r)) ℂ ↦ ‖W_rr H‖) :=
      W_rr.continuous.norm
    let q_W : Seminorm ℂ (SchwartzMap (SpacetimeN (r + r)) ℂ) :=
      (normSeminorm ℂ ℂ).comp W_rr.toLinearMap
    obtain ⟨s, C_nn, _, hbound_W⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (SpacetimeN (r + r)) ℂ) q_W hW_cont
    let k_max : ℕ := s.sup Prod.fst
    let n_max : ℕ := s.sup Prod.snd
    let q_F : Seminorm ℂ (SchwartzMap (SpacetimeN r) ℂ) :=
      (Finset.Iic ((k_max, n_max) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ)
    let C_tot : ℝ := Real.sqrt ((C_nn : ℝ) * (2 : ℝ) ^ (n_max + 1))
    have hnorm_le : ∀ F : SchwartzMap (SpacetimeN r) ℂ, ‖L F‖ ≤ C_tot * q_F F := by
      intro F
      have hsq : ‖L F‖ ^ 2 ≤ (C_tot * q_F F) ^ 2 := by
        have h1 : ‖L F‖ ^ 2 = (W_rr (schwartzStarRevProd r r F F)).re := by
          change ‖mcGNSEmbed W_mix hpos (DFinsupp.single w F)‖ ^ 2 = _
          rw [mcGNSEmbed_norm_sq, mcBorchersForm_single]
        rw [h1]
        have h2 : (W_rr (schwartzStarRevProd r r F F)).re ≤
            ‖W_rr (schwartzStarRevProd r r F F)‖ := Complex.re_le_norm _
        have h3 : ‖W_rr (schwartzStarRevProd r r F F)‖ ≤
            (C_nn : ℝ) * s.sup (schwartzSeminormFamily ℂ (SpacetimeN (r + r)) ℂ)
              (schwartzStarRevProd r r F F) := hbound_W (schwartzStarRevProd r r F F)
        have h4 : s.sup (schwartzSeminormFamily ℂ (SpacetimeN (r + r)) ℂ)
              (schwartzStarRevProd r r F F) ≤ (2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2 := by
          let B_rhs : NNReal := ⟨(2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2, by positivity⟩
          change _ ≤ (B_rhs : ℝ)
          rw [Seminorm.finset_sup_apply]
          refine NNReal.coe_le_coe.mpr (Finset.sup_le fun kn hkn ↦ Subtype.mk_le_mk.mpr ?_)
          have hk_le : kn.1 ≤ k_max := Finset.le_sup (f := Prod.fst) hkn
          have hn_le : kn.2 ≤ n_max := Finset.le_sup (f := Prod.snd) hkn
          have hsr := schwartzStarRevProd_seminorm_le r r F F kn.1 kn.2
          have hIic_le : (Finset.Iic kn).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F ≤
              q_F F := by
            refine Seminorm.le_def.mp (Finset.sup_mono ?_) F
            intro ab hab
            exact Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr
              ⟨(Finset.mem_Iic.mp hab).1.trans hk_le, (Finset.mem_Iic.mp hab).2.trans hn_le⟩)
          have hpow_le : (2 : ℝ) ^ (kn.2 + 1) ≤ (2 : ℝ) ^ (n_max + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hn_le 1)
          calc SchwartzMap.seminorm ℂ kn.1 kn.2 (schwartzStarRevProd r r F F)
              ≤ (2 : ℝ) ^ (kn.2 + 1) *
                  ((Finset.Iic kn).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F) *
                  ((Finset.Iic kn).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F) := hsr
            _ ≤ (2 : ℝ) ^ (n_max + 1) * (q_F F) * (q_F F) := by
                refine mul_le_mul (mul_le_mul hpow_le hIic_le (apply_nonneg _ _) (by positivity))
                  hIic_le (apply_nonneg _ _) (by positivity)
            _ = (2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2 := by ring
        have h5 : (C_nn : ℝ) * ((2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2) = (C_tot * q_F F) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        calc (W_rr (schwartzStarRevProd r r F F)).re
            ≤ (C_nn : ℝ) * s.sup (schwartzSeminormFamily ℂ (SpacetimeN (r + r)) ℂ)
                (schwartzStarRevProd r r F F) := h2.trans h3
          _ ≤ (C_nn : ℝ) * ((2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 C_nn.coe_nonneg
          _ = (C_tot * q_F F) ^ 2 := h5
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _))] at habs
    refine continuous_of_continuousAt_zero L ?_
    unfold ContinuousAt; rw [map_zero]
    have hq_le_sum : ∀ F : SchwartzMap (SpacetimeN r) ℂ,
        q_F F ≤ ∑ i ∈ Finset.Iic ((k_max, n_max) : ℕ × ℕ),
          schwartzSeminormFamily ℂ (SpacetimeN r) ℂ i F := by
      intro F
      have hsup_sum : ∀ (t : Finset (ℕ × ℕ)),
          t.sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F ≤
            ∑ i ∈ t, schwartzSeminormFamily ℂ (SpacetimeN r) ℂ i F := by
        intro t
        induction t using Finset.cons_induction with
        | empty => simp
        | cons a u ha ih =>
          rw [Finset.sup_cons, Finset.sum_cons, Seminorm.sup_apply]
          exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
            (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
      exact hsup_sum _
    have hsum_cont : Continuous (fun F : SchwartzMap (SpacetimeN r) ℂ ↦
        C_tot * ∑ i ∈ Finset.Iic ((k_max, n_max) : ℕ × ℕ),
          schwartzSeminormFamily ℂ (SpacetimeN r) ℂ i F) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (schwartz_withSeminorms ℂ (SpacetimeN r) ℂ).continuous_seminorm i)
    have hlim : Tendsto (fun F ↦ C_tot * ∑ i ∈ Finset.Iic ((k_max, n_max) : ℕ × ℕ),
        schwartzSeminormFamily ℂ (SpacetimeN r) ℂ i F) (𝓝 0) (𝓝 0) := by
      simpa [map_zero, Finset.sum_const_zero, mul_zero] using hsum_cont.tendsto 0
    exact squeeze_zero_norm
      (fun F ↦ (hnorm_le F).trans (mul_le_mul_of_nonneg_left (hq_le_sum F) (Real.sqrt_nonneg _)))
      hlim

theorem mcGNSState_zero {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (αs : Fin 0 → ι) (F : SchwartzMap (SpacetimeN 0) ℂ) :
    mcGNSState W_mix hpos 0 αs F = F 0 • mcGNSVacuum W_mix hpos := by
  have hαs : αs = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst hαs
  have hF : F = F 0 • vacTest0 := by
    ext x
    rw [_root_.smul_apply, vacTest0_apply, smul_eq_mul, mul_one]
    exact congrArg F (Subsingleton.elim x 0)
  conv_lhs => rw [hF]
  rw [map_smul]
  congr 1

theorem mcGNSState_dense {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) :
    Dense (Submodule.span ℂ
      (⋃ (n : ℕ) (αs : Fin n → ι), Set.range (mcGNSState W_mix hpos n αs)) :
      Set (mcGNSHilbert W_mix hpos)) := by
  classical
  have hsub : Set.range ((↑) : MCBorchersQuot W_mix hpos → mcGNSHilbert W_mix hpos) ⊆
      (Submodule.span ℂ
        (⋃ (n : ℕ) (αs : Fin n → ι), Set.range (mcGNSState W_mix hpos n αs)) :
        Set (mcGNSHilbert W_mix hpos)) := by
    rintro _ ⟨q, rfl⟩
    refine Quotient.inductionOn' q fun φ ↦ ?_
    change mcGNSEmbed W_mix hpos φ ∈ Submodule.span ℂ _
    have hsum : φ = ∑ w ∈ φ.support, DFinsupp.single w (φ w) := by
      simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun w _ ↦ Submodule.subset_span ?_
    exact Set.mem_iUnion.mpr ⟨w.1, Set.mem_iUnion.mpr ⟨w.2, ⟨φ w, rfl⟩⟩⟩
  exact (UniformSpace.Completion.denseRange_coe (α := MCBorchersQuot W_mix hpos)).mono hsub

theorem mcGNSState_inner_general {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (r s : ℕ) (αs : Fin r → ι) (βs : Fin s → ι)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    ⟪mcGNSState W_mix hpos r αs F, mcGNSState W_mix hpos s βs G⟫_ℂ =
      W_mix (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
        (schwartzStarRevProd r s F G) := by
  classical
  change ⟪mcGNSEmbed W_mix hpos (DFinsupp.single ⟨r, αs⟩ F),
    mcGNSEmbed W_mix hpos (DFinsupp.single ⟨s, βs⟩ G)⟫_ℂ = _
  rw [mcGNSEmbed_inner, mcBorchersForm_single]

theorem mcGNSState_inner {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (r s : ℕ) (αs : Fin r → ι) (βs : Fin s → ι)
    (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ⟪mcGNSState W_mix hpos r αs (schwartzProdOfCpt r R f hR hf),
      mcGNSState W_mix hpos s βs (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      W_mix (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg)) := by
  rw [mcGNSState_inner_general, schwartzStarRevProd_prodOfCpt]

/-- Canonical continuous linear equivalence `SpacetimeN 1 ≃L[ℝ] Spacetime4`. -/
def onePtSpacetimeCLE : SpacetimeN 1 ≃L[ℝ] Spacetime4 where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := fun _ ↦ v
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

/-- Single-point channel state map
    `mcGNSChannelState W_mix hpos α : 𝓢(ℝ⁴, ℂ) →L[ℂ] mcGNSHilbert`. -/
def mcGNSChannelState {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (α : ι) :
    SchwartzMap Spacetime4 ℂ →L[ℂ] mcGNSHilbert W_mix hpos :=
  (mcGNSState W_mix hpos 1 ![α]).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE)

theorem mcGNSState_one_eq_channelState {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (α : ι)
    (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    mcGNSState W_mix hpos 1 ![α] (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf)) =
      mcGNSChannelState W_mix hpos α f := by
  have heq : schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f := by
    ext x
    rw [schwartzProdOfCpt_apply, Fin.prod_univ_one]
    rfl
  rw [heq]
  rfl

theorem mcGNSChannelState_vacuum_inner {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (α : ι)
    (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ⟪mcGNSVacuum W_mix hpos, mcGNSChannelState W_mix hpos α f⟫_ℂ =
      W_mix 1 ![α] (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf)) := by
  rw [← mcGNSState_one_eq_channelState W_mix hpos α R hR f hf]
  have hvac : mcGNSVacuum W_mix hpos =
      mcGNSState W_mix hpos 0 Fin.elim0
        (schwartzProdOfCpt 0 R Fin.elim0 hR (fun k ↦ Fin.elim0 k)) := by
    rw [mcGNSState_zero]
    have h1 : schwartzProdOfCpt 0 R Fin.elim0 hR (fun k ↦ Fin.elim0 k) 0 = 1 := by
      rw [schwartzProdOfCpt_apply]; simp
    rw [h1, one_smul]
  rw [hvac, mcGNSState_inner]
  have hα : Fin.append (fun k : Fin 0 ↦ Fin.elim0 (Fin.rev k)) ![α] = ![α] := by
    funext k; fin_cases k; rfl
  have hP : schwartzProdOfCpt (0 + 1) R (starRevAppend Fin.elim0 (fun _ : Fin 1 ↦ f)) hR
        (starRevAppend_bdd (fun k ↦ Fin.elim0 k) (fun _ ↦ hf)) =
      schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf) := by
    ext x
    rw [schwartzProdOfCpt_apply, schwartzProdOfCpt_apply, Fin.prod_univ_one, Fin.prod_univ_one]
    rfl
  exact congrArg₂ (fun γ P ↦ W_mix 1 γ P) hα hP

theorem mcGNSChannelState_inner {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) (α β : ι)
    (R : ℝ) (hR : 0 < R) (f g : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ⟪mcGNSChannelState W_mix hpos α f, mcGNSChannelState W_mix hpos β g⟫_ℂ =
      W_mix 2 ![α, β]
        (schwartzProdOfCpt 2 R (starRevAppend (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ g)) hR
          (starRevAppend_bdd (fun _ : Fin 1 ↦ hf) (fun _ : Fin 1 ↦ hg))) := by
  rw [← mcGNSState_one_eq_channelState W_mix hpos α R hR f hf,
    ← mcGNSState_one_eq_channelState W_mix hpos β R hR g hg,
    mcGNSState_inner]
  have happ : Fin.append (fun k : Fin 1 ↦ (![α] : Fin 1 → ι) (Fin.rev k)) ![β] = ![α, β] := by
    funext k; fin_cases k <;> rfl
  rw [happ]

/-- **Separability of `mcGNSHilbert` (`separableSpace_mcGNSHilbert`):**
    Whenever `ι` is countable and each `s`-point Schwartz space `𝓢((ℝ⁴)^s, ℂ)` is separable,
    the completed multi-channel Hilbert space `mcGNSHilbert W_mix hpos` is separable. -/
theorem separableSpace_mcGNSHilbert {ι : Type*} [Countable ι]
    [hsep_S : ∀ r : ℕ, TopologicalSpace.SeparableSpace (SchwartzMap (SpacetimeN r) ℂ)]
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) :
    TopologicalSpace.SeparableSpace (mcGNSHilbert W_mix hpos) := by
  classical
  -- Rational Gaussian scalar combinations `(ℚ × ℚ)` over countable generators in each `MCWordIdx ι`
  choose D_fn hD_cnt hD_dense using fun r : ℕ ↦
    TopologicalSpace.exists_countable_dense (SchwartzMap (SpacetimeN r) ℂ)
  let genSet : Set (mcGNSHilbert W_mix hpos) :=
    ⋃ w : MCWordIdx ι, mcGNSState W_mix hpos w.1 w.2 '' D_fn w.1
  have hgen_cnt : genSet.Countable :=
    Set.countable_iUnion fun w ↦ (hD_cnt w.1).image _
  -- Finite `(ℚ + i ℚ)`-linear combinations of `genSet` are countable and dense in `span ℂ genSet`!
  let qC : ℚ × ℚ → ℂ := fun p ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  have hqC_dense : DenseRange qC := by
    rw [Metric.denseRange_iff]
    intro z ε hε
    obtain ⟨q₁, hq₁⟩ := Metric.mem_closure_iff.mp (Rat.denseRange_cast z.re) (ε / 2) (half_pos hε)
    obtain ⟨q₂, hq₂⟩ := Metric.mem_closure_iff.mp (Rat.denseRange_cast z.im) (ε / 2) (half_pos hε)
    obtain ⟨r₁, rfl⟩ := hq₁.1
    obtain ⟨r₂, rfl⟩ := hq₂.1
    refine ⟨(r₁, r₂), ?_⟩
    rw [dist_eq_norm]
    have hsplit : z - qC (r₁, r₂) =
        ((z.re - (r₁ : ℝ) : ℝ) : ℂ) + Complex.I * ((z.im - (r₂ : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [qC]
    rw [hsplit]
    calc ‖((z.re - (r₁ : ℝ) : ℝ) : ℂ) + Complex.I * ((z.im - (r₂ : ℝ) : ℝ) : ℂ)‖
        ≤ ‖((z.re - (r₁ : ℝ) : ℝ) : ℂ)‖ + ‖Complex.I * ((z.im - (r₂ : ℝ) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = dist z.re (r₁ : ℝ) + dist z.im (r₂ : ℝ) := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.dist_eq, Real.dist_eq, Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / 2 + ε / 2 := add_lt_add hq₁.2 hq₂.2
      _ = ε := add_halves ε
  have : Countable genSet := hgen_cnt.to_subtype
  let ratComb : List ((ℚ × ℚ) × genSet) → mcGNSHilbert W_mix hpos :=
    fun l ↦ (l.map fun it ↦ qC it.1 • it.2.1).sum
  refine ⟨⟨Set.range ratComb, Set.countable_range ratComb, ?_⟩⟩
  -- Step 1: Closure of `Set.range ratComb` is a closed `ℚ`-and-`ℂ` subspace containing `genSet`
  have h0_mem : (0 : mcGNSHilbert W_mix hpos) ∈ closure (Set.range ratComb) :=
    subset_closure ⟨[], rfl⟩
  have hadd_mem : ∀ {x y}, x ∈ closure (Set.range ratComb) → y ∈ closure (Set.range ratComb) →
      x + y ∈ closure (Set.range ratComb) := by
    intro x y hx hy
    rw [Metric.mem_closure_iff] at hx hy ⊢
    intro ε hε
    obtain ⟨_, ⟨l₁, rfl⟩, hl₁⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨l₂, rfl⟩, hl₂⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨ratComb (l₁ ++ l₂), ⟨l₁ ++ l₂, rfl⟩, ?_⟩
    have happ : ratComb (l₁ ++ l₂) = ratComb l₁ + ratComb l₂ := by
      simp [ratComb, List.map_append, List.sum_append]
    rw [happ, dist_eq_norm]
    have hsub : x + y - (ratComb l₁ + ratComb l₂) = (x - ratComb l₁) + (y - ratComb l₂) := by abel
    rw [hsub]
    calc ‖(x - ratComb l₁) + (y - ratComb l₂)‖
        ≤ ‖x - ratComb l₁‖ + ‖y - ratComb l₂‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by rw [← dist_eq_norm, ← dist_eq_norm]; exact add_lt_add hl₁ hl₂
      _ = ε := add_halves ε
  have hsmul_gen : ∀ (c : ℂ) (v : genSet), c • v.1 ∈ closure (Set.range ratComb) := by
    intro c v
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hv0 : ‖v.1‖ = 0
    · rw [norm_eq_zero.mp hv0, smul_zero]
      exact ⟨0, ⟨[], rfl⟩, by simpa using hε⟩
    · have hv_pos : 0 < ‖v.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      obtain ⟨r, hr⟩ := Metric.denseRange_iff.mp hqC_dense c (ε / ‖v.1‖) (div_pos hε hv_pos)
      refine ⟨ratComb [(r, v)], ⟨[(r, v)], rfl⟩, ?_⟩
      have hsingle : ratComb [(r, v)] = qC r • v.1 := by simp [ratComb]
      rw [hsingle, dist_eq_norm, ← sub_smul, norm_smul]
      rw [dist_eq_norm] at hr
      exact (lt_div_iff₀ hv_pos).mp hr
  -- Step 2: Every `mcGNSState W_mix hpos n αs F` lies in `closure (Set.range ratComb)`
  have hstate_mem : ∀ (n : ℕ) (αs : Fin n → ι) (F : SchwartzMap (SpacetimeN n) ℂ),
      mcGNSState W_mix hpos n αs F ∈ closure (Set.range ratComb) := by
    intro n αs F
    have hmap_sub : mcGNSState W_mix hpos n αs '' D_fn n ⊆ closure (Set.range ratComb) := by
      rintro _ ⟨G, hG, rfl⟩
      have hmem_gen : mcGNSState W_mix hpos n αs G ∈ genSet :=
        Set.mem_iUnion.mpr ⟨⟨n, αs⟩, ⟨G, hG, rfl⟩⟩
      simpa using hsmul_gen 1 ⟨_, hmem_gen⟩
    have hcl := (image_closure_subset_closure_image (mcGNSState W_mix hpos n αs).continuous).trans
      (closure_minimal hmap_sub isClosed_closure)
    exact hcl ⟨F, hD_dense n F, rfl⟩
  -- Step 3: All of `Submodule.span ℂ (⋃ n αs, range mcGNSState)` lies in `closure (Set.range
  -- ratComb)`
  have hspan_sub : (Submodule.span ℂ
      (⋃ (n : ℕ) (αs : Fin n → ι), Set.range (mcGNSState W_mix hpos n αs)) :
      Set (mcGNSHilbert W_mix hpos)) ⊆ closure (Set.range ratComb) := by
    intro u hu
    refine Submodule.span_induction
      (p := fun x _ ↦ x ∈ closure (Set.range ratComb))
      (fun v hv ↦ by
        rcases Set.mem_iUnion.mp hv with ⟨n, hv'⟩
        rcases Set.mem_iUnion.mp hv' with ⟨αs, F, rfl⟩
        exact hstate_mem n αs F)
      h0_mem
      (fun _ _ _ _ hx hy ↦ hadd_mem hx hy)
      (fun c x _ hx ↦ by
        rw [Metric.mem_closure_iff] at hx ⊢
        intro ε hε
        by_cases hc0 : c = 0
        · subst hc0; rw [zero_smul]; exact ⟨0, ⟨[], rfl⟩, by simpa using hε⟩
        · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
          obtain ⟨y, ⟨l, rfl⟩, hy⟩ := hx (ε / (2 * ‖c‖)) (div_pos hε (by positivity))
          -- Approximate `c • ratComb l` by induction on `l` using `hsmul_gen` + `hadd_mem`
          have hl_all : ∀ l₀ : List ((ℚ × ℚ) × genSet),
              c • ratComb l₀ ∈ closure (Set.range ratComb) := fun l₀ ↦ by
            induction l₀ with
            | nil => simp [ratComb, h0_mem]
            | cons hd tl ih =>
                simp only [ratComb, List.map_cons, List.sum_cons, smul_add, smul_smul]
                exact hadd_mem (hsmul_gen (c * qC hd.1) hd.2) ih
          have hl_mem := hl_all l
          obtain ⟨z, hz_rng, hz_dist⟩ :=
            Metric.mem_closure_iff.mp hl_mem (ε / 2) (half_pos hε)
          refine ⟨z, hz_rng, ?_⟩
          calc dist (c • x) z
              ≤ dist (c • x) (c • ratComb l) + dist (c • ratComb l) z := dist_triangle _ _ _
            _ < ε / 2 + ε / 2 := by
                refine add_lt_add ?_ hz_dist
                rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
                have hmul := mul_lt_mul_of_pos_left hy hc_pos
                have hcancel : ‖c‖ * (ε / (2 * ‖c‖)) = ε / 2 := by field_simp [hc_pos.ne']
                rwa [hcancel] at hmul
            _ = ε := add_halves ε)
      hu
  intro ψ
  exact closure_minimal hspan_sub isClosed_closure (mcGNSState_dense W_mix hpos ψ)

/-- Canonical `SeparableComplexHilbert` carrier bundling `mcGNSHilbert W_mix hpos`. -/
@[reducible] def mcSeparableHilbert {ι : Type} [Countable ι]
    [∀ r : ℕ, TopologicalSpace.SeparableSpace (SchwartzMap (SpacetimeN r) ℂ)]
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix) : SeparableComplexHilbert :=
  have : TopologicalSpace.SeparableSpace (mcGNSHilbert W_mix hpos) :=
    separableSpace_mcGNSHilbert W_mix hpos
  { carrier := mcGNSHilbert W_mix hpos }

/-- **Canonical Scalar Sub-Sector Isometry (`mcGNSIotaCore`):**
    Embeds any complete complex Hilbert space `H₀` generated by continuous scalar state maps
    `Ψ₀ : ∀ r : ℕ, 𝓢((ℝ⁴)^r, ℂ) →L[ℂ] H₀` isometrically into `mcGNSHilbert W_mix hpos` along
    any distinguished scalar channel `α₀ : ι`, intertwining `Ω₀ ↦ mcGNSVacuum` and
    `Ψ₀ n F ↦ mcGNSState n (fun _ ↦ α₀) F`. -/
theorem exists_mcGNSIotaCore {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (α₀ : ι)
    {W₀ : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hW_scal : ∀ n : ℕ, W_mix n (fun _ ↦ α₀) = W₀ n)
    (hW₀_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W₀ n (schwartzShiftN n a F) = W₀ n F)
    (hW₀_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W₀ n (schwartzLorentzN n Λ F) = W₀ n F)
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (Ω₀ : H₀) (Ψ₀ : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] H₀)
    (hΨ₀_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, Ψ₀ 0 F = F 0 • Ω₀)
    (hΨ₀_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (Ψ₀ r)) : Set H₀))
    (hΨ₀_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
      ⟪Ψ₀ r F, Ψ₀ s G⟫_ℂ = W₀ (r + s) (schwartzStarRevProd r s F G)) :
    ∃ iotaCore : H₀ →ₗᵢ[ℂ] mcGNSHilbert W_mix hpos,
      iotaCore Ω₀ = mcGNSVacuum W_mix hpos ∧
      ∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
        mcGNSState W_mix hpos n (fun _ ↦ α₀) F = iotaCore (Ψ₀ n F) := by
  classical
  -- Step 1: Restrict `MCBorchersPosDef W_mix` to `BorchersPosDef W₀`
  have hpos₀ : BorchersPosDef W₀ := by
    refine ⟨fun r s F G ↦ ?_, fun φ ↦ ?_⟩
    · have h1 := hpos.1 r s (fun _ ↦ α₀) (fun _ ↦ α₀) F G
      have happ1 : Fin.append (fun _ : Fin s ↦ α₀) (fun _ : Fin r ↦ α₀) = fun _ ↦ α₀ := by
        funext k; refine Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _
            j) k
      have happ2 : Fin.append (fun _ : Fin r ↦ α₀) (fun _ : Fin s ↦ α₀) = fun _ ↦ α₀ := by
        funext k; refine Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _
            j) k
      rw [happ1, happ2, hW_scal, hW_scal] at h1
      exact h1
    · -- Embed `φ : BorchersAlg` into `MCBorchersAlg ι` via `r ↦ ⟨r, fun _ ↦ α₀⟩`
      let liftAlg : BorchersAlg →ₗ[ℂ] MCBorchersAlg ι :=
        DFinsupp.lsum ℂ fun r ↦ mcSingleLM ⟨r, fun _ ↦ α₀⟩
      have hlift_single : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
          liftAlg (DFinsupp.single r F) = DFinsupp.single ⟨r, fun _ ↦ α₀⟩ F := fun r F ↦ by
        simp [liftAlg, mcSingleLM]
      have hform_eq : mcBorchersForm W_mix (liftAlg φ) (liftAlg φ) = borchersForm W₀ φ φ := by
        have hφ : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
          simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
        conv_lhs => rw [hφ]
        rw [map_sum]
        have hsum_L : ∀ (s₁ : Finset ℕ) (f₁ : ℕ → MCBorchersAlg ι) (y : MCBorchersAlg ι),
            mcBorchersForm W_mix (∑ r ∈ s₁, f₁ r) y = ∑ r ∈ s₁, mcBorchersForm W_mix (f₁ r) y := by
          intro s₁ f₁ y
          induction s₁ using Finset.cons_induction with
          | empty => simp [mcBorchersForm_zero_left]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mcBorchersForm_add_left, ih]
        have hsum_R : ∀ (x : MCBorchersAlg ι) (s₂ : Finset ℕ) (f₂ : ℕ → MCBorchersAlg ι),
            mcBorchersForm W_mix x (∑ r ∈ s₂, f₂ r) = ∑ r ∈ s₂, mcBorchersForm W_mix x (f₂ r) := by
          intro x s₂ f₂
          induction s₂ using Finset.cons_induction with
          | empty => simp [mcBorchersForm_zero_right]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mcBorchersForm_add_right, ih]
        rw [hsum_L]
        unfold borchersForm; simp only [DFinsupp.sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hsum_R]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hlift_single, hlift_single, mcBorchersForm_single]
        have happ : Fin.append (fun _ : Fin r ↦ α₀) (fun _ : Fin s ↦ α₀) = fun _ ↦ α₀ := by
          funext k; refine Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _
              _ j) k
        rw [happ, hW_scal]
      rw [← hform_eq]
      exact hpos.2 (liftAlg φ)
  -- Step 2: Unitary equivalence `V₀ : wightmanGNSHilbert W₀ hpos₀ ≃ₗᵢ[ℂ] H₀`
  obtain ⟨V₀, _, hV₀_vac, hV₀_st, _⟩ :=
    gns_unitary_bridge_to_hilbert hpos₀ hW₀_shift hW₀_lorentz Ω₀ Ψ₀ hΨ₀_zero hΨ₀_dense hΨ₀_inner
  -- Step 3: Isometric map `J_scal : wightmanGNSHilbert W₀ hpos₀ →ₗᵢ[ℂ] mcGNSHilbert W_mix hpos`
  let evalScal : BorchersAlg →ₗ[ℂ] mcGNSHilbert W_mix hpos :=
    DFinsupp.lsum ℂ fun r ↦ (mcGNSState W_mix hpos r (fun _ ↦ α₀)).toLinearMap
  have heval_single : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
      evalScal (DFinsupp.single r F) = mcGNSState W_mix hpos r (fun _ ↦ α₀) F := fun r F ↦ by
    simp [evalScal]
  have heval_norm : ∀ φ : BorchersAlg, ‖evalScal φ‖ = ‖wightmanGNSEmbed W₀ hpos₀ φ‖ := by
    intro φ
    have hφ : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
      simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
    have hinner : ⟪evalScal φ, evalScal φ⟫_ℂ = borchersForm W₀ φ φ := by
      conv_lhs => rw [hφ, map_sum, sum_inner]
      unfold borchersForm; simp only [DFinsupp.sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [heval_single, heval_single, mcGNSState_inner_general]
      have happ : Fin.append (fun _ : Fin r ↦ α₀) (fun _ : Fin s ↦ α₀) = fun _ ↦ α₀ := by
        funext k; refine Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _
            j) k
      rw [happ, hW_scal]
    have hsq : ‖evalScal φ‖ ^ 2 = ‖wightmanGNSEmbed W₀ hpos₀ φ‖ ^ 2 := by
      have h1 := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (evalScal φ))
      simp only [hinner, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re] at h1
      rw [wightmanGNSEmbed_norm_sq, h1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hdense₀ : DenseRange (wightmanGNSEmbed W₀ hpos₀) := by
    refine (UniformSpace.Completion.denseRange_coe (α := BorchersQuot W₀ hpos₀)).mono ?_
    rintro _ ⟨q, rfl⟩
    exact Quotient.inductionOn' q fun φ ↦ ⟨φ, rfl⟩
  let J_scal : wightmanGNSHilbert W₀ hpos₀ →ₗᵢ[ℂ] mcGNSHilbert W_mix hpos :=
    evalScal.extendOfIsometry (e := wightmanGNSEmbed W₀ hpos₀) hdense₀ heval_norm
  have hJ_st : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
      J_scal (wightmanGNSState W₀ hpos₀ r F) = mcGNSState W_mix hpos r (fun _ ↦ α₀) F :=
          fun r F ↦ by
    change J_scal (wightmanGNSEmbed W₀ hpos₀ (DFinsupp.single r F)) = _
    rw [LinearMap.extendOfIsometry_eq, heval_single]
  let iotaCore : H₀ →ₗᵢ[ℂ] mcGNSHilbert W_mix hpos := J_scal.comp V₀.symm.toLinearIsometry
  refine ⟨iotaCore, ?_, ?_⟩
  · change J_scal (V₀.symm Ω₀) = mcGNSVacuum W_mix hpos
    rw [← hV₀_vac, V₀.symm_apply_apply]
    have h0 := hJ_st 0 vacTest0
    rw [mcGNSState_zero, vacTest0_apply, one_smul] at h0
    exact h0
  · intro n F
    change mcGNSState W_mix hpos n (fun _ ↦ α₀) F = J_scal (V₀.symm (Ψ₀ n F))
    rw [← hV₀_st n F, V₀.symm_apply_apply, hJ_st]

end MultiChannelBorchersGNS

/-!
## Section 2 (`MCG2`): Channel-Tensor Poincaré Action on `mcGNSHilbert` and Bochner–Poisson
Forward-Tube Semigroup

1. Given a finite-support Lorentz channel representation `ρ_chan : ProperOrthochronousLorentz4 →
ι → (ι →₀ ℂ)`
   preserving `mcBorchersForm`, we construct the global unitary representation `mcGNSPoincare` on
   `mcGNSHilbert W_mix hpos`, intertwining translations on every channel and `PoincareProper4D` on
   any scalar sector `α₀` fixed by `ρ_chan`.
2. For **any** complete complex Hilbert space `(K, Ω, U)` with unitary `PoincareProper4D` action and
   strong translation continuity, `bochnerMomMeasure` extracts the unique joint 4-momentum spectral
   measure of every vector `v : K`, connects it to `OSEnergyRealTime4D` + `OSBoostForwardCone4D` to
   establish `VacuumOrMassShell4D Δ` and `PositiveMassShell4D Δ` spectral support, and builds
   `poincareTubeOp` satisfying all forward-tube semigroup, Lorentz, mass-gap, scalar-intertwining,
   and `CP-10` continuity/holomorphy laws.
-/

section BochnerPoincareAndTubeCP10

/-- Involutive Minkowski-sign flip equivalence `EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Spacetime4`
    sending `ξ ↦ ![ξ 0, -ξ 1, -ξ 2, -ξ 3]` so `minkowskiInner4 (pOfFreq ξ) x = inner ℝ ξ (toEuc
    x)`. -/
def pOfFreq : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Spacetime4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ μ ↦ if μ = 0 then ξ.ofLp 0 else -(ξ.ofLp μ)
      invFun := fun p ↦ WithLp.toLp 2 (fun μ ↦ if μ = 0 then p 0 else -(p μ))
      left_inv := fun ξ ↦ by
        ext μ; fin_cases μ <;> simp
      right_inv := fun p ↦ by
        ext μ; fin_cases μ <;> simp
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext μ
        by_cases hμ : μ = 0
        · simp [hμ]
        · simp [hμ]; ring
      map_smul' := fun r ξ ↦ by
        ext μ; fin_cases μ <;> simp }

private lemma pOfFreq_apply (ξ : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    pOfFreq ξ μ = if μ = 0 then ξ.ofLp 0 else -(ξ.ofLp μ) := rfl

private lemma minkowskiInner4_pOfFreq (ξ : EuclideanSpace ℝ (Fin 4)) (x : Spacetime4) :
    minkowskiInner4 (pOfFreq ξ) x = inner ℝ ξ (toEuc x) := by
  have he : ∀ μ : Fin 4, inner ℝ (ξ μ) (toEuc x μ) = ξ μ * x μ := fun μ ↦ by
    change inner ℝ (ξ μ) (x μ) = ξ μ * x μ
    simp [mul_comm]
  rw [PiLp.inner_apply, Fin.sum_univ_four, he, he, he, he]
  unfold minkowskiInner4
  simp only [pOfFreq_apply, ↓reduceIte,
    (by decide : (1 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 0)]
  ring

private lemma translation_group_from_poincare {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ) :
    U ⟨0, 1⟩ = 1 ∧
    (∀ x y : Spacetime4, U ⟨x + y, 1⟩ = (U ⟨x, 1⟩).comp (U ⟨y, 1⟩)) ∧
    (∀ (x : Spacetime4) (w : K), ‖U ⟨x, 1⟩ w‖ = ‖w‖) := by
  refine ⟨hU_one, fun x y ↦ ?_, fun x w ↦ ?_⟩
  · have hm : (⟨x + y, 1⟩ : PoincareProper4D) = ⟨x, 1⟩ * ⟨y, 1⟩ := by
      apply PoincareProper4D.ext
      · change x + y = x + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) y
        rw [Matrix.one_mulVec]
      · change (1 : ProperOrthochronousLorentz4) = 1 * 1
        rw [mul_one]
    rw [hm, hU_mul]
  · have hsq : ‖U ⟨x, 1⟩ w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (U ⟨x, 1⟩ w),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) w, hU_unit ⟨x, 1⟩ w w]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Joint Four-Momentum Spectral Measure (`bochnerMomMeasure`):**
    Constructed on `Spacetime4` for any complete complex Hilbert space `K` and strongly continuous
    unitary translation subgroup of `U : PoincareProper4D → (K →L[ℂ] K)` via
    `BochnerUnitaryGroup`. -/
def bochnerMomMeasure {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (v : K) : Measure Spacetime4 :=
  let hT := translation_group_from_poincare U hU_one hU_mul hU_unit
  let U_euc : EuclideanSpace ℝ (Fin 4) → (K →L[ℂ] K) := fun ξ ↦ U ⟨toEuc.symm ξ, 1⟩
  have h0 : U_euc 0 = 1 := by simp [U_euc, hT.1]
  have hadd : ∀ ξ₁ ξ₂, U_euc (ξ₁ + ξ₂) = (U_euc ξ₁).comp (U_euc ξ₂) := fun ξ₁ ξ₂ ↦ by
    dsimp [U_euc]; rw [map_add, hT.2.1]
  have hnorm : ∀ ξ w, ‖U_euc ξ w‖ = ‖w‖ := fun ξ w ↦ hT.2.2 _ w
  have hcont : ∀ w, Continuous (fun ξ ↦ U_euc ξ w) := fun w ↦
    (hU_trans_cont w).comp toEuc.symm.continuous
  (Classical.choose (unitaryGroup_existsUnique_measure U_euc h0 hadd hnorm hcont v)).map pOfFreq

instance instIsFiniteMeasureBochnerMomMeasure
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (v : K) :
    IsFiniteMeasure (bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v) := by
  let hT := translation_group_from_poincare U hU_one hU_mul hU_unit
  let U_euc : EuclideanSpace ℝ (Fin 4) → (K →L[ℂ] K) := fun ξ ↦ U ⟨toEuc.symm ξ, 1⟩
  have hspec := (Classical.choose_spec (unitaryGroup_existsUnique_measure U_euc
    (by simp [U_euc, hT.1])
    (fun ξ₁ ξ₂ ↦ by dsimp [U_euc]; rw [map_add, hT.2.1])
    (fun ξ w ↦ hT.2.2 _ w)
    (fun w ↦ (hU_trans_cont w).comp toEuc.symm.continuous) v)).1
  have : IsFiniteMeasure _ := hspec.1
  unfold bochnerMomMeasure
  exact Measure.isFiniteMeasure_map _ _

/-- **Characteristic Function & Total Mass of `bochnerMomMeasure` (`bochnerMomMeasure_spec`):**
    `∫ exp(i ⟨q, x⟩_M) dμ_v(q) = ⟪v, U ⟨x, 1⟩ v⟫_ℂ` and `μ_v.real univ = ‖v‖ ^ 2`. -/
theorem bochnerMomMeasure_spec
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (v : K) :
    (∀ x : Spacetime4,
      (∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))
        ∂(bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v)) =
      ⟪v, U ⟨x, 1⟩ v⟫_ℂ) ∧
    (bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v).real Set.univ = ‖v‖ ^ 2 := by
  let hT := translation_group_from_poincare U hU_one hU_mul hU_unit
  let U_euc : EuclideanSpace ℝ (Fin 4) → (K →L[ℂ] K) := fun ξ ↦ U ⟨toEuc.symm ξ, 1⟩
  have h0 : U_euc 0 = 1 := by simp [U_euc, hT.1]
  have hadd : ∀ ξ₁ ξ₂, U_euc (ξ₁ + ξ₂) = (U_euc ξ₁).comp (U_euc ξ₂) := fun ξ₁ ξ₂ ↦ by
    dsimp [U_euc]; rw [map_add, hT.2.1]
  have hnorm : ∀ ξ w, ‖U_euc ξ w‖ = ‖w‖ := fun ξ w ↦ hT.2.2 _ w
  have hcont : ∀ w, Continuous (fun ξ ↦ U_euc ξ w) := fun w ↦
    (hU_trans_cont w).comp toEuc.symm.continuous
  let ν := Classical.choose (unitaryGroup_existsUnique_measure U_euc h0 hadd hnorm hcont v)
  have hν := (Classical.choose_spec (unitaryGroup_existsUnique_measure U_euc h0 hadd hnorm hcont
      v)).1
  have : IsFiniteMeasure ν := hν.1
  have hchar : ∀ x : Spacetime4,
      (∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))
        ∂(ν.map pOfFreq)) = ⟪v, U ⟨x, 1⟩ v⟫_ℂ := by
    intro x
    have hc_exp : Continuous (fun q : Spacetime4 ↦
        Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) := by
      unfold minkowskiInner4; fun_prop
    rw [integral_map pOfFreq.continuous.measurable.aemeasurable hc_exp.aestronglyMeasurable]
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 4),
        Complex.exp (Complex.I * (minkowskiInner4 (pOfFreq ξ) x : ℂ)) =
          Complex.exp (((inner ℝ ξ (toEuc x) : ℝ) : ℂ) * Complex.I) := fun ξ ↦ by
      rw [minkowskiInner4_pOfFreq, mul_comm]
    simp_rw [hpt]
    rw [← charFun_apply, hν.2 (toEuc x)]
    simp [U_euc]
  refine ⟨hchar, ?_⟩
  have h0_eval := hchar 0
  have hexp0 : ∀ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q 0 : ℂ)) = 1 :=
      fun q ↦ by
    have hm0 : minkowskiInner4 q 0 = 0 := by unfold minkowskiInner4; simp
    rw [hm0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  simp_rw [hexp0] at h0_eval
  rw [integral_const, Complex.real_smul, mul_one] at h0_eval
  have hU0 : U ⟨0, 1⟩ v = v := by rw [hT.1]; rfl
  rw [hU0] at h0_eval
  have hre := congrArg Complex.re h0_eval
  have hnorm_re : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [Complex.ofReal_re, hnorm_re] at hre
  exact hre

/-- Uniqueness of any finite measure on `Spacetime4` matching all Minkowski Fourier phases. -/
theorem bochnerMomMeasure_ext {μ₁ μ₂ : Measure Spacetime4}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (heq : ∀ x : Spacetime4,
      (∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ₁) =
      (∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ₂)) :
    μ₁ = μ₂ := by
  have hmap : μ₁.map pOfFreq.symm = μ₂.map pOfFreq.symm := by
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    let x : Spacetime4 := toEuc.symm ξ
    have h1 : charFun (μ₁.map pOfFreq.symm) ξ =
        ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ₁ := by
      rw [charFun_apply, integral_map pOfFreq.symm.continuous.measurable.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        have hm := minkowskiInner4_pOfFreq (pOfFreq.symm q) x
        rw [pOfFreq.apply_symm_apply, toEuc.apply_symm_apply] at hm
        dsimp only
        rw [← hm, mul_comm]
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
    have h2 : charFun (μ₂.map pOfFreq.symm) ξ =
        ∫ q : Spacetime4, Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ₂ := by
      rw [charFun_apply, integral_map pOfFreq.symm.continuous.measurable.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        have hm := minkowskiInner4_pOfFreq (pOfFreq.symm q) x
        rw [pOfFreq.apply_symm_apply, toEuc.apply_symm_apply] at hm
        dsimp only
        rw [← hm, mul_comm]
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
    rw [h1, h2, heq x]
  have hid1 : (μ₁.map pOfFreq.symm).map pOfFreq = μ₁ := by
    rw [Measure.map_map pOfFreq.continuous.measurable pOfFreq.symm.continuous.measurable]
    simp
  have hid2 : (μ₂.map pOfFreq.symm).map pOfFreq = μ₂ := by
    rw [Measure.map_map pOfFreq.continuous.measurable pOfFreq.symm.continuous.measurable]
    simp
  rw [← hid1, ← hid2, hmap]

/-- **Lorentz Equivariance of `bochnerMomMeasure` (`bochnerMomMeasure_lorentz`):**
    `bochnerMomMeasure (U ⟨0, Λ⁻¹⟩ v) = (bochnerMomMeasure v).map (fun q ↦ Matrix.mulVec Λ⁻¹.mat
    q)`. -/
theorem bochnerMomMeasure_lorentz
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (Λ : ProperOrthochronousLorentz4) (v : K) :
    bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont (U ⟨0, Λ⟩ v) =
      (bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v).map
        (fun q ↦ Matrix.mulVec Λ.mat q) := by
  have hm_meas : Measurable (fun q : Spacetime4 ↦ Matrix.mulVec Λ.mat q) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have : IsFiniteMeasure
      ((bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v).map
        (fun q ↦ Matrix.mulVec Λ.mat q)) :=
    Measure.isFiniteMeasure_map _ _
  refine bochnerMomMeasure_ext fun x ↦ ?_
  rw [(bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont (U ⟨0, Λ⟩ v)).1 x]
  have hc_exp : Continuous (fun q : Spacetime4 ↦
      Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) := by
    unfold minkowskiInner4; fun_prop
  rw [integral_map hm_meas.aemeasurable hc_exp.aestronglyMeasurable]
  -- Use Lorentz invariance of `minkowskiInner4`: `⟨Λ q, x⟩_M = ⟨q, Λ⁻¹ x⟩_M`
  have hmink_lor : ∀ q : Spacetime4,
      minkowskiInner4 (Matrix.mulVec Λ.mat q) x =
        minkowskiInner4 q (Matrix.mulVec Λ⁻¹.mat x) := fun q ↦ by
    have hdot : ∀ a b : Spacetime4,
        minkowskiInner4 a b = dotProduct a (Matrix.mulVec minkowskiEta4 b) := fun a b ↦ by
      simp [minkowskiInner4, minkowskiEta4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        Fin.sum_univ_four]
      ring
    have hpres : ∀ a b : Spacetime4,
        minkowskiInner4 (Matrix.mulVec Λ.mat a) (Matrix.mulVec Λ.mat b) = minkowskiInner4 a b :=
      fun a b ↦ by
        rw [hdot, hdot, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Λ.hmetric]
    have h1 := hpres q (Matrix.mulVec Λ⁻¹.mat x)
    have h2 : Matrix.mulVec Λ.mat (Matrix.mulVec Λ⁻¹.mat x) = x := by
      rw [Matrix.mulVec_mulVec]
      change Matrix.mulVec (Λ.mat * Λ.invMat) x = x
      rw [Λ.hmul_inv, Matrix.one_mulVec]
    rwa [h2] at h1
  simp_rw [hmink_lor]
  rw [(bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont v).1 (Matrix.mulVec Λ⁻¹.mat x)]
  -- Use `U ⟨x, 1⟩ (U ⟨0, Λ⟩ v) = U ⟨0, Λ⟩ (U ⟨Λ⁻¹ x, 1⟩ v)` and unitarity of `U ⟨0, Λ⟩`
  have hgrp : (⟨x, 1⟩ : PoincareProper4D) * ⟨0, Λ⟩ = ⟨0, Λ⟩ * ⟨Matrix.mulVec Λ⁻¹.mat x, 1⟩ := by
    apply PoincareProper4D.ext
    · change x + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 =
        0 + Matrix.mulVec Λ.mat (Matrix.mulVec Λ⁻¹.mat x)
      rw [Matrix.mulVec_zero, add_zero, zero_add, Matrix.mulVec_mulVec]
      change x = Matrix.mulVec (Λ.mat * Λ.invMat) x
      rw [Λ.hmul_inv, Matrix.one_mulVec]
    · change (1 : ProperOrthochronousLorentz4) * Λ = Λ * 1
      rw [one_mul, mul_one]
  have hop : U ⟨x, 1⟩ (U ⟨0, Λ⟩ v) = U ⟨0, Λ⟩ (U ⟨Matrix.mulVec Λ⁻¹.mat x, 1⟩ v) := by
    change ((U ⟨x, 1⟩).comp (U ⟨0, Λ⟩)) v = ((U ⟨0, Λ⟩).comp (U ⟨Matrix.mulVec Λ⁻¹.mat x, 1⟩)) v
    rw [← hU_mul, ← hU_mul, hgrp]
  rw [hop, hU_unit ⟨0, Λ⟩]

/-- **Bochner–OS–Boost Spectral Support Theorem
    (`bochnerMomMeasure_cone_and_shell_of_osIsometry`):**
    Whenever `(K, Ω, U)` embeds isometrically via `J : K →ₗᵢ[ℂ] OSHilbertC D` into an OS Hilbert
    space `OSHilbertC D` with time-zero continuity `hcont`, positive spectral gap `OSHasMassGap D
    Δ`,
    `J Ω = osVacuumC D`, and time-translation intertwining `J (U ⟨t • ![1,0,0,0], 1⟩ v) =
    osRealTime D (-t) (J v)`:
    1. Every vector `v : K` satisfies `μ_v (ClosedForwardCone4D)ᶜ = 0` and `μ_v
    (VacuumOrMassShell4D Δ)ᶜ = 0`;
    2. Every vacuum-orthogonal vector `⟪Ω, v⟫_ℂ = 0` satisfies `μ_v (PositiveMassShell4D Δ)ᶜ = 0`;
    3. Both Wightman Fourier spectral clauses `hFourier_spec_all` and `hFourier_spec_perp` hold
    on `K`! -/
theorem bochnerMomMeasure_cone_and_shell_of_osIsometry
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E)
    (hcont_D : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Ω : K) (hΩ_norm : ‖Ω‖ = 1)
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_vac : ∀ g : PoincareProper4D, U g Ω = Ω)
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (J : K →ₗᵢ[ℂ] OSHilbertC D)
    (hJ_vac : J Ω = osVacuumC D)
    (hJ_time : ∀ (t : ℝ) (v : K),
      J (U ⟨![t, 0, 0, 0], 1⟩ v) = osRealTime D (-t) (J v)) :
    (∀ v : K,
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (ClosedForwardCone4D)ᶜ = 0 ∧
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (VacuumOrMassShell4D Δ)ᶜ = 0) ∧
    (∀ v : K, ⟪Ω, v⟫_ℂ = 0 →
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (PositiveMassShell4D Δ)ᶜ = 0) ∧
    (∀ (φ ψ : K) (f : SchwartzMap Spacetime4 ℂ),
      (∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, U ⟨x, 1⟩ ψ⟫_ℂ) = 0) ∧
    (∀ (φ ψ : K) (f : SchwartzMap Spacetime4 ℂ),
      ⟪Ω, ψ⟫_ℂ = 0 →
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, U ⟨x, 1⟩ ψ⟫_ℂ) = 0) := by
  let μ := bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont
  -- Step 1: Identify 1D energy marginal `(μ w).map (fun q ↦ q 0)` with `(energyMeasure D (J w)).map
  -- energyOf`!
  have h1D_eq : ∀ w : K,
      (μ w).map (fun q : Spacetime4 ↦ q 0) = (energyMeasure D (J w)).map energyOf := by
    intro w
    have : IsFiniteMeasure ((μ w).map (fun q : Spacetime4 ↦ q 0)) :=
      Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((energyMeasure D (J w)).map energyOf) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have h0_mass := energyMeasure_zero_eq_zero D hcont_D (J w)
    have hRHS := inner_osRealTime_eq_charFun D (J w) h0_mass (-t)
    rw [neg_neg, ← hJ_time t w, J.inner_map_map] at hRHS
    rw [← hRHS]
    rw [charFun_apply_real, integral_map (measurable_pi_apply 0).aemeasurable]
    · rw [← (bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont w).1 ![t, 0, 0, 0]]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      have hm : minkowskiInner4 q ![t, 0, 0, 0] = t * q 0 := by
        unfold minkowskiInner4; simp; ring
      dsimp only
      rw [hm]
      push_cast; ring_nf
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).aestronglyMeasurable
  -- Step 2: Every `w : K` has `(μ w) {q | q 0 < 0} = 0`!
  have hneg_null : ∀ w : K, μ w {q : Spacetime4 | q 0 < 0} = 0 := by
    intro w
    have hpull : μ w {q : Spacetime4 | q 0 < 0} =
        ((μ w).map (fun q : Spacetime4 ↦ q 0)) (Set.Iio 0) :=
      (Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio).symm
    rw [hpull, h1D_eq w, Measure.map_apply measurable_energyOf measurableSet_Iio]
    have hemp : energyOf ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, energyOf, Set.mem_empty_iff_false, iff_false,
        not_lt, neg_nonneg]
      exact Real.log_nonpos x.2.1 x.2.2
    rw [hemp, measure_empty]
  -- Step 3: Every `w : K` with `⟪Ω, w⟫_ℂ = 0` has `(μ w) {q | q 0 < Δ} = 0`!
  have hsubgap_null : ∀ w : K, ⟪Ω, w⟫_ℂ = 0 → μ w {q : Spacetime4 | q 0 < Δ} = 0 := by
    intro w hw0
    have hJw0 : inner ℂ (osVacuumC D) (J w) = 0 := by
      rw [← hJ_vac, J.inner_map_map, hw0]
    have hpull : μ w {q : Spacetime4 | q 0 < Δ} =
        ((μ w).map (fun q : Spacetime4 ↦ q 0)) (Set.Iio Δ) :=
      (Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio).symm
    rw [hpull, h1D_eq w, Measure.map_apply measurable_energyOf measurableSet_Iio]
    have hsub : energyOf ⁻¹' Set.Iio Δ ⊆
        {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} ∪
          {x : Set.Icc (0 : ℝ) 1 | Real.exp (-Δ) < (x : ℝ)} := by
      intro x hx
      by_cases hx0 : (x : ℝ) = 0
      · exact Or.inl hx0
      · refine Or.inr ?_
        have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
        change -Real.log (x : ℝ) < Δ at hx
        have hlt : -Δ < Real.log (x : ℝ) := by linarith
        rwa [← Real.exp_lt_exp, Real.exp_log hx_pos] at hlt
    exact measure_mono_null hsub (measure_union_null
      (energyMeasure_zero_eq_zero D hcont_D (J w))
      (energyMeasure_gap_complex D hgap (J w) hJw0))
  -- Step 4: Boost equivariance + `OSBoostForwardCone4D` gives `ClosedForwardCone4D` and
  -- `PositiveMassShell4D Δ`!
  have hcone_all : ∀ v : K, μ v (ClosedForwardCone4D)ᶜ = 0 := by
    intro v
    refine positive_energy_and_lorentz_implies_forward_cone (μ v) fun Λ ↦ ?_
    have hm_meas : Measurable (fun q : Spacetime4 ↦ Matrix.mulVec Λ.mat q) :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    have hlor := bochnerMomMeasure_lorentz U hU_one hU_mul hU_unit hU_trans_cont Λ v
    have hpull : μ (U ⟨0, Λ⟩ v) {q : Spacetime4 | q 0 < 0} =
        μ v {q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < 0} := by
      dsimp [μ]
      rw [hlor, Measure.map_apply hm_meas (measurableSet_lt (measurable_pi_apply 0)
          measurable_const)]
      rfl
    rw [← hpull]
    exact hneg_null (U ⟨0, Λ⟩ v)
  have hshell_perp : ∀ v : K, ⟪Ω, v⟫_ℂ = 0 → μ v (PositiveMassShell4D Δ)ᶜ = 0 := by
    intro v hv0
    refine mass_gap_and_lorentz_implies_mass_shell (μ v) hgap.1 fun Λ ↦ ?_
    have hm_meas : Measurable (fun q : Spacetime4 ↦ Matrix.mulVec Λ.mat q) :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    have hlor := bochnerMomMeasure_lorentz U hU_one hU_mul hU_unit hU_trans_cont Λ v
    have hpull : μ (U ⟨0, Λ⟩ v) {q : Spacetime4 | q 0 < Δ} =
        μ v {q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < Δ} := by
      dsimp [μ]
      rw [hlor, Measure.map_apply hm_meas (measurableSet_lt (measurable_pi_apply 0)
          measurable_const)]
      rfl
    have hUΛ_orth : ⟪Ω, U ⟨0, Λ⟩ v⟫_ℂ = 0 := by
      have hv_inv : U ⟨0, Λ⟩ Ω = Ω := hU_vac ⟨0, Λ⟩
      rw [← hv_inv, hU_unit ⟨0, Λ⟩, hv0]
    rw [← hpull]
    exact hsubgap_null (U ⟨0, Λ⟩ v) hUΛ_orth
  -- Step 5: Fubini identity `∫ x, f x * ⟪v, U ⟨x, 1⟩ v⟫_ℂ = ∫ q, minkowskiFourier f q ∂(μ v)`!
  have hfub_diag : ∀ (v : K) (f : SchwartzMap Spacetime4 ℂ),
      (∫ x : Spacetime4, f x * ⟪v, U ⟨x, 1⟩ v⟫_ℂ) =
        ∫ q : Spacetime4, minkowskiFourier f q ∂(μ v) := by
    intro v f
    have hspec := (bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont v).1
    simp_rw [← hspec, ← integral_const_mul]
    have hprod_int : Integrable (Function.uncurry fun (x q : Spacetime4) ↦
        f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)))
        ((volume : Measure Spacetime4).prod (μ v)) := by
      have hc : Continuous (Function.uncurry fun (x q : Spacetime4) ↦
          f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) := by
        unfold Function.uncurry minkowskiInner4
        exact (f.continuous.comp continuous_fst).mul (by fun_prop)
      refine (f.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [integral_integral_swap hprod_int]
    rfl
  -- Step 6: Deduce `hFourier_spec_perp`, `hFourier_spec_all`, and `μ v (VacuumOrMassShell4D Δ)ᶜ =
  -- 0`!
  have hspec_perp : ∀ (φ ψ : K) (f : SchwartzMap Spacetime4 ℂ),
      ⟪Ω, ψ⟫_ℂ = 0 →
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, U ⟨x, 1⟩ ψ⟫_ℂ) = 0 := by
    intro φ ψ f hψ0 hf
    have hdiag0 : ∀ w : K, ⟪Ω, w⟫_ℂ = 0 →
        (∫ x : Spacetime4, f x * ⟪w, U ⟨x, 1⟩ w⟫_ℂ) = 0 := by
      intro w hw0
      rw [hfub_diag w f]
      have hae : ∀ᵐ q ∂(μ w), minkowskiFourier f q = 0 := by
        have hn := hshell_perp w hw0
        rw [ae_iff]
        refine measure_mono_null (fun q hq hmem ↦ hq (hf q hmem)) hn
      exact integral_eq_zero_of_ae hae
    -- Project `φ` onto `Ω⊥`: `φ_perp := φ - ⟪Ω, φ⟫_ℂ • Ω`
    let φ_p : K := φ - ⟪Ω, φ⟫_ℂ • Ω
    have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ_norm]; simp
    have hφp0 : ⟪Ω, φ_p⟫_ℂ = 0 := by
      dsimp [φ_p]; rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
    have hUψ_orth : ∀ x : Spacetime4, ⟪Ω, U ⟨x, 1⟩ ψ⟫_ℂ = 0 := fun x ↦ by
      conv_lhs => rw [← hU_vac ⟨x, 1⟩]
      rw [hU_unit ⟨x, 1⟩, hψ0]
    have hred : ∀ x : Spacetime4, f x * ⟪φ, U ⟨x, 1⟩ ψ⟫_ℂ = f x * ⟪φ_p, U ⟨x, 1⟩ ψ⟫_ℂ := fun x ↦ by
      have hsplit : φ = φ_p + ⟪Ω, φ⟫_ℂ • Ω := by dsimp [φ_p]; abel
      conv_lhs => rw [hsplit]
      rw [inner_add_left, inner_smul_left, hUψ_orth x, mul_zero, add_zero]
    simp_rw [hred]
    -- Polarization on `φ_p` and `ψ` (both orthogonal to `Ω`!)
    have hpol : ∀ x : Spacetime4,
        f x * ⟪φ_p, U ⟨x, 1⟩ ψ⟫_ℂ =
          (1 / 4 : ℂ) * (f x * ⟪φ_p + ψ, U ⟨x, 1⟩ (φ_p + ψ)⟫_ℂ) -
          (1 / 4 : ℂ) * (f x * ⟪φ_p - ψ, U ⟨x, 1⟩ (φ_p - ψ)⟫_ℂ) -
          (Complex.I / 4 : ℂ) * (f x * ⟪φ_p + Complex.I • ψ, U ⟨x, 1⟩ (φ_p + Complex.I • ψ)⟫_ℂ) +
          (Complex.I / 4 : ℂ) * (f x * ⟪φ_p - Complex.I • ψ, U ⟨x,
              1⟩ (φ_p - Complex.I • ψ)⟫_ℂ) := by
      intro x
      rw [inner_polarization (U ⟨x, 1⟩) φ_p ψ]
      ring
    have hint_pair : ∀ u w : K, Integrable (fun x : Spacetime4 ↦ f x * ⟪u, U ⟨x,
        1⟩ w⟫_ℂ) volume := by
      intro u w
      have hc : Continuous (fun x : Spacetime4 ↦ f x * ⟪u, U ⟨x, 1⟩ w⟫_ℂ) :=
        f.continuous.mul (continuous_const.inner (hU_trans_cont w))
      have hT := translation_group_from_poincare U hU_one hU_mul hU_unit
      refine (f.integrable.norm.mul_const (‖u‖ * ‖w‖)).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖⟪u, U ⟨x, 1⟩ w⟫_ℂ‖ ≤ ‖u‖ * ‖U ⟨x, 1⟩ w‖ := norm_inner_le_norm _ _
        _ = ‖u‖ * ‖w‖ := by rw [hT.2.2]
    simp_rw [hpol]
    have i1 := (hint_pair (φ_p + ψ) (φ_p + ψ)).const_mul (1 / 4 : ℂ)
    have i2 := (hint_pair (φ_p - ψ) (φ_p - ψ)).const_mul (1 / 4 : ℂ)
    have i3 := (hint_pair (φ_p + Complex.I • ψ) (φ_p + Complex.I • ψ)).const_mul (Complex.I / 4 : ℂ)
    have i4 := (hint_pair (φ_p - Complex.I • ψ) (φ_p - Complex.I • ψ)).const_mul (Complex.I / 4 : ℂ)
    have hI12 := integral_sub i1 i2
    have hI123 := integral_sub (i1.sub i2) i3
    have hI1234 := integral_add ((i1.sub i2).sub i3) i4
    simp only [Pi.sub_apply] at hI12 hI123 hI1234
    rw [hI1234, hI123, hI12,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hdiag0 _ (by rw [inner_add_right, hφp0, hψ0, add_zero]),
      hdiag0 _ (by rw [inner_sub_right, hφp0, hψ0, sub_zero]),
      hdiag0 _ (by rw [inner_add_right, inner_smul_right, hφp0, hψ0, mul_zero, add_zero]),
      hdiag0 _ (by rw [inner_sub_right, inner_smul_right, hφp0, hψ0, mul_zero, sub_zero])]
    ring
  have hspec_all : ∀ (φ ψ : K) (f : SchwartzMap Spacetime4 ℂ),
      (∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, U ⟨x, 1⟩ ψ⟫_ℂ) = 0 := by
    intro φ ψ f hf
    let ψ_p : K := ψ - ⟪Ω, ψ⟫_ℂ • Ω
    have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ_norm]; simp
    have hψp0 : ⟪Ω, ψ_p⟫_ℂ = 0 := by
      dsimp [ψ_p]; rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
    have h1 := hspec_perp φ ψ_p f hψp0 (fun p hp ↦ hf p (Or.inr hp))
    have hf0 : (∫ x : Spacetime4, f x) = 0 := by
      have h0 := hf 0 (Or.inl rfl)
      have he : minkowskiFourier f 0 = ∫ x : Spacetime4, f x := by
        unfold minkowskiFourier
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hm0 : minkowskiInner4 0 x = 0 := by unfold minkowskiInner4; simp
        dsimp only
        rw [hm0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      rwa [he] at h0
    have hpt : ∀ x : Spacetime4,
        f x * ⟪φ, U ⟨x, 1⟩ ψ⟫_ℂ =
          f x * ⟪φ, U ⟨x, 1⟩ ψ_p⟫_ℂ + f x * (⟪Ω, ψ⟫_ℂ * ⟪φ, Ω⟫_ℂ) := by
      intro x
      have hsplit : ψ = ψ_p + ⟪Ω, ψ⟫_ℂ • Ω := by dsimp [ψ_p]; abel
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, hU_vac ⟨x, 1⟩, inner_add_right, inner_smul_right, mul_add]
    have hint_p : Integrable (fun x : Spacetime4 ↦ f x * ⟪φ, U ⟨x, 1⟩ ψ_p⟫_ℂ) volume := by
      have hc : Continuous (fun x : Spacetime4 ↦ f x * ⟪φ, U ⟨x, 1⟩ ψ_p⟫_ℂ) :=
        f.continuous.mul (continuous_const.inner (hU_trans_cont ψ_p))
      have hT := translation_group_from_poincare U hU_one hU_mul hU_unit
      refine (f.integrable.norm.mul_const (‖φ‖ * ‖ψ_p‖)).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖⟪φ, U ⟨x, 1⟩ ψ_p⟫_ℂ‖ ≤ ‖φ‖ * ‖U ⟨x, 1⟩ ψ_p‖ := norm_inner_le_norm _ _
        _ = ‖φ‖ * ‖ψ_p‖ := by rw [hT.2.2]
    simp_rw [hpt]
    rw [integral_add hint_p (f.integrable.mul_const _), h1, integral_mul_const, hf0,
      zero_mul, add_zero]
  -- Also prove `μ v (VacuumOrMassShell4D Δ)ᶜ = 0` from `μ v = μ (perp v) + ‖⟪Ω, v⟫‖² • dirac 0`!
  have hvac_shell_all : ∀ v : K, μ v (VacuumOrMassShell4D Δ)ᶜ = 0 := by
    intro v
    let v_p : K := v - ⟪Ω, v⟫_ℂ • Ω
    have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ_norm]; simp
    have hvp0 : ⟪Ω, v_p⟫_ℂ = 0 := by
      dsimp [v_p]; rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
    let c_nn : NNReal := ⟨‖⟪Ω, v⟫_ℂ‖ ^ 2, sq_nonneg _⟩
    have : IsFiniteMeasure (μ v_p + c_nn • Measure.dirac (0 : Spacetime4)) := by
      infer_instance
    have hμ_decomp : μ v = μ v_p + c_nn • Measure.dirac (0 : Spacetime4) := by
      refine bochnerMomMeasure_ext fun x ↦ ?_
      have hc_exp : Continuous (fun q : Spacetime4 ↦
          Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) := by
        unfold minkowskiInner4; fun_prop
      have hi1 : Integrable (fun q : Spacetime4 ↦
          Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) (μ v_p) :=
        Integrable.of_bound hc_exp.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
      have hi2 : Integrable (fun q : Spacetime4 ↦
          Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) (c_nn • Measure.dirac 0) :=
        Integrable.of_bound hc_exp.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
      rw [(bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont v).1 x,
        integral_add_measure hi1 hi2,
        (bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont v_p).1 x,
        integral_smul_nnreal_measure, integral_dirac]
      have hm0 : minkowskiInner4 0 x = 0 := by unfold minkowskiInner4; simp
      rw [hm0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        NNReal.smul_def, Complex.real_smul, mul_one]
      have hsplit : v = v_p + ⟪Ω, v⟫_ℂ • Ω := by dsimp [v_p]; abel
      have hUvp_orth : ⟪Ω, U ⟨x, 1⟩ v_p⟫_ℂ = 0 := by
        conv_lhs => rw [← hU_vac ⟨x, 1⟩]
        rw [hU_unit ⟨x, 1⟩, hvp0]
      have hconj : ⟪v_p, Ω⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hvp0, map_zero]
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, hU_vac ⟨x, 1⟩, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [hconj, hUvp_orth, hΩ_inner, mul_zero, add_zero, zero_add, mul_one]
      rw [mul_comm ((starRingEnd ℂ) ⟪Ω, v⟫_ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    rw [hμ_decomp, Measure.add_apply, Measure.smul_apply]
    have h1 : μ v_p (VacuumOrMassShell4D Δ)ᶜ = 0 :=
      measure_mono_null (fun _ hq hp ↦ hq (Or.inr hp)) (hshell_perp v_p hvp0)
    have h0_mem : (0 : Spacetime4) ∈ VacuumOrMassShell4D Δ := Or.inl rfl
    have hmeas_compl : MeasurableSet (VacuumOrMassShell4D Δ)ᶜ :=
      ((measurableSet_singleton 0).union
        ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
          (measurableSet_le measurable_const
            (show Measurable (fun q : Spacetime4 ↦ minkowskiSq4 q) by
              unfold minkowskiSq4; fun_prop)))).compl
    have h2 : Measure.dirac (0 : Spacetime4) (VacuumOrMassShell4D Δ)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hmeas_compl]
      simp [h0_mem]
    rw [h1, h2, smul_zero, add_zero]
  exact ⟨fun v ↦ ⟨hcone_all v, hvac_shell_all v⟩, hshell_perp, hspec_all, hspec_perp⟩

/-- **1D Poisson Forward-Tube Semigroup (`poincareTubeOp`):**
    Defined on any complete complex Hilbert space `K` with unitary `U : PoincareProper4D → (K
    →L[ℂ] K)`
    and strong translation continuity via `(1 / π) • ∫ s : ℝ, (1 / (1 + s^2)) • U ⟨x + s • y,
    1⟩`. -/
def poincareTubeOp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (x y : Spacetime4) : K →L[ℂ] K := by
  have hnorm_U : ∀ (a : Spacetime4) (v : K), ‖U ⟨a, 1⟩ v‖ = ‖v‖ := fun a v ↦ by
    have hsq : ‖U ⟨a, 1⟩ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (U ⟨a, 1⟩ v),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) v, hU_unit ⟨a, 1⟩ v v]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hc_poiss : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by positivity
  have hint : ∀ v : K,
      Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v) volume := fun v ↦ by
    have hc : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v) :=
      hc_poiss.smul
        ((hU_trans_cont v).comp (continuous_const.add (continuous_id.smul continuous_const)))
    refine (integrable_inv_one_add_sq.mul_const ‖v‖).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, hnorm_U, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
  refine LinearMap.mkContinuous
    { toFun := fun v ↦ (1 / Real.pi : ℝ) •
        ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v
      map_add' := fun u v ↦ by
        have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ (u + v)) =
            fun s ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ u +
              (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v := by
          funext s; rw [map_add, smul_add]
        rw [e, integral_add (hint u) (hint v), smul_add]
      map_smul' := fun c v ↦ by
        have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ (c • v)) =
            fun s ↦ c • ((1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v) := by
          funext s; rw [map_smul, smul_comm]
        rw [e, integral_smul, smul_comm]; rfl }
    1
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      have h1 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
        (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v)
      have h2 : (∫ s : ℝ, ‖(1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v‖) = Real.pi * ‖v‖ := by
        have e : (fun s : ℝ ↦ ‖(1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v‖) =
            fun s ↦ (1 + s ^ 2)⁻¹ * ‖v‖ := by
          funext s; rw [norm_smul, hnorm_U, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
        rw [e, integral_mul_const, integral_univ_inv_one_add_sq]
      have h3 : (1 / Real.pi) * (Real.pi * ‖v‖) = ‖v‖ := by
        rw [← mul_assoc, one_div_mul_cancel Real.pi_pos.ne', one_mul]
      rw [← h3, ← h2]
      exact mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr Real.pi_pos).le)

lemma poincareTubeOp_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (x y : Spacetime4) (v : K) :
    poincareTubeOp U hU_unit hU_trans_cont x y v =
      (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v :=
  rfl

private lemma poincareTubeOp_integrable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (x y : Spacetime4) (v : K) :
    Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v) volume := by
  have hnorm_U : ∀ a : Spacetime4, ‖U ⟨a, 1⟩ v‖ = ‖v‖ := fun a ↦ by
    have hsq : ‖U ⟨a, 1⟩ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (U ⟨a, 1⟩ v),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) v, hU_unit ⟨a, 1⟩ v v]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hc_poiss : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by positivity
  have hc : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v) :=
    hc_poiss.smul
      ((hU_trans_cont v).comp (continuous_const.add (continuous_id.smul continuous_const)))
  refine (integrable_inv_one_add_sq.mul_const ‖v‖).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  rw [norm_smul, hnorm_U, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]

private lemma integral_inner_right_eq {α K : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {f : α → K} (hf : Integrable f μ) (v : K) :
    ⟪v, ∫ s, f s ∂μ⟫_ℂ = ∫ s, ⟪v, f s⟫_ℂ ∂μ :=
  ((innerSL ℂ v).integral_comp_comm hf).symm

private lemma poincareTubeOp_diag_abs_aux
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (x y : Spacetime4) (v : K) :
    ⟪v, poincareTubeOp U hU_unit hU_trans_cont x y v⟫_ℂ =
      ∫ q : Spacetime4,
        Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) *
          ((Real.exp (-|minkowskiInner4 q y|) : ℝ) : ℂ)
        ∂(bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v) := by
  let μ := bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont
  have hint := poincareTubeOp_integrable U hU_unit hU_trans_cont x y v
  rw [poincareTubeOp_apply, ← Complex.coe_smul, inner_smul_right, integral_inner_right_eq hint v]
  have hstep1 : (∫ s : ℝ, ⟪v, (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ v⟫_ℂ) =
      ∫ s : ℝ, ∫ q : Spacetime4,
        ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ)) ∂(μ v) := by
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← Complex.coe_smul, inner_smul_right,
      ← (bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont v).1 (x + s • y),
      ← integral_const_mul]
  rw [hstep1]
  have hprod_int : Integrable (Function.uncurry fun (s : ℝ) (q : Spacetime4) ↦
      ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ)))
      ((volume : Measure ℝ).prod (μ v)) := by
    have hc : Continuous (Function.uncurry fun (s : ℝ) (q : Spacetime4) ↦
        ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ))) := by
      have hc1 : Continuous (fun p : ℝ × Spacetime4 ↦ ((1 / (1 + p.1 ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.div (continuous_const.add (continuous_fst.pow 2)) fun _ ↦ by
            positivity)
      have hc2 : Continuous (fun p : ℝ × Spacetime4 ↦ minkowskiInner4 p.2 (x + p.1 • y)) := by
        unfold minkowskiInner4; fun_prop
      exact hc1.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hc2)))
    refine (integrable_inv_one_add_sq.mul_prod (integrable_const (1 : ℝ))).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div,
      abs_of_pos (by positivity), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hinner : (∫ s : ℝ, ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ))) =
      Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) *
        ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (minkowskiInner4 q y : ℂ)) /
          ((1 + s ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [OSPoincareAndTube4D.minkowskiInner4_add_right,
      OSPoincareAndTube4D.minkowskiInner4_smul_right]
    push_cast
    rw [mul_add, Complex.exp_add]
    have e : Complex.I * ((s : ℂ) * (minkowskiInner4 q y : ℂ)) =
        Complex.I * (s : ℂ) * (minkowskiInner4 q y : ℂ) := by ring
    rw [e]; ring
  rw [hinner, integral_exp_mul_I_div_one_add_sq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hpi]

private lemma poincareTubeOp_diag_cone_aux
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (hcone : ∀ v : K,
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (ClosedForwardCone4D)ᶜ = 0)
    (x : Spacetime4) {y : Spacetime4} (hy : y ∈ ClosedForwardCone4D) (v : K) :
    ⟪v, poincareTubeOp U hU_unit hU_trans_cont x y v⟫_ℂ =
      ∫ q : Spacetime4,
        Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ) - (minkowskiInner4 q y : ℂ))
        ∂(bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v) := by
  rw [poincareTubeOp_diag_abs_aux U hU_one hU_mul hU_unit hU_trans_cont x y v]
  have hae : ∀ᵐ q ∂(bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v),
      q ∈ ClosedForwardCone4D := by
    rw [ae_iff]; exact hcone v
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  have hnn := minkowskiInner4_nonneg_of_cone hq hy
  rw [abs_of_nonneg hnn, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add,
    ← sub_eq_add_neg]

private lemma poincareTubeOp_semigroup_aux
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (hcone : ∀ v : K,
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (ClosedForwardCone4D)ᶜ = 0)
    (x₁ y₁ x₂ y₂ : Spacetime4)
    (hy₁ : y₁ ∈ ClosedForwardCone4D) (hy₂ : y₂ ∈ ClosedForwardCone4D) :
    let T_op := poincareTubeOp U hU_unit hU_trans_cont
    T_op (x₁ + x₂) (y₁ + y₂) = (T_op x₁ y₁).comp (T_op x₂ y₂) := by
  intro T_op
  let μ := bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont
  have hT := translation_group_from_poincare U hU_one hU_mul hU_unit
  have hshift_Top : ∀ (a x y : Spacetime4) (v : K),
      U ⟨a, 1⟩ (T_op x y v) = T_op (a + x) y v := by
    intro a x y v
    have hint := poincareTubeOp_integrable U hU_unit hU_trans_cont x y v
    dsimp only [T_op]
    rw [poincareTubeOp_apply, poincareTubeOp_apply, clm_real_smul,
      ← (U ⟨a, 1⟩).integral_comp_comm hint]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [clm_real_smul, ← ContinuousLinearMap.comp_apply, ← hT.2.1 a (x + s • y), add_assoc]
  have hy12 : y₁ + y₂ ∈ ClosedForwardCone4D :=
    ⟨add_nonneg hy₁.1 hy₂.1, by
      have h := minkowskiInner4_nonneg_of_cone hy₁ hy₂
      have h1_sq : 0 ≤ minkowskiSq4 y₁ := hy₁.2
      have h2_sq : 0 ≤ minkowskiSq4 y₂ := hy₂.2
      unfold minkowskiSq4 minkowskiInner4 at *
      simp only [Pi.add_apply]
      nlinarith⟩
  refine clm_eq_of_inner_self_eq fun v ↦ ?_
  rw [poincareTubeOp_diag_cone_aux U hU_one hU_mul hU_unit hU_trans_cont hcone (x₁ + x₂) hy12 v]
  have hint1 := poincareTubeOp_integrable U hU_unit hU_trans_cont x₁ y₁ (T_op x₂ y₂ v)
  rw [ContinuousLinearMap.comp_apply]
  dsimp only [T_op]
  rw [poincareTubeOp_apply U hU_unit hU_trans_cont x₁ y₁,
    ← Complex.coe_smul, inner_smul_right, integral_inner_right_eq hint1 v]
  have hstep : (∫ s₁ : ℝ, ⟪v, (1 / (1 + s₁ ^ 2) : ℝ) • U ⟨x₁ + s₁ • y₁, 1⟩ (T_op x₂ y₂ v)⟫_ℂ) =
      ∫ s₁ : ℝ, ∫ q : Spacetime4,
        ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
            ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)) ∂(μ v) := by
    refine integral_congr_ae (Eventually.of_forall fun s₁ ↦ ?_)
    dsimp only
    rw [← Complex.coe_smul, inner_smul_right, hshift_Top,
      poincareTubeOp_diag_abs_aux U hU_one hU_mul hU_unit hU_trans_cont, ← integral_const_mul]
  rw [hstep]
  have hprod_int : Integrable (Function.uncurry fun (s₁ : ℝ) (q : Spacetime4) ↦
      ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
          ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)))
      ((volume : Measure ℝ).prod (μ v)) := by
    have hc : Continuous (Function.uncurry fun (s₁ : ℝ) (q : Spacetime4) ↦
        ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
            ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ))) := by
      have hc1 : Continuous (fun p : ℝ × Spacetime4 ↦ ((1 / (1 + p.1 ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.div (continuous_const.add (continuous_fst.pow 2)) fun _ ↦ by
            positivity)
      have hc2 : Continuous (fun p : ℝ × Spacetime4 ↦
          minkowskiInner4 p.2 ((x₁ + p.1 • y₁) + x₂)) := by
        unfold minkowskiInner4; fun_prop
      have hc3 : Continuous (fun p : ℝ × Spacetime4 ↦
          ((Real.exp (-|minkowskiInner4 p.2 y₂|) : ℝ) : ℂ)) := by
        unfold minkowskiInner4; fun_prop
      exact hc1.mul ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hc2))).mul hc3)
    refine (integrable_inv_one_add_sq.mul_prod (integrable_const (1 : ℝ))).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div,
      abs_of_pos (by positivity), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-|minkowskiInner4 p.2 y₂|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [abs_nonneg (minkowskiInner4 p.2 y₂)]
    simpa using mul_le_mul_of_nonneg_left hexp1 (by positivity)
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  have hae : ∀ᵐ q ∂(μ v), q ∈ ClosedForwardCone4D := by rw [ae_iff]; exact hcone v
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  have hinner : (∫ s₁ : ℝ, ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
          ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ))) =
      (Complex.exp (Complex.I * (minkowskiInner4 q (x₁ + x₂) : ℂ)) *
        ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)) *
        ∫ s₁ : ℝ, Complex.exp (Complex.I * (s₁ : ℂ) * (minkowskiInner4 q y₁ : ℂ)) /
          ((1 + s₁ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s₁ ↦ ?_)
    dsimp only
    have evec : (x₁ + s₁ • y₁) + x₂ = (x₁ + x₂) + s₁ • y₁ := by abel
    rw [evec, OSPoincareAndTube4D.minkowskiInner4_add_right,
      OSPoincareAndTube4D.minkowskiInner4_smul_right]
    push_cast; rw [mul_add, Complex.exp_add]
    have e : Complex.I * ((s₁ : ℂ) * (minkowskiInner4 q y₁ : ℂ)) =
        Complex.I * (s₁ : ℂ) * (minkowskiInner4 q y₁ : ℂ) := by ring
    rw [e]; ring
  rw [hinner, integral_exp_mul_I_div_one_add_sq]
  have h1 := minkowskiInner4_nonneg_of_cone hq hy₁
  have h2 := minkowskiInner4_nonneg_of_cone hq hy₂
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [abs_of_nonneg h1, abs_of_nonneg h2, Complex.ofReal_div, Complex.ofReal_one]
  have hpull_pi : ((1 : ℂ) / Real.pi) *
      ((Complex.exp (Complex.I * (minkowskiInner4 q (x₁ + x₂) : ℂ)) *
        ((Real.exp (-minkowskiInner4 q y₂) : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * ((Real.exp (-minkowskiInner4 q y₁) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (minkowskiInner4 q (x₁ + x₂) : ℂ)) *
        ((Real.exp (-minkowskiInner4 q y₁) : ℝ) : ℂ) *
        ((Real.exp (-minkowskiInner4 q y₂) : ℝ) : ℂ) := by
    field_simp [hpi]
  rw [hpull_pi, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_neg,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [OSPoincareAndTube4D.minkowskiInner4_add_right]
  push_cast; ring

private lemma poincareTubeOp_holo_aux
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (hcone : ∀ v : K,
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (ClosedForwardCone4D)ᶜ = 0)
    (φ ψ : K) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4) (hz₀ : imVec4 z₀ ∈ ForwardCone4D) :
    let T_op := poincareTubeOp U hU_unit hU_trans_cont
    DifferentiableAt ℂ
      (fun w : ℂ ↦
        let z := Function.update z₀ μ₀ w
        ⟪φ, T_op (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
      (z₀ μ₀) := by
  intro T_op
  let μ := bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont
  have hdiag_holo : ∀ v : K,
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪v, T_op (fun ν ↦ (z ν).re) (imVec4 z) v⟫_ℂ)
        (z₀ μ₀) := by
    intro v
    set m : ℝ := coneMargin (imVec4 z₀)
    have hm : 0 < m := coneMargin_pos hz₀
    set r : ℝ := m / 4
    have hr : 0 < r := by positivity
    have hae : ∀ᵐ q ∂(μ v), q ∈ ClosedForwardCone4D := by rw [ae_iff]; exact hcone v
    let F : ℂ → Spacetime4 → ℂ := fun z q ↦
      Complex.exp (Complex.I * (minkowskiInner4 q (reVec4 (Function.update z₀ μ₀ z)) : ℂ) -
        (minkowskiInner4 q (imVec4 (Function.update z₀ μ₀ z)) : ℂ))
    let F' : ℂ → Spacetime4 → ℂ := fun z q ↦
      (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) * F z q
    have hF_eq : ∀ z q, F z q =
        Complex.exp (∑ ν : Fin 4,
          Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update z₀ μ₀ z ν) := by
      intro z q
      dsimp [F]
      congr 1
      rw [minkowskiInner4_eq_sum_etaSign, minkowskiInner4_eq_sum_etaSign]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      calc Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ) * ((Function.update z₀ μ₀ z ν).re : ℂ)) -
            (etaSign ν : ℂ) * (q ν : ℂ) * ((Function.update z₀ μ₀ z ν).im : ℂ)
          = Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ)) *
              (((Function.update z₀ μ₀ z ν).re : ℂ) +
                ((Function.update z₀ μ₀ z ν).im : ℂ) * Complex.I) := by
            linear_combination -((etaSign ν : ℂ) * (q ν : ℂ) *
              ((Function.update z₀ μ₀ z ν).im : ℂ)) * Complex.I_sq
        _ = Complex.I * ((etaSign ν : ℂ) * (q ν : ℂ)) * Function.update z₀ μ₀ z ν := by
            rw [Complex.re_add_im]
    have hderiv_pt : ∀ (q : Spacetime4) (z : ℂ), HasDerivAt (fun w ↦ F w q) (F' z q) z := by
      intro q z
      have hlin : HasDerivAt (fun w : ℂ ↦
            ∑ ν : Fin 4, Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update z₀ μ₀ w ν)
          (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) z := by
        have hsum : (fun w : ℂ ↦ ∑ ν : Fin 4,
              Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update z₀ μ₀ w ν) =
            fun w : ℂ ↦ Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ) * w +
              ∑ ν ∈ Finset.univ.erase μ₀,
                Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * z₀ ν := by
          funext w
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀), Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun ν hν ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
        rw [hsum]
        simpa using ((hasDerivAt_id z).const_mul
          (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ))).add_const
          (∑ ν ∈ Finset.univ.erase μ₀, Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * z₀ ν)
      have hexp := hlin.cexp
      have heq1 : (fun w ↦ F w q) =
          fun w ↦ Complex.exp (∑ ν : Fin 4,
            Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update z₀ μ₀ w ν) :=
        funext fun w ↦ hF_eq w q
      have hF'_rw : F' z q = Complex.exp (∑ ν : Fin 4,
          Complex.I * ((etaSign ν * q ν : ℝ) : ℂ) * Function.update z₀ μ₀ z ν) *
          (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) := by
        rw [← hF_eq z q]; dsimp [F']; ring
      rw [heq1, hF'_rw]
      exact hexp
    have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (μ v) := fun z ↦
      (continuous_tubeExp (reVec4 (Function.update z₀ μ₀ z))
        (imVec4 (Function.update z₀ μ₀ z))).aestronglyMeasurable
    have hF_int : Integrable (F (z₀ μ₀)) (μ v) := by
      refine Integrable.of_bound (hF_meas (z₀ μ₀)) 1 ?_
      filter_upwards [hae] with q hq
      dsimp [F]
      rw [Function.update_eq_self, Complex.norm_exp]
      have hre : (Complex.I * (minkowskiInner4 q (reVec4 z₀) : ℂ) -
          (minkowskiInner4 q (imVec4 z₀) : ℂ)).re = -minkowskiInner4 q (imVec4 z₀) := by simp
      rw [hre, Real.exp_le_one_iff]
      linarith [minkowskiInner4_nonneg_of_cone hq ⟨hz₀.1.le, hz₀.2.le⟩]
    have hF'_meas : AEStronglyMeasurable (F' (z₀ μ₀)) (μ v) := by
      have hc : Continuous (fun q : Spacetime4 ↦ Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) :=
        continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply μ₀)))
      exact hc.aestronglyMeasurable.mul (hF_meas (z₀ μ₀))
    have hbd : ∀ᵐ q ∂(μ v), ∀ z ∈ Metric.ball (z₀ μ₀) r,
        ‖F' z q‖ ≤ 1 / (Real.exp 1 * (m / 2)) := by
      filter_upwards [hae] with q hq z hz
      have hdist : ‖z - z₀ μ₀‖ < m / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have hcone_z := (update_imVec4_mem_cone hz₀ μ₀ hdist).2 q hq
      dsimp [F', F]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, Complex.norm_exp]
      have heta : |etaSign μ₀| = 1 := by unfold etaSign; split_ifs <;> norm_num
      have hre : (Complex.I * (minkowskiInner4 q (reVec4 (Function.update z₀ μ₀ z)) : ℂ) -
          (minkowskiInner4 q (imVec4 (Function.update z₀ μ₀ z)) : ℂ)).re =
          -minkowskiInner4 q (imVec4 (Function.update z₀ μ₀ z)) := by simp
      rw [heta, one_mul, hre]
      calc |q μ₀| * Real.exp (-minkowskiInner4 q (imVec4 (Function.update z₀ μ₀ z)))
          ≤ q 0 * Real.exp (-((m / 2) * q 0)) :=
            mul_le_mul (abs_coord_le_zero_of_cone hq μ₀)
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hq.1
        _ ≤ 1 / (Real.exp 1 * (m / 2)) := mul_exp_neg_le (by positivity) hq.1
    have hIntDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (z₀ μ₀) hr)
      (Eventually.of_forall hF_meas) hF_int hF'_meas hbd (integrable_const _)
      (Eventually.of_forall fun q z _ ↦ hderiv_pt q z)).2
    refine hIntDeriv.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (z₀ μ₀) hr] with z hz
    have hdist : ‖z - z₀ μ₀‖ < m / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    exact poincareTubeOp_diag_cone_aux U hU_one hU_mul hU_unit hU_trans_cont hcone _
      (update_imVec4_mem_cone hz₀ μ₀ hdist).1 v
  have hpol : (fun w : ℂ ↦
        let z := Function.update z₀ μ₀ w
        ⟪φ, T_op (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ) =
      fun w : ℂ ↦ (1 / 4 : ℂ) *
        (⟪φ + ψ, T_op (reVec4 (Function.update z₀ μ₀ w))
            (imVec4 (Function.update z₀ μ₀ w)) (φ + ψ)⟫_ℂ -
          ⟪φ - ψ, T_op (reVec4 (Function.update z₀ μ₀ w))
            (imVec4 (Function.update z₀ μ₀ w)) (φ - ψ)⟫_ℂ -
          Complex.I * ⟪φ + Complex.I • ψ, T_op (reVec4 (Function.update z₀ μ₀ w))
            (imVec4 (Function.update z₀ μ₀ w)) (φ + Complex.I • ψ)⟫_ℂ +
          Complex.I * ⟪φ - Complex.I • ψ, T_op (reVec4 (Function.update z₀ μ₀ w))
            (imVec4 (Function.update z₀ μ₀ w)) (φ - Complex.I • ψ)⟫_ℂ) :=
    funext fun w ↦ inner_polarization _ φ ψ
  rw [hpol]
  exact (differentiableAt_const _).mul
    ((((hdiag_holo (φ + ψ)).sub (hdiag_holo (φ - ψ))).sub
      ((differentiableAt_const _).mul (hdiag_holo (φ + Complex.I • ψ)))).add
      ((differentiableAt_const _).mul (hdiag_holo (φ - Complex.I • ψ))))

/-- **Complete Forward-Tube Semigroup, Mass-Gap, Intertwining, and `CP-10` Package
    (`poincareTubeOp_laws_and_cp10`):**
    Proves all six tube properties (`hTube_full_real`, `hTube_full_semigroup`, `hTube_full_lorentz`,
    `hTube_full_massGap`, `hFull_cont`, and `hFull_holo`) from forward-cone and mass-shell support
    of `bochnerMomMeasure`. -/
theorem poincareTubeOp_laws_and_cp10
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Ω : K)
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_one : U 1 = ContinuousLinearMap.id ℂ K)
    (hU_mul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_trans_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    {Δ : ℝ} (hΔ_pos : 0 < Δ)
    (hcone : ∀ v : K,
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (ClosedForwardCone4D)ᶜ = 0)
    (hshell : ∀ v : K, ⟪Ω, v⟫_ℂ = 0 →
      bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont v (PositiveMassShell4D Δ)ᶜ = 0) :
    let T_op := poincareTubeOp U hU_unit hU_trans_cont
    (∀ x : Spacetime4, T_op x 0 = U ⟨x, 1⟩) ∧
    (∀ (x₁ y₁ x₂ y₂ : Spacetime4),
      y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
      T_op (x₁ + x₂) (y₁ + y₂) = (T_op x₁ y₁).comp (T_op x₂ y₂)) ∧
    (∀ (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4),
      (U ⟨0, Λ⟩).comp ((T_op x y).comp (U ⟨0, Λ⁻¹⟩)) =
        T_op (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y)) ∧
    (∀ (ψ : K) (x y : Spacetime4),
      ⟪Ω, ψ⟫_ℂ = 0 → y ∈ ClosedForwardCone4D →
      ‖T_op x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖) ∧
    (∀ (φ ψ : K),
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, T_op p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D)) ∧
    (∀ (φ ψ : K) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, T_op (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
        (z₀ μ₀)) := by
  intro T_op
  let μ := bochnerMomMeasure U hU_one hU_mul hU_unit hU_trans_cont
  have hT := translation_group_from_poincare U hU_one hU_mul hU_unit
  have hadj : ∀ (x y : Spacetime4) (φ ψ : K),
      ⟪φ, T_op x y ψ⟫_ℂ = ⟪T_op (-x) y φ, ψ⟫_ℂ := by
    intro x y φ ψ
    have hint1 := poincareTubeOp_integrable U hU_unit hU_trans_cont x y ψ
    have hint2 := poincareTubeOp_integrable U hU_unit hU_trans_cont (-x) y φ
    dsimp only [T_op]
    rw [poincareTubeOp_apply, poincareTubeOp_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal,
      integral_inner_right_eq hint1 φ, integral_inner_left hint2 ψ]
    congr 1
    have hneg := Measure.integral_comp_mul_left
      (g := fun s : ℝ ↦ ⟪(1 / (1 + s ^ 2) : ℝ) • U ⟨-x + s • y, 1⟩ φ, ψ⟫_ℂ) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
    rw [← hneg]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal]
    congr 1
    · push_cast; ring
    · have hU_adj : ⟪φ, U ⟨x + s • y, 1⟩ ψ⟫_ℂ = ⟪U ⟨-(x + s • y), 1⟩ φ, ψ⟫_ℂ := by
        have h1 := hU_unit ⟨-(x + s • y), 1⟩ φ (U ⟨x + s • y, 1⟩ ψ)
        rw [← ContinuousLinearMap.comp_apply, ← hT.2.1, neg_add_cancel, hT.1] at h1
        exact h1.symm
      rw [hU_adj]
      have heq : -(x + s • y) = -x + (-1 * s) • y := by
        ext ν; simp; ring
      rw [heq]
  refine ⟨?_,
    fun x₁ y₁ x₂ y₂ hy₁ hy₂ ↦
      poincareTubeOp_semigroup_aux U hU_one hU_mul hU_unit hU_trans_cont hcone x₁ y₁ x₂ y₂ hy₁ hy₂,
    ?_, ?_, ?_,
    fun φ ψ z₀ μ₀ hz₀ ↦
      poincareTubeOp_holo_aux U hU_one hU_mul hU_unit hU_trans_cont hcone φ ψ z₀ μ₀ hz₀⟩
  · intro x
    ext v
    dsimp only [T_op]
    rw [poincareTubeOp_apply]
    have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • (0 : Spacetime4), 1⟩ v) =
        fun s : ℝ ↦ (1 + s ^ 2)⁻¹ • U ⟨x, 1⟩ v := by
      funext s; rw [smul_zero, add_zero, one_div]
    rw [e, integral_smul_const, integral_univ_inv_one_add_sq, smul_smul,
      one_div_mul_cancel Real.pi_pos.ne', one_smul]
  · intro Λ x y
    ext ψ
    let v := U ⟨0, Λ⁻¹⟩ ψ
    have hint := poincareTubeOp_integrable U hU_unit hU_trans_cont x y v
    change U ⟨0, Λ⟩ (T_op x y v) = T_op (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y) ψ
    dsimp only [T_op]
    rw [poincareTubeOp_apply, poincareTubeOp_apply, clm_real_smul,
      ← (U ⟨0, Λ⟩).integral_comp_comm hint]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only [v]
    rw [clm_real_smul]
    congr 1
    have hgrp : (⟨0, Λ⟩ : PoincareProper4D) * ⟨x + s • y, 1⟩ * ⟨0, Λ⁻¹⟩ =
        ⟨Matrix.mulVec Λ.mat x + s • Matrix.mulVec Λ.mat y, 1⟩ := by
      apply PoincareProper4D.ext
      · change (0 + Matrix.mulVec Λ.mat (x + s • y)) + Matrix.mulVec (Λ * 1).mat 0 = _
        rw [zero_add, Matrix.mulVec_zero, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul]
      · change Λ * 1 * Λ⁻¹ = 1
        rw [mul_one, mul_inv_cancel]
    have hcomp_eq : U ⟨0, Λ⟩ (U ⟨x + s • y, 1⟩ (U ⟨0, Λ⁻¹⟩ ψ)) =
        U ((⟨0, Λ⟩ : PoincareProper4D) * ⟨x + s • y, 1⟩ * ⟨0, Λ⁻¹⟩) ψ := by
      rw [hU_mul, hU_mul]; rfl
    rw [hcomp_eq, hgrp]
  · intro ψ x y hψ0 hy
    have hy2 : y + y ∈ ClosedForwardCone4D :=
      ⟨add_nonneg hy.1 hy.1, by
        have h := minkowskiInner4_nonneg_of_cone hy hy
        have hy_sq : 0 ≤ minkowskiSq4 y := hy.2
        unfold minkowskiSq4 minkowskiInner4 at *
        simp only [Pi.add_apply]
        nlinarith⟩
    have hsem_pair : T_op (-x) y (T_op x y ψ) = T_op 0 (y + y) ψ := by
      have hsem_op :=
        poincareTubeOp_semigroup_aux U hU_one hU_mul hU_unit hU_trans_cont hcone (-x) y x y hy hy
      rw [← ContinuousLinearMap.comp_apply, ← hsem_op, neg_add_cancel]
    have hnorm_sq : ‖T_op x y ψ‖ ^ 2 =
        ∫ q : Spacetime4, Real.exp (-(2 * minkowskiInner4 q y)) ∂(μ ψ) := by
      have h1 : ‖T_op x y ψ‖ ^ 2 = (⟪T_op x y ψ, T_op x y ψ⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (T_op x y ψ)).symm
      have h2 : ⟪T_op x y ψ, T_op x y ψ⟫_ℂ = ⟪ψ, T_op 0 (y + y) ψ⟫_ℂ := by
        have ha := hadj (-x) y ψ (T_op x y ψ)
        rw [neg_neg, hsem_pair] at ha
        exact ha.symm
      rw [h1, h2, poincareTubeOp_diag_cone_aux U hU_one hU_mul hU_unit hU_trans_cont hcone 0 hy2 ψ]
      have hae : ∀ᵐ q ∂(μ ψ), q ∈ ClosedForwardCone4D := by rw [ae_iff]; exact hcone ψ
      have hint_c : Integrable (fun q : Spacetime4 ↦
          Complex.exp (Complex.I * (minkowskiInner4 q 0 : ℂ) - (minkowskiInner4 q (y + y) : ℂ)))
          (μ ψ) := by
        refine Integrable.of_bound (continuous_tubeExp 0 (y + y)).aestronglyMeasurable 1 ?_
        filter_upwards [hae] with q hq
        have hm0 : minkowskiInner4 q 0 = 0 := by unfold minkowskiInner4; simp
        rw [hm0, Complex.ofReal_zero, mul_zero, zero_sub, ← Complex.ofReal_neg,
          Complex.norm_exp_ofReal, Real.exp_le_one_iff]
        linarith [minkowskiInner4_nonneg_of_cone hq hy2]
      have hre_comm : (∫ q : Spacetime4,
            Complex.exp (Complex.I * (minkowskiInner4 q 0 : ℂ) - (minkowskiInner4 q (y + y) : ℂ))
              ∂(μ ψ)).re =
          ∫ q : Spacetime4,
            (Complex.exp (Complex.I * (minkowskiInner4 q 0 : ℂ) -
              (minkowskiInner4 q (y + y) : ℂ))).re
              ∂(μ ψ) :=
        (Complex.reCLM.integral_comp_comm hint_c).symm
      rw [hre_comm]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      have hm0 : minkowskiInner4 q 0 = 0 := by unfold minkowskiInner4; simp
      dsimp only
      rw [hm0, Complex.ofReal_zero, mul_zero, zero_sub,
        OSPoincareAndTube4D.minkowskiInner4_add_right, ← two_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    have hae_shell : ∀ᵐ q ∂(μ ψ), q ∈ PositiveMassShell4D Δ := by
      rw [ae_iff]; exact hshell ψ hψ0
    have hint_r : Integrable (fun q : Spacetime4 ↦
        Real.exp (-(2 * minkowskiInner4 q y))) (μ ψ) := by
      have hae : ∀ᵐ q ∂(μ ψ), q ∈ ClosedForwardCone4D := by rw [ae_iff]; exact hcone ψ
      refine Integrable.of_bound (by unfold minkowskiInner4; fun_prop) 1 ?_
      filter_upwards [hae] with q hq
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [minkowskiInner4_nonneg_of_cone hq hy]
    have hle_int : (∫ q : Spacetime4, Real.exp (-(2 * minkowskiInner4 q y)) ∂(μ ψ)) ≤
        ∫ _q : Spacetime4, Real.exp (-(2 * (Δ * properTime4D y))) ∂(μ ψ) := by
      refine integral_mono_ae hint_r (integrable_const _) ?_
      filter_upwards [hae_shell] with q hq
      exact Real.exp_le_exp.mpr (by linarith [minkowskiInner4_ge_mul_properTime hΔ_pos.le hq hy])
    rw [integral_const, smul_eq_mul,
      (bochnerMomMeasure_spec U hU_one hU_mul hU_unit hU_trans_cont ψ).2] at hle_int
    have hsq_le : ‖T_op x y ψ‖ ^ 2 ≤ (Real.exp (-Δ * properTime4D y) * ‖ψ‖) ^ 2 := by
      rw [hnorm_sq]
      have e : (Real.exp (-Δ * properTime4D y) * ‖ψ‖) ^ 2 =
          ‖ψ‖ ^ 2 * Real.exp (-(2 * (Δ * properTime4D y))) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm]; congr 2; push_cast; ring
      rwa [e]
    have hrhs0 : 0 ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    nlinarith [sq_nonneg (‖T_op x y ψ‖ - Real.exp (-Δ * properTime4D y) * ‖ψ‖),
      norm_nonneg (T_op x y ψ)]
  · intro φ ψ
    have hsub_cont : ∀ v : K,
        Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
          ⟪v, T_op p.1 p.2.1 v⟫_ℂ) := by
      intro v
      have heq : (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
            ⟪v, T_op p.1 p.2.1 v⟫_ℂ) =
          fun p ↦ ∫ q : Spacetime4,
            Complex.exp (Complex.I * (minkowskiInner4 q p.1 : ℂ) - (minkowskiInner4 q p.2.1 : ℂ))
            ∂(μ v) :=
        funext fun p ↦
          poincareTubeOp_diag_cone_aux U hU_one hU_mul hU_unit hU_trans_cont hcone p.1 p.2.2 v
      rw [heq]
      have hae : ∀ᵐ q ∂(μ v), q ∈ ClosedForwardCone4D := by rw [ae_iff]; exact hcone v
      refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro p
        exact (continuous_tubeExp p.1 p.2.1).aestronglyMeasurable
      · intro p
        filter_upwards [hae] with q hq
        rw [Complex.norm_exp]
        have hre : (Complex.I * (minkowskiInner4 q p.1 : ℂ) - (minkowskiInner4 q p.2.1 : ℂ)).re =
            -minkowskiInner4 q p.2.1 := by simp
        rw [hre, Real.exp_le_one_iff]
        linarith [minkowskiInner4_nonneg_of_cone hq p.2.2]
      · filter_upwards with q
        have hc1 : Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
            minkowskiInner4 q p.1) := by unfold minkowskiInner4; fun_prop
        have hc2 : Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
            minkowskiInner4 q p.2.1) := by
          have hval : Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
              p.2.1) := continuous_subtype_val.comp continuous_snd
          exact (((continuous_const.mul ((continuous_apply 0).comp hval)).sub
            (continuous_const.mul ((continuous_apply 1).comp hval))).sub
            (continuous_const.mul ((continuous_apply 2).comp hval))).sub
            (continuous_const.mul ((continuous_apply 3).comp hval))
        exact Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp hc1)).sub
            (Complex.continuous_ofReal.comp hc2))
    have hpol_sub : Continuous
        (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
          ⟪φ, T_op p.1 p.2.1 ψ⟫_ℂ) := by
      have hpol : (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
            ⟪φ, T_op p.1 p.2.1 ψ⟫_ℂ) =
          fun p ↦ (1 / 4 : ℂ) *
            (⟪φ + ψ, T_op p.1 p.2.1 (φ + ψ)⟫_ℂ -
              ⟪φ - ψ, T_op p.1 p.2.1 (φ - ψ)⟫_ℂ -
              Complex.I * ⟪φ + Complex.I • ψ, T_op p.1 p.2.1 (φ + Complex.I • ψ)⟫_ℂ +
              Complex.I * ⟪φ - Complex.I • ψ, T_op p.1 p.2.1 (φ - Complex.I • ψ)⟫_ℂ) :=
        funext fun p ↦ inner_polarization (T_op p.1 p.2.1) φ ψ
      rw [hpol]
      exact continuous_const.mul
        ((((hsub_cont (φ + ψ)).sub (hsub_cont (φ - ψ))).sub
          (continuous_const.mul (hsub_cont (φ + Complex.I • ψ)))).add
          (continuous_const.mul (hsub_cont (φ - Complex.I • ψ))))
    rw [continuousOn_iff_continuous_domRestrict]
    let toProd : (↑(Set.univ ×ˢ ClosedForwardCone4D) : Type _) →
        Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} :=
      fun p ↦ (p.1.1, ⟨p.1.2, p.2.2⟩)
    have hto_cont : Continuous toProd :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2)
    exact hpol_sub.comp hto_cont

/-- **Intertwining of `poincareTubeOp` Along Any Translation-Equivariant Isometry
    (`poincareTubeOp_intertwines_isometry`):**
    If `iotaCore : H₀ →ₗᵢ[ℂ] K` intertwines `U₀ ⟨a, 1⟩` with `U ⟨a, 1⟩`, then `poincareTubeOp`
    automatically intertwines `iotaCore` across all `x, y : Spacetime4` (`hTube_full_iota`!). -/
theorem poincareTubeOp_intertwines_isometry
    {H₀ K : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U₀ : PoincareProper4D → (H₀ →L[ℂ] H₀))
    (hU₀_unit : ∀ (g : PoincareProper4D) (φ ψ : H₀), ⟪U₀ g φ, U₀ g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU₀_cont : ∀ ψ : H₀, Continuous (fun a : Spacetime4 ↦ U₀ ⟨a, 1⟩ ψ))
    (U : PoincareProper4D → (K →L[ℂ] K))
    (hU_unit : ∀ (g : PoincareProper4D) (φ ψ : K), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hU_cont : ∀ ψ : K, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ))
    (iotaCore : H₀ →ₗᵢ[ℂ] K)
    (h_inter : ∀ (a : Spacetime4) (ψ : H₀), U ⟨a, 1⟩ (iotaCore ψ) = iotaCore (U₀ ⟨a, 1⟩ ψ))
    (x y : Spacetime4) (ψ : H₀) :
    poincareTubeOp U hU_unit hU_cont x y (iotaCore ψ) =
      iotaCore (poincareTubeOp U₀ hU₀_unit hU₀_cont x y ψ) := by
  have hint := poincareTubeOp_integrable U₀ hU₀_unit hU₀_cont x y ψ
  rw [poincareTubeOp_apply, poincareTubeOp_apply]
  change (1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U ⟨x + s • y, 1⟩ (iotaCore ψ) =
    iotaCore.toContinuousLinearMap
      ((1 / Real.pi : ℝ) • ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) • U₀ ⟨x + s • y, 1⟩ ψ)
  rw [clm_real_smul iotaCore.toContinuousLinearMap,
    ← iotaCore.toContinuousLinearMap.integral_comp_comm hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [clm_real_smul iotaCore.toContinuousLinearMap, h_inter]
  rfl

end BochnerPoincareAndTubeCP10

/-!
## Section 3 (`MCG3`): Wick-Conjugated `SO(4, ℂ)` Homomorphism and Unified Tensor Lorentz
Continuation

We construct `wickConjMat : ComplexSO4 →* Matrix (Fin 4) (Fin 4) ℂ` (`g ↦ wickDiag * g.mat *
unwickDiag`)
and prove `global_so13_tensor_tube_covariance`, promoting Euclidean `SO(4, ℝ)` tensor covariance on
any finite index family `[Fintype ι]` to global `SO⁺(1, 3)` forward-tube and boundary-Wightman
covariance. Specializations to `Unit`, `Fin 4 × Fin 4`, and `(Fin 4)^4` yield
`hPseudoscalar_lorentz`,
`hStress1_lorentz`, and `hCurvQuad1_lorentz`.
-/

section ComplexSO4TensorCovariance

/-- Single-index Euclidean-to-Minkowski Wick factor (`-i` at `μ = 0`, `1` at `μ = 1, 2, 3`),
    matching `unwickDiag μ μ` and factoring `tagWickPhase` on `.stress2pp` and `.curvQuad`. -/
def indexWickFactor (μ : Fin 4) : ℂ :=
  if μ = 0 then -Complex.I else 1

private lemma unwickDiag_diag_eq (μ : Fin 4) : unwickDiag μ μ = indexWickFactor μ := by
  fin_cases μ <;> simp [unwickDiag, indexWickFactor]

private lemma wickDiag_mul_indexWickFactor (μ : Fin 4) :
    wickDiag μ μ * indexWickFactor μ = 1 := by
  fin_cases μ <;> simp [wickDiag, indexWickFactor]

/-- **Wick-Conjugated `SO(4, ℂ)` Matrix Homomorphism (`wickConjMat`):**
    Maps `g ∈ ComplexSO4` to `wickDiag * g.mat * unwickDiag`, evaluating identically to `Λ.mat`
    on `embedLorentzWick Λ` (`Λ ∈ SO⁺(1, 3)`) and intertwining `indexWickFactor` on `embedSO4Real
    R`. -/
def wickConjMat : ComplexSO4 →* Matrix (Fin 4) (Fin 4) ℂ where
  toFun g := wickDiag * g.mat * unwickDiag
  map_one' := by
    change wickDiag * 1 * unwickDiag = 1
    rw [Matrix.mul_one, wickDiag_mul_unwickDiag]
  map_mul' g₁ g₂ := by
    change wickDiag * (g₁.mat * g₂.mat) * unwickDiag =
      (wickDiag * g₁.mat * unwickDiag) * (wickDiag * g₂.mat * unwickDiag)
    calc wickDiag * (g₁.mat * g₂.mat) * unwickDiag
        = wickDiag * g₁.mat * 1 * g₂.mat * unwickDiag := by simp [Matrix.mul_assoc]
      _ = wickDiag * g₁.mat * (unwickDiag * wickDiag) * g₂.mat * unwickDiag := by
          rw [unwickDiag_mul_wickDiag]
      _ = (wickDiag * g₁.mat * unwickDiag) * (wickDiag * g₂.mat * unwickDiag) := by
          simp [Matrix.mul_assoc]

theorem wickConjMat_embedLorentzWick (Λ : ProperOrthochronousLorentz4) (α μ : Fin 4) :
    wickConjMat (embedLorentzWick Λ) α μ = (Λ.mat α μ : ℂ) := by
  have hm : wickConjMat (embedLorentzWick Λ) = (RingHom.mapMatrix Complex.ofRealHom) Λ.mat := by
    change wickDiag * (unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ.mat * wickDiag) *
      unwickDiag = _
    calc wickDiag * (unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ.mat * wickDiag) *
            unwickDiag
        = (wickDiag * unwickDiag) * (RingHom.mapMatrix Complex.ofRealHom) Λ.mat *
            (wickDiag * unwickDiag) := by simp [Matrix.mul_assoc]
      _ = (RingHom.mapMatrix Complex.ofRealHom) Λ.mat := by
          rw [wickDiag_mul_unwickDiag]; simp
  exact congrFun (congrFun hm α) μ

theorem wickConjMat_embedSO4Real_mul_wickFactor
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (α μ : Fin 4) :
    wickConjMat (embedSO4Real R) α μ * indexWickFactor α =
      indexWickFactor μ * (R.1 α μ : ℂ) := by
  change (wickDiag * (RingHom.mapMatrix Complex.ofRealHom) R.1 * unwickDiag) α μ *
    indexWickFactor α = _
  have hentry : (wickDiag * (RingHom.mapMatrix Complex.ofRealHom) R.1 * unwickDiag) α μ =
      wickDiag α α * (R.1 α μ : ℂ) * unwickDiag μ μ := by
    fin_cases α <;> fin_cases μ <;>
      simp [wickDiag, unwickDiag, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hentry, unwickDiag_diag_eq μ]
  calc (wickDiag α α * (R.1 α μ : ℂ) * indexWickFactor μ) * indexWickFactor α
      = (wickDiag α α * indexWickFactor α) * (indexWickFactor μ * (R.1 α μ : ℂ)) := by ring
    _ = indexWickFactor μ * (R.1 α μ : ℂ) := by
        rw [wickDiag_mul_indexWickFactor α, one_mul]

lemma differentiable_wickConjMat_rot01 (α μ : Fin 4) :
    Differentiable ℂ (fun z : ℂ ↦ wickConjMat (complexSO4Rot01 (Complex.I * z)) α μ) := by
  change Differentiable ℂ
    (fun z : ℂ ↦ (wickDiag * complexSO4Rot01Mat (Complex.I * z) * unwickDiag) α μ)
  fin_cases α <;> fin_cases μ <;>
    simp only [wickDiag, unwickDiag, complexSO4Rot01Mat, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_three, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
    fun_prop

private lemma so4_inv_val_eq_transpose (G : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    (G⁻¹).1 = G.1.transpose := by
  have hmul : (G⁻¹).1 * G.1 = 1 := Subtype.ext_iff.mp (inv_mul_cancel G)
  have ho : G.1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := G.2.1
  rw [Matrix.mem_orthogonalGroup_iff] at ho
  exact left_inv_eq_right_inv hmul ho

/-- **Unified `SO(4, ℂ)` Tensor Analytic Continuation (`global_so13_tensor_tube_covariance`):**
    For any finite tensor-index type `ι` and representation `M : ComplexSO4 →* Matrix ι ι ℂ` that is
    holomorphic along `z ↦ complexSO4Rot01 (I * z)`, Euclidean `SO(4, ℝ)` tensor covariance on
    time-ordered Wick configurations analytically continues across `ForwardTubeSet m` to global
    `SO⁺(1, 3)` tensor covariance for all `Λ : ProperOrthochronousLorentz4`! -/
theorem global_so13_tensor_tube_covariance {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (T : ι → (Fin m → Fin 4 → ℂ) → ℂ)
    (M : ComplexSO4 →* Matrix ι ι ℂ)
    (hT_holo : ∀ a : ι, DifferentiableOn ℂ (T a) (ForwardTubeSet m))
    (hM_holo : ∀ a b : ι, Differentiable ℂ (fun z : ℂ ↦ M (complexSO4Rot01 (Complex.I * z)) b a))
    (hT_wick_so4 : ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      ∀ a : ι, T a (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        ∑ b : ι, M (embedSO4Real R) b a * T b (wickDiff m x)) :
    ∀ (Λ : ProperOrthochronousLorentz4) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m →
      ∀ a : ι, T a (lorentzTubeAct m Λ⁻¹ ζ) =
        ∑ b : ι, M (embedLorentzWick Λ) b a * T b ζ := by
  have hcoord_diff : ∀ {F : (Fin m → Fin 4 → ℂ) → ℂ},
      DifferentiableOn ℂ F (ForwardTubeSet m) →
      ∀ (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
        ζ₀ ∈ ForwardTubeSet m →
        DifferentiableAt ℂ
          (fun z : ℂ ↦ F (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z))) (ζ₀ j₀ μ₀) :=
    fun hF j₀ μ₀ ζ₀ hζ₀ ↦ tubeFn_coord_differentiableAt_of_differentiableOn hF j₀ μ₀ ζ₀ hζ₀
  have hdiff_act : ∀ (Λ : ProperOrthochronousLorentz4) (a : ι),
      DifferentiableOn ℂ
        (fun ζ ↦ T a (lorentzTubeAct m Λ⁻¹ ζ) -
          ∑ b : ι, M (embedLorentzWick Λ) b a * T b ζ)
        (ForwardTubeSet m) := by
    intro Λ a
    have hlin : Differentiable ℂ (lorentzTubeAct m Λ⁻¹) := by unfold lorentzTubeAct; fun_prop
    refine ((hT_holo a).comp hlin.differentiableOn
      (fun ζ hζ ↦ lorentzTubeAct_mem_forwardTubeSet m Λ⁻¹ hζ)).sub ?_
    have hsum_d : DifferentiableOn ℂ
        (∑ b ∈ (Finset.univ : Finset ι), fun ζ ↦ M (embedLorentzWick Λ) b a * T b ζ)
        (ForwardTubeSet m) :=
      DifferentiableOn.sum fun b _ ↦ (hT_holo b).const_mul _
    exact hsum_d.congr (fun _ _ ↦ by simp [Finset.sum_apply])
  -- Step 1: Spatial `SO(3)` covariance via `so4BlockSO3 R ∈ SO(4, ℝ)`
  have hSO3 : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m →
      ∀ a : ι, T a (lorentzTubeAct m (blockSO3Lorentz R)⁻¹ ζ) =
        ∑ b : ι, M (embedLorentzWick (blockSO3Lorentz R)) b a * T b ζ := by
    intro R ζ hζ a
    suffices h0 : (fun w ↦ T a (lorentzTubeAct m (blockSO3Lorentz R)⁻¹ w) -
        ∑ b : ι, M (embedLorentzWick (blockSO3Lorentz R)) b a * T b w) ζ = 0 from
      sub_eq_zero.mp h0
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (hcoord_diff (hdiff_act (blockSO3Lorentz R) a)) ?_ ζ hζ
    intro τ y hτ
    let x := cumSpacetime m τ y
    have hx_pos : ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro j
      have hd := cumSpacetime_diff m τ y j 0
      simp only [↓reduceIte] at hd; dsimp [x]; linarith [hτ j, hd]
    have hso4_inv : (⟨(so4BlockSO3 R)⁻¹.1, (so4BlockSO3 R)⁻¹.2.1⟩ : Matrix.orthogonalGroup (Fin 4)
        ℝ) =
        blockSO3Orthogonal R⁻¹ := by
      apply Subtype.ext
      have hRinv : R⁻¹.1 = R.1.transpose := by
        have hmul : R⁻¹.1 * R.1 = 1 := Subtype.ext_iff.mp (inv_mul_cancel R)
        have ho : R.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := R.2.1
        rw [Matrix.mem_orthogonalGroup_iff] at ho
        exact left_inv_eq_right_inv hmul ho
      have hso4 : (so4BlockSO3 R)⁻¹.1 = (blockSO3Mat R.1).transpose :=
        so4_inv_val_eq_transpose (so4BlockSO3 R)
      rw [hso4, blockSO3Mat_transpose, ← hRinv]
      rfl
    have hRx_pos : ∀ j : Fin m,
        0 < (o4EquivN (m + 1) ⟨(so4BlockSO3 R)⁻¹.1, (so4BlockSO3 R)⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (m + 1) ⟨(so4BlockSO3 R)⁻¹.1, (so4BlockSO3 R)⁻¹.2.1⟩ x) j.castSucc 0 := by
      rw [hso4_inv]
      intro j
      change 0 < Matrix.mulVec (blockSO3Mat R⁻¹.1) (x j.succ) 0 -
        Matrix.mulVec (blockSO3Mat R⁻¹.1) (x j.castSucc) 0
      rw [blockSO3Mat_mulVec_zero, blockSO3Mat_mulVec_zero]
      exact hx_pos j
    have heq := hT_wick_so4 (so4BlockSO3 R) x hx_pos hRx_pos a
    rw [hso4_inv, wickDiff_o4EquivN_blockSO3] at heq
    have hl_inv : (blockSO3Lorentz R)⁻¹ = blockSO3Lorentz R⁻¹ :=
      (eq_inv_of_mul_eq_one_left
        (by rw [← blockSO3Lorentz_mul, inv_mul_cancel, blockSO3Lorentz_one])).symm
    rw [← embedLorentzWick_boost01_eq 0 0 R |>.2.2]
    rw [hl_inv, ← wickDiff_cumSpacetime m τ y]
    exact sub_eq_zero.mpr heq
  -- Step 2: Boost `boost01 χ` covariance via analytic continuation along `complexSO4Rot01 (I * z)`!
  have hBoost : ∀ (χ : ℝ) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m →
      ∀ a : ι, T a (lorentzTubeAct m (boost01 χ)⁻¹ ζ) =
        ∑ b : ι, M (embedLorentzWick (boost01 χ)) b a * T b ζ := by
    intro χ ζ hζ a
    have hb_inv : (boost01 χ)⁻¹ = boost01 (-χ) :=
      (eq_inv_of_mul_eq_one_left (by
        rw [← boost01_add, neg_add_cancel]
        exact lorentz_ext_mat boost01Mat_zero)).symm
    suffices h0 : (fun w ↦ T a (lorentzTubeAct m (boost01 χ)⁻¹ w) -
        ∑ b : ι, M (embedLorentzWick (boost01 χ)) b a * T b w) ζ = 0 from
      sub_eq_zero.mp h0
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (hcoord_diff (hdiff_act (boost01 χ) a)) ?_ ζ hζ
    intro τ y hτ
    let x := cumSpacetime m τ y
    let ζ_w := fun j : Fin m ↦ wickVec4 (τ j) (y j)
    have hζ_eq : wickDiff m x = ζ_w := wickDiff_cumSpacetime m τ y
    let M₁ : ℝ := 1 + ∑ j : Fin m, |y j 1|
    have hM₁_pos : 0 < M₁ := by
      have hsum : 0 ≤ ∑ j : Fin m, |y j 1| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let τ_min : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.univ.image τ))
      (Finset.insert_nonempty 1 (Finset.univ.image τ)) id
    have hτ_min_pos : 0 < τ_min := by
      dsimp [τ_min]; rw [Finset.lt_inf'_iff]; intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact one_pos
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'; exact hτ j
    have hτ_le : ∀ j : Fin m, τ_min ≤ τ j := fun j ↦
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_univ j)))
    let δ : ℝ := min 1 (τ_min / (4 * M₁))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hτ_min_pos (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_bound : δ * M₁ ≤ τ_min / 4 := by
      have hle : δ ≤ τ_min / (4 * M₁) := min_le_right _ _
      calc δ * M₁ ≤ (τ_min / (4 * M₁)) * M₁ := mul_le_mul_of_nonneg_right hle hM₁_pos.le
        _ = τ_min / 4 := by field_simp [hM₁_pos.ne']
    have hstrip_ineq : ∀ {v : ℝ}, |v| < δ → ∀ j : Fin m,
        0 < τ j * Real.cos v + y j 1 * Real.sin v := by
      intro v hv j
      have hv_le1 : |v| ≤ 1 := hv.le.trans hδ_le1
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos v := by
        have h1 : 1 - v ^ 2 / 2 ≤ Real.cos v := Real.one_sub_sq_div_two_le_cos
        have hv2 : v ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
        linarith
      have hsin_le : |Real.sin v| ≤ δ := (Real.abs_sin_le_abs).trans hv.le
      have hy_le : |y j 1| ≤ M₁ := by
        have h1 : |y j 1| ≤ ∑ k : Fin m, |y k 1| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k 1)) (Finset.mem_univ j)
        dsimp [M₁]; linarith
      have hprod_abs : |y j 1 * Real.sin v| ≤ τ_min / 4 := by
        rw [abs_mul]
        calc |y j 1| * |Real.sin v| ≤ M₁ * δ := mul_le_mul hy_le hsin_le (abs_nonneg _) hM₁_pos.le
          _ = δ * M₁ := mul_comm _ _
          _ ≤ τ_min / 4 := hδ_bound
      have hneg_le : -(τ_min / 4) ≤ y j 1 * Real.sin v := (abs_le.mp hprod_abs).1
      nlinarith [hτ_le j, hτ j]
    let S : Set ℂ := {z : ℂ | |z.im| < δ}
    have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im)
        continuous_const
    have hS_conv : Convex ℝ S := by
      intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum
      change |z₁.im| < δ at hz₁; change |z₂.im| < δ at hz₂
      change |(c₁ • z₁ + c₂ • z₂).im| < δ
      calc |(c₁ • z₁ + c₂ • z₂).im| = |c₁ * z₁.im + c₂ * z₂.im| := by simp
        _ ≤ c₁ * |z₁.im| + c₂ * |z₂.im| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
        _ < c₁ * δ + c₂ * δ := by
            rcases hc₁.eq_or_lt with rfl | hc₁_pos
            · simp only [zero_add] at hsum; subst hsum; linarith
            · nlinarith
        _ = δ := by rw [← add_mul, hsum, one_mul]
    -- Holomorphic function `f_so4 z = T a (complexBoost01Act m (-z) ζ_w) - ∑_b M(complexSO4Rot01 (I
    -- * z)) b a * T b ζ_w`!
    let f_so4 : ℂ → ℂ := fun z ↦
      T a (complexBoost01Act m (-z) ζ_w) -
        ∑ b : ι, M (complexSO4Rot01 (Complex.I * z)) b a * T b ζ_w
    have hmem_negS : ∀ z ∈ S, complexBoost01Act m (-z) ζ_w ∈ ForwardTubeSet m := by
      intro z hz j
      have hnz : |(-z).im| < δ := by simpa [S] using hz
      have h1 := imVec4_complexBoost01Act_wickVec4 (z := -z) (τ := τ j) (y :=
          y j) (hstrip_ineq hnz j)
      have heq_j : complexBoost01Act m (-z) ζ_w j =
          complexBoost01Act 1 (-z) (fun _ ↦ wickVec4 (τ j) (y j)) 0 := by
        ext μ; fin_cases μ <;> rfl
      rwa [heq_j]
    have hf_diff : DifferentiableOn ℂ f_so4 S := by
      refine ((hT_holo a).comp
        ((differentiable_complexBoost01Act m ζ_w).comp differentiable_neg).differentiableOn
        hmem_negS).sub ?_
      have hsum_d : DifferentiableOn ℂ
          (∑ b ∈ (Finset.univ : Finset ι), fun z ↦ M (complexSO4Rot01 (Complex.I * z)) b a
              * T b ζ_w)
          S :=
        DifferentiableOn.sum fun b _ ↦ ((hM_holo a b).mul_const (T b ζ_w)).differentiableOn
      exact hsum_d.congr (fun _ _ ↦ by simp [Finset.sum_apply])
    -- Sequence `z_seq k = I * θ_seq k` (`θ_seq k = δ / (k + 2) → 0⁺`):
    -- Then `I * z_seq k = -θ_seq k` (`complexSO4Rot01 (-θ)` = `embedSO4Real (so4Rot01 (-θ))`)
    -- AND `-z_seq k = -I * θ_seq k` (`complexBoost01Act m (-I * θ) (wickDiff m x) = wickDiff m
    -- (o4EquivN (rot01Angle θ) x)`)!
    let θ_seq : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 2)
    let z_seq : ℕ → ℂ := fun k ↦ Complex.I * (θ_seq k : ℂ)
    have hz_tend : Tendsto z_seq atTop (𝓝 (0 : ℂ)) := by
      have hθ : Tendsto θ_seq atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h2 := h1.const_mul δ
        rw [mul_zero] at h2
        refine h2.congr fun k ↦ ?_
        dsimp [θ_seq, Function.comp]; push_cast; ring
      have h3 := ((Complex.continuous_ofReal.tendsto 0).comp hθ).const_mul Complex.I
      simpa [z_seq] using h3
    have hθ_pos : ∀ k : ℕ, 0 < θ_seq k ∧ θ_seq k < δ := fun k ↦ by
      refine ⟨div_pos hδ_pos (by positivity), ?_⟩
      dsimp [θ_seq]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, hδ_pos]
    have hz_ne : ∀ k : ℕ, z_seq k ≠ 0 := by
      intro k h0
      have him := congrArg Complex.im h0
      simp only [z_seq, Complex.mul_im, Complex.I_re, Complex.ofReal_im, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add, Complex.zero_im] at him
      exact (hθ_pos k).1.ne' him
    have hx_pos : ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro j
      have hd := cumSpacetime_diff m τ y j 0
      simp only [↓reduceIte] at hd; dsimp [x]; linarith [hτ j, hd]
    have hf_vanish : ∀ k : ℕ, f_so4 (z_seq k) = 0 := by
      intro k
      dsimp only [f_so4, z_seq]
      have hneg_z : -(Complex.I * (θ_seq k : ℂ)) = -Complex.I * (θ_seq k : ℂ) := by ring
      have hIz : Complex.I * (Complex.I * (θ_seq k : ℂ)) = ((-θ_seq k : ℝ) : ℂ) := by
        push_cast; linear_combination (θ_seq k : ℂ) * Complex.I_sq
      rw [hneg_z, hIz, ← hζ_eq, complexBoost01Act_neg_mul_I_wickDiff,
        ← (embedLorentzWick_boost01_eq (-θ_seq k) 0 1).1]
      -- Identify `⟨(so4Rot01 (-θ_seq k))⁻¹.1, ...⟩` with `rot01Angle (θ_seq k)`!
      have hrot_inv : (⟨(so4Rot01 (-θ_seq k))⁻¹.1, (so4Rot01 (-θ_seq k))⁻¹.2.1⟩ :
          Matrix.orthogonalGroup (Fin 4) ℝ) = rot01Angle (θ_seq k) := by
        apply Subtype.ext
        change (so4Rot01 (-θ_seq k))⁻¹.1 = (rot01Angle (θ_seq k)).1
        rw [so4_inv_val_eq_transpose (so4Rot01 (-θ_seq k))]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [so4Rot01, rot01Angle, rot01Orthogonal, rot01Matrix, Matrix.transpose_apply,
            Real.cos_neg, Real.sin_neg]
      have hrot_pos : ∀ j : Fin m,
          0 < (o4EquivN (m + 1) (rot01Angle (θ_seq k)) x) j.succ 0 -
              (o4EquivN (m + 1) (rot01Angle (θ_seq k)) x) j.castSucc 0 := by
        intro j
        rw [o4EquivN_rot01Angle_apply, o4EquivN_rot01Angle_apply]
        simp only [Matrix.cons_val_zero]
        have hd0 := cumSpacetime_diff m τ y j 0
        have hd1 := cumSpacetime_diff m τ y j 1
        simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 0)] at hd0 hd1
        have hstep := hstrip_ineq (by rw [abs_neg,
            abs_of_pos (hθ_pos k).1]; exact (hθ_pos k).2 : |-(θ_seq k)| < δ) j
        rw [Real.cos_neg, Real.sin_neg] at hstep
        have hlin : Real.cos (θ_seq k) * x j.succ 0 - Real.sin (θ_seq k) * x j.succ 1 -
            (Real.cos (θ_seq k) * x j.castSucc 0 - Real.sin (θ_seq k) * x j.castSucc 1) =
            Real.cos (θ_seq k) * (x j.succ 0 - x j.castSucc 0) -
              Real.sin (θ_seq k) * (x j.succ 1 - x j.castSucc 1) := by ring
        rw [hlin]; dsimp [x]; rw [hd0, hd1]; linarith
      have hso4 := hT_wick_so4 (so4Rot01 (-θ_seq k)) x hx_pos (by rwa [hrot_inv]) a
      rw [hrot_inv] at hso4
      exact sub_eq_zero.mpr hso4
    have h0_mem : (0 : ℂ) ∈ S := by change |(0 : ℂ).im| < δ; simpa using hδ_pos
    have hchi_mem : (χ : ℂ) ∈ S := by change |(χ : ℂ).im| < δ; simpa using hδ_pos
    have hzero := eqOn_zero_of_differentiableOn_convex hS_open hS_conv hf_diff h0_mem
      hz_tend hz_ne hf_vanish (χ : ℂ) hchi_mem
    dsimp only [f_so4] at hzero
    have hneg_chi : -((χ : ℝ) : ℂ) = ((-χ : ℝ) : ℂ) := by push_cast; rfl
    rw [hneg_chi, complexBoost01Act_ofReal, ← hb_inv,
      ← (embedLorentzWick_boost01_eq 0 χ 1).2.1] at hzero
    exact hzero
  -- Step 3: Global `SO⁺(1, 3)` tensor covariance via Cartan `K A K` decomposition!
  -- First prove composition lemma: if `Λ₁` and `Λ₂` satisfy the covariance law on `ForwardTubeSet
  -- m`, so does `Λ₁ * Λ₂`!
  have hcomp_law : ∀ {Λ₁ Λ₂ : ProperOrthochronousLorentz4},
      (∀ ζ ∈ ForwardTubeSet m, ∀ a : ι,
        T a (lorentzTubeAct m Λ₁⁻¹ ζ) = ∑ b : ι, M (embedLorentzWick Λ₁) b a * T b ζ) →
      (∀ ζ ∈ ForwardTubeSet m, ∀ a : ι,
        T a (lorentzTubeAct m Λ₂⁻¹ ζ) = ∑ b : ι, M (embedLorentzWick Λ₂) b a * T b ζ) →
      ∀ ζ ∈ ForwardTubeSet m, ∀ a : ι,
        T a (lorentzTubeAct m (Λ₁ * Λ₂)⁻¹ ζ) =
          ∑ b : ι, M (embedLorentzWick (Λ₁ * Λ₂)) b a * T b ζ := by
    intro Λ₁ Λ₂ h₁ h₂ ζ hζ a
    rw [_root_.mul_inv_rev, lorentzTubeAct_mul]
    have hζ₁ : lorentzTubeAct m Λ₁⁻¹ ζ ∈ ForwardTubeSet m :=
      lorentzTubeAct_mem_forwardTubeSet m Λ₁⁻¹ hζ
    rw [h₂ _ hζ₁ a]
    have hexp : (∑ c : ι, M (embedLorentzWick Λ₂) c a * T c (lorentzTubeAct m Λ₁⁻¹ ζ)) =
        ∑ c : ι, ∑ b : ι, (M (embedLorentzWick Λ₁) b c * M (embedLorentzWick Λ₂) c a) * T b ζ := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [h₁ ζ hζ c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, ← Matrix.mul_apply, ← map_mul, ← map_mul]
  intro Λ ζ hζ a
  obtain ⟨R₁, R₂, χ, _, _, hKAK⟩ := properOrthochronousLorentz4_eq_so3_boost01_so3 Λ
  rw [hKAK]
  exact hcomp_law (hcomp_law (hSO3 R₁) (hBoost χ)) (hSO3 R₂) ζ hζ a

/-- **Boundary Wightman Tensor Covariance From Forward-Tube Tensor Covariance
    (`boundaryDist_tensor_lorentz_of_tube`):**
    Transfers `global_so13_tensor_tube_covariance` directly to `tubeBoundaryWightman` via the
    Lorentz change of variables `y = Λ x` and cone-direction independence (`Λ η₀ ∈
    ForwardCone4D`). -/
theorem boundaryDist_tensor_lorentz_of_tube {ι : Type*} [Fintype ι] {m : ℕ}
    (T : ι → (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : ∀ a : ι, DifferentiableOn ℂ (T a) (ForwardTubeSet m))
    (hT_poly : ∀ a : ι, HasTubePolyBound m (T a))
    (C_mat : ProperOrthochronousLorentz4 → ι → ι → ℂ)
    (hT_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m →
      ∀ a : ι, T a (lorentzTubeAct m Λ⁻¹ ζ) = ∑ b : ι, C_mat Λ b a * T b ζ)
    (η₀ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D)
    (Λ : ProperOrthochronousLorentz4) (a : ι)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    tubeBoundaryWightman (T a) (hT_holo a) (hT_poly a) η₀ hη₀ (schwartzLorentzN (m + 1) Λ F) =
      ∑ b : ι, C_mat Λ b a * tubeBoundaryWightman (T b) (hT_holo b) (hT_poly b) η₀ hη₀ F := by
  let η₁ : Spacetime4 := Matrix.mulVec Λ.mat η₀
  have hη₁ : η₁ ∈ ForwardCone4D := mem_forwardCone4D_mulVec Λ hη₀
  -- LHS converges along `η₀` to `W_a (schwartzLorentzN Λ F)`
  have hLHS := tendsto_tubePairing_boundary (T a) (hT_holo a) (hT_poly a) η₀ hη₀
    (schwartzLorentzN (m + 1) Λ F)
  -- Each term on RHS converges along `η₁ = Λ η₀` to `W_b F`!
  have hRHS_each : ∀ b : ι,
      Tendsto (fun ε : ℝ ↦ C_mat Λ b a * tubePairing m (T b) η₁ ε F)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (C_mat Λ b a * tubeBoundaryWightman (T b) (hT_holo b) (hT_poly b) η₀ hη₀ F)) :=
    fun b ↦ (tubeBoundaryWightman_boundary_all (T b) (hT_holo b) (hT_poly b) η₀ hη₀ η₁ hη₁
        F).const_mul _
  have hRHS := tendsto_finsetSum (Finset.univ : Finset ι) fun b _ ↦ hRHS_each b
  -- For every `ε > 0`, change variables `x = lorentzEquivN (m + 1) Λ⁻¹ y`!
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      tubePairing m (T a) η₀ ε (schwartzLorentzN (m + 1) Λ F) =
        ∑ b : ι, C_mat Λ b a * tubePairing m (T b) η₁ ε F := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    unfold tubePairing
    have hmp := Aperanton.ClaySpecTrivialCore4D.measurePreserving_lorentzEquivN (m + 1) Λ⁻¹
    rw [← MeasurePreserving.integral_comp'
      (f := (lorentzEquivN (m + 1) Λ⁻¹).toHomeomorph.toMeasurableEquiv) hmp]
    have hpt : ∀ y : SpacetimeN (m + 1),
        (schwartzLorentzN (m + 1) Λ F) (lorentzEquivN (m + 1) Λ⁻¹ y) *
          T a (minkowskiTubeDiff m η₀ ε (lorentzEquivN (m + 1) Λ⁻¹ y)) =
        ∑ b : ι, C_mat Λ b a * (F y * T b (minkowskiTubeDiff m η₁ ε y)) := by
      intro y
      have hF_eq : (schwartzLorentzN (m + 1) Λ F) (lorentzEquivN (m + 1) Λ⁻¹ y) = F y := by
        change F (lorentzEquivN (m + 1) Λ (lorentzEquivN (m + 1) Λ⁻¹ y)) = F y
        congr 1; ext k μ
        change Matrix.mulVec Λ.mat (Matrix.mulVec Λ⁻¹.mat (y k)) μ = y k μ
        rw [Matrix.mulVec_mulVec]
        change Matrix.mulVec (Λ.mat * Λ.invMat) (y k) μ = y k μ
        rw [Λ.hmul_inv, Matrix.one_mulVec]
      have hdiff_eq : minkowskiTubeDiff m η₀ ε (lorentzEquivN (m + 1) Λ⁻¹ y) =
          lorentzTubeAct m Λ⁻¹ (minkowskiTubeDiff m η₁ ε y) := by
        have hη_inv : Matrix.mulVec Λ⁻¹.mat η₁ = η₀ := by
          dsimp [η₁]
          rw [Matrix.mulVec_mulVec]
          change Matrix.mulVec (Λ.invMat * Λ.mat) η₀ = η₀
          rw [Λ.hinv_mul, Matrix.one_mulVec]
        ext j μ
        have hl_app : ∀ k : Fin (m + 1),
            lorentzEquivN (m + 1) Λ⁻¹ y k = Matrix.mulVec Λ⁻¹.mat (y k) := fun _ ↦ rfl
        unfold minkowskiTubeDiff lorentzTubeAct
        rw [hl_app, hl_app, ← hη_inv]
        simp only [Matrix.mulVec, dotProduct]
        push_cast
        rw [← mul_assoc Complex.I, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ ↦ by ring
      have hmem_tube : minkowskiTubeDiff m η₁ ε y ∈ ForwardTubeSet m :=
        fun j ↦ imVec4_minkowskiTubeDiff hη₁ hε y j
      rw [hF_eq, hdiff_eq, hT_lorentz Λ _ hmem_tube a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ hpt y)) ?_
    have hint_each : ∀ b : ι,
        Integrable (fun y : SpacetimeN (m + 1) ↦ C_mat Λ b a * (F y
            * T b (minkowskiTubeDiff m η₁ ε y)))
          volume := by
      intro b
      exact (integrable_tubePairing (hT_holo b).continuousOn (hT_poly b) hη₁ hε F).const_mul
        (C_mat Λ b a)
    rw [integral_finsetSum Finset.univ (fun b _ ↦ hint_each b)]
    refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

end ComplexSO4TensorCovariance

/-!
## Section 4 (`MCG4`): Unitary Multi-Channel Translation & Poincaré Representations and
Multi-Channel Slab-Ordered `OSData`

1. We prove continuity of diagonal Schwartz translation `a ↦ schwartzShiftN n a F` in every Schwartz
   seminorm (`continuous_schwartzShiftN`) and construct the strongly continuous unitary spacetime
   translation group `mcGNSTrans` on `mcGNSHilbert W_mix hpos` from translation invariance of
   `W_mix`
   alone, together with its full `PoincareProper4D` extension `mcGNSPoincare` under any compatible
   Borchers-algebra Lorentz representation `L_alg`.
2. We construct the multi-channel positive-time slab generator space `MCPChain ι` and
Osterwalder–Schrader
   datum `mcOSData : OSData (MCPChain ι →₀ ℝ)` for any reflection-positive multi-channel
   off-diagonal
   Schwinger family `S_mix`, establishing time-zero continuity `mcOS_hcont`, Hilbert separability
   `separableSpace_mcOSHilbertC` for countable `ι`, and canonical scalar-sector isometric embedding
   `mcOS_scalar_isometry` intertwining `osVacuumC` and `osRealTime`.
-/

section MultiChannelPoincareAndOSData

private lemma schwartzStarRevProd_shift (r s : ℕ) (a : Spacetime4)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzStarRevProd r s (schwartzShiftN r a F) (schwartzShiftN s a G) =
      schwartzShiftN (r + s) a (schwartzStarRevProd r s F G) := by
  have h1 := schwartzStarRevProd_poincare r s ⟨a, 1⟩ F G
  have hp : ∀ k : ℕ, ∀ H : SchwartzMap (SpacetimeN k) ℂ,
      schwartzPoincareN k ⟨a, 1⟩ H = schwartzShiftN k a H := fun k H ↦ by
    ext x
    change H (lorentzEquivN k (1 : ProperOrthochronousLorentz4)⁻¹ (fun i ↦ x i - a)) =
      H (x - fun _ ↦ a)
    congr 1; ext i μ
    change Matrix.mulVec (1 : ProperOrthochronousLorentz4)⁻¹.mat (x i - a) μ = x i μ - a μ
    have hinv1 : (1 : ProperOrthochronousLorentz4)⁻¹.mat = 1 := by
      have hm := (1 : ProperOrthochronousLorentz4).hinv_mul
      change (1 : ProperOrthochronousLorentz4)⁻¹.mat * 1 = 1 at hm
      rwa [Matrix.mul_one] at hm
    rw [hinv1, Matrix.one_mulVec]; rfl
  rwa [hp, hp, hp] at h1

private lemma schwartz_iteratedFDeriv_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SchwartzMap E ℂ) (a : E) :
    ∀ (m : ℕ) (x : E),
      iteratedFDeriv ℝ m (fun y : E ↦ F (y - a)) x = iteratedFDeriv ℝ m F (x - a)
  | 0, x => by
    ext vs
    simp [iteratedFDeriv_zero_apply]
  | m + 1, x => by
    have ih_fn : iteratedFDeriv ℝ m (fun y : E ↦ F (y - a)) =
        fun y : E ↦ iteratedFDeriv ℝ m F (y - a) :=
      funext fun y ↦ schwartz_iteratedFDeriv_sub_const F a m y
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m F) (x - a) :=
      (F.smooth'.differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))) (x - a)
    have hfd : fderiv ℝ (fun y : E ↦ iteratedFDeriv ℝ m F (y - a)) x =
        fderiv ℝ (iteratedFDeriv ℝ m F) (x - a) := by
      have hc := hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc.fderiv
    ext vs
    rw [iteratedFDeriv_succ_apply_left, ih_fn, hfd, ← iteratedFDeriv_succ_apply_left]

/-- **Continuity of Diagonal Spacetime Translation in Schwartz Space
    (`continuous_schwartzShiftN`):**
    For every `n : ℕ` and `F : SchwartzMap (SpacetimeN n) ℂ`, `a ↦ schwartzShiftN n a F` is
    continuous on `Spacetime4`. -/
theorem continuous_schwartzShiftN (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    Continuous (fun a : Spacetime4 ↦ schwartzShiftN n a F) := by
  have hadd_sh : ∀ (a b : Spacetime4) (H : SchwartzMap (SpacetimeN n) ℂ),
      schwartzShiftN n (a + b) H = schwartzShiftN n a (schwartzShiftN n b H) := fun a b H ↦ by
    ext x
    change H (x - fun _ ↦ (a + b)) = H ((x - fun _ ↦ a) - fun _ ↦ b)
    congr 1; ext i μ; change x i μ - (a μ + b μ) = x i μ - a μ - b μ; ring
  -- Continuity at `0 : Spacetime4` for arbitrary `H`
  have hcont0 : ∀ H : SchwartzMap (SpacetimeN n) ℂ,
      Tendsto (fun h : Spacetime4 ↦ schwartzShiftN n h H) (𝓝 0) (𝓝 H) := by
    intro H
    rw [(schwartz_withSeminorms ℂ (SpacetimeN n) ℂ).tendsto_nhds _ _]
    intro ⟨k, m⟩ ε hε
    let S0 := SchwartzMap.seminorm ℂ (k + 1) m H
    let R : ℝ := max 2 (8 * (2 : ℝ) ^ (k + 1) * S0 / ε + 2)
    have hR_ge2 : 2 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := by linarith
    have hR_tail : (2 : ℝ) ^ (k + 1) * S0 / R ≤ ε / 8 := by
      have hge : 8 * (2 : ℝ) ^ (k + 1) * S0 / ε < R := by
        have h1 : 8 * (2 : ℝ) ^ (k + 1) * S0 / ε + 2 ≤ R := le_max_right _ _
        linarith
      have hmul := (div_lt_iff₀ hε).mp hge
      rw [div_le_iff₀ hR_pos]
      nlinarith
    have hc_iter : Continuous (iteratedFDeriv ℝ m H) :=
      (H.smooth m).continuous_iteratedFDeriv le_rfl
    have huc := (isCompact_closedBall (0 : SpacetimeN n) (R + 1)).uniformContinuousOn_of_continuous
      hc_iter.continuousOn
    obtain ⟨δ_uc, hδ_uc, huc_ball⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (ε / (4 * R ^ k)) (div_pos hε (by positivity))
    let δ : ℝ := min 1 (δ_uc / 2)
    have hδ_pos : 0 < δ := lt_min one_pos (half_pos hδ_uc)
    filter_upwards [Metric.ball_mem_nhds (0 : Spacetime4) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
    let hN : SpacetimeN n := fun _ ↦ h
    have hhN_le : ‖hN‖ ≤ ‖h‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg h)]
      intro _; exact le_rfl
    have hhN_lt_uc : ‖hN‖ < δ_uc :=
      lt_of_le_of_lt hhN_le (lt_trans hh (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_uc)))
    have hle_half : SchwartzMap.seminorm ℂ k m (schwartzShiftN n h H - H) ≤ ε / 2 := by
      refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x ↦ ?_
      have hfn_sub : (⇑(schwartzShiftN n h H - H) : SpacetimeN n → ℂ) =
          (fun y ↦ H (y - hN)) - ⇑H := rfl
      have hsh_cd : ContDiffAt ℝ m (fun y : SpacetimeN n ↦ H (y - hN)) x :=
        ((H.smooth'.comp (contDiff_id.sub contDiff_const)).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hdiff_eq : iteratedFDeriv ℝ m (schwartzShiftN n h H - H) x =
          iteratedFDeriv ℝ m H (x - hN) - iteratedFDeriv ℝ m H x := by
        rw [hfn_sub, iteratedFDeriv_sub_apply hsh_cd (H.smooth m).contDiffAt,
          schwartz_iteratedFDeriv_sub_const H hN m x]
      rw [hdiff_eq]
      by_cases hx_ball : ‖x‖ ≤ R
      · have hx_in : x ∈ Metric.closedBall (0 : SpacetimeN n) (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have hxh_in : x - hN ∈ Metric.closedBall (0 : SpacetimeN n) (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hhN1 : ‖hN‖ ≤ 1 := hhN_le.trans hh1
          calc ‖x - hN‖ ≤ ‖x‖ + ‖hN‖ := norm_sub_le x hN
            _ ≤ R + 1 := by linarith
        have hd_lt : dist (x - hN) x < δ_uc := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hhN_lt_uc
        have huc_x := huc_ball (x - hN) hxh_in x hx_in hd_lt
        rw [dist_eq_norm] at huc_x
        have hx_pow : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg x) hx_ball k
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN) - iteratedFDeriv ℝ m H x‖
            ≤ R ^ k * (ε / (4 * R ^ k)) :=
              mul_le_mul hx_pow huc_x.le (norm_nonneg _) (by positivity)
          _ = ε / 4 := by
              have hRk_ne : R ^ k ≠ 0 := by positivity
              field_simp [hRk_ne]
          _ ≤ ε / 2 := by linarith
      · replace hx_ball : R < ‖x‖ := not_le.mp hx_ball
        have hx_pos : 0 < ‖x‖ := lt_trans hR_pos hx_ball
        have hxh_ge : ‖x‖ / 2 ≤ ‖x - hN‖ := by
          have htri : ‖x‖ ≤ ‖x - hN‖ + ‖hN‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - hN) hN
          have hhN1 : ‖hN‖ ≤ 1 := hhN_le.trans hh1
          linarith
        -- Bound `‖x‖ ^ k * ‖iteratedFDeriv ℝ m H x‖ ≤ S0 / R ≤ ε / 8`
        have hterm2 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H x‖ ≤ ε / 8 := by
          have hsem_x := SchwartzMap.le_seminorm ℂ (k + 1) m H x
          have h1 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H x‖ ≤ S0 / ‖x‖ := by
            rw [le_div_iff₀ hx_pos]
            calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H x‖ * ‖x‖
                = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m H x‖ := by rw [pow_succ]; ring
              _ ≤ S0 := hsem_x
          have h2 : S0 / ‖x‖ ≤ S0 / R :=
            div_le_div_of_nonneg_left (apply_nonneg _ _) hR_pos hx_ball.le
          have h3 : S0 / R ≤ (2 : ℝ) ^ (k + 1) * S0 / R := by
            refine div_le_div_of_nonneg_right ?_ hR_pos.le
            have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
            nlinarith [apply_nonneg (SchwartzMap.seminorm ℂ (k + 1) m) H]
          exact h1.trans (h2.trans (h3.trans hR_tail))
        -- Bound `‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN)‖ ≤ (2^(k+1) * S0) / R ≤ ε / 8`
        have hterm1 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN)‖ ≤ ε / 8 := by
          have hsem_xh := SchwartzMap.le_seminorm ℂ (k + 1) m H (x - hN)
          have hx_pow_le : (‖x‖ / 2) ^ (k + 1) ≤ ‖x - hN‖ ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hxh_ge (k + 1)
          have h1 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN)‖ ≤ (2 : ℝ) ^ (k + 1) * S0 / ‖x‖ := by
            rw [le_div_iff₀ hx_pos]
            have hmul_le := mul_le_mul_of_nonneg_right hx_pow_le (norm_nonneg (iteratedFDeriv ℝ m H
                (x - hN)))
            have hrew : (‖x‖ / 2) ^ (k + 1) * ‖iteratedFDeriv ℝ m H (x - hN)‖ =
                (‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN)‖ * ‖x‖) / (2 : ℝ) ^ (k + 1) := by
              rw [div_pow, pow_succ]; ring
            rw [hrew, div_le_iff₀ (by positivity)] at hmul_le
            calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN)‖ * ‖x‖
                ≤ ‖x - hN‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m H (x - hN)‖ * (2 : ℝ) ^ (k + 1) :=
                    hmul_le
              _ ≤ S0 * (2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right hsem_xh (by positivity)
              _ = (2 : ℝ) ^ (k + 1) * S0 := mul_comm _ _
          have h2 : (2 : ℝ) ^ (k + 1) * S0 / ‖x‖ ≤ (2 : ℝ) ^ (k + 1) * S0 / R :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) (apply_nonneg _ _)) hR_pos
                hx_ball.le
          exact h1.trans (h2.trans hR_tail)
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN) - iteratedFDeriv ℝ m H x‖
            ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ m H (x - hN)‖ + ‖iteratedFDeriv ℝ m H x‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ = ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H (x - hN)‖ + ‖x‖ ^ k * ‖iteratedFDeriv ℝ m H x‖ :=
              mul_add _ _ _
          _ ≤ ε / 8 + ε / 8 := add_le_add hterm1 hterm2
          _ ≤ ε / 2 := by linarith
    exact lt_of_le_of_lt hle_half (half_lt_self hε)
  rw [continuous_iff_continuousAt]
  intro a₀
  have hlim : Tendsto (fun a : Spacetime4 ↦ schwartzShiftN n a₀ (schwartzShiftN n (a - a₀) F))
      (𝓝 a₀) (𝓝 (schwartzShiftN n a₀ F)) := by
    have hsub0 : Tendsto (fun a : Spacetime4 ↦ a - a₀) (𝓝 a₀) (𝓝 0) := by
      have hc_sub : Continuous (fun a : Spacetime4 ↦ a - a₀) := continuous_id.sub continuous_const
      simpa only [sub_self] using hc_sub.tendsto a₀
    exact ((schwartzShiftN n a₀).continuous.tendsto F).comp ((hcont0 F).comp hsub0)
  refine hlim.congr fun a ↦ ?_
  rw [← hadd_sh, add_sub_cancel]

/-- Diagonal spacetime translation linear map on `MCBorchersAlg ι`. -/
def mcBorchersShift {ι : Type*} (a : Spacetime4) : MCBorchersAlg ι →ₗ[ℂ] MCBorchersAlg ι :=
  DFinsupp.lsum ℂ fun idx ↦ (mcSingleLM idx).comp (schwartzShiftN idx.1 a).toLinearMap

@[simp]
lemma mcBorchersShift_single {ι : Type*} (a : Spacetime4) (idx : MCWordIdx ι)
    (F : SchwartzMap (SpacetimeN idx.1) ℂ) :
    mcBorchersShift a
        (DFinsupp.single (β := fun w : MCWordIdx ι ↦ SchwartzMap (SpacetimeN w.1) ℂ) idx F) =
      DFinsupp.single (β := fun w : MCWordIdx ι ↦ SchwartzMap (SpacetimeN w.1) ℂ)
        idx (schwartzShiftN idx.1 a F) := by
  simp [mcBorchersShift, mcSingleLM]

lemma mcBorchersShift_zero {ι : Type*} (φ : MCBorchersAlg ι) :
    mcBorchersShift 0 φ = φ := by
  classical
  have hsum : φ = ∑ idx ∈ φ.support, DFinsupp.single idx (φ idx) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mcBorchersShift_single]
  congr 1; ext x
  change (φ idx) (x - fun _ ↦ (0 : Spacetime4)) = (φ idx) x
  congr 1; ext i μ; exact sub_zero (x i μ)

lemma mcBorchersShift_add {ι : Type*} (a b : Spacetime4) (φ : MCBorchersAlg ι) :
    mcBorchersShift (a + b) φ = mcBorchersShift a (mcBorchersShift b φ) := by
  classical
  have hsum : φ = ∑ idx ∈ φ.support, DFinsupp.single idx (φ idx) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  rw [hsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mcBorchersShift_single, mcBorchersShift_single, mcBorchersShift_single]
  congr 1; ext x
  change (φ idx) (x - fun _ ↦ (a + b)) = (φ idx) ((x - fun _ ↦ a) - fun _ ↦ b)
  congr 1; ext i μ; change x i μ - (a μ + b μ) = x i μ - a μ - b μ; ring

lemma mcBorchersForm_shift_inv {ι : Type*}
    {W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ}
    (hW_shift : ∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_mix n αs (schwartzShiftN n a F) = W_mix n αs F)
    (a : Spacetime4) (φ ψ : MCBorchersAlg ι) :
    mcBorchersForm W_mix (mcBorchersShift a φ) (mcBorchersShift a ψ) =
      mcBorchersForm W_mix φ ψ := by
  classical
  have hφ : φ = ∑ idx ∈ φ.support, DFinsupp.single idx (φ idx) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  have hψ : ψ = ∑ jdx ∈ ψ.support, DFinsupp.single jdx (ψ jdx) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := ψ)).symm
  have hsum_L : ∀ (s₁ : Finset (MCWordIdx ι)) (f₁ : MCWordIdx ι → MCBorchersAlg ι)
      (y : MCBorchersAlg ι),
      mcBorchersForm W_mix (∑ i ∈ s₁, f₁ i) y = ∑ i ∈ s₁, mcBorchersForm W_mix (f₁ i) y := by
    intro s₁ f₁ y
    induction s₁ using Finset.cons_induction with
    | empty => simp [mcBorchersForm_zero_left]
    | cons u s _ ih => rw [Finset.sum_cons, Finset.sum_cons, mcBorchersForm_add_left, ih]
  have hsum_R : ∀ (x : MCBorchersAlg ι) (s₂ : Finset (MCWordIdx ι))
      (f₂ : MCWordIdx ι → MCBorchersAlg ι),
      mcBorchersForm W_mix x (∑ j ∈ s₂, f₂ j) = ∑ j ∈ s₂, mcBorchersForm W_mix x (f₂ j) := by
    intro x s₂ f₂
    induction s₂ using Finset.cons_induction with
    | empty => simp [mcBorchersForm_zero_right]
    | cons u s _ ih => rw [Finset.sum_cons, Finset.sum_cons, mcBorchersForm_add_right, ih]
  conv_lhs => rw [hφ, hψ]
  conv_rhs => rw [hφ, hψ]
  rw [map_sum, map_sum, hsum_L, hsum_L]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [hsum_R, hsum_R]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  rcases idx with ⟨r, αs⟩
  rcases jdx with ⟨s, βs⟩
  rw [mcBorchersShift_single, mcBorchersShift_single, mcBorchersForm_single,
    mcBorchersForm_single, schwartzStarRevProd_shift, hW_shift]

/-- **Unitary Multi-Channel `PoincareProper4D` Representation (`mcGNSPoincare`):**
    Constructed on `mcGNSHilbert W_mix hpos` from `hW_shift` and any Borchers-algebra Lorentz
    representation `L_alg : ProperOrthochronousLorentz4 → (MCBorchersAlg ι →ₗ[ℂ] MCBorchersAlg ι)`
    that intertwines `mcBorchersShift`, fixes `vacTest0`, and preserves `mcBorchersForm W_mix`. -/
def mcGNSPoincare {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (hW_shift : ∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_mix n αs (schwartzShiftN n a F) = W_mix n αs F)
    (L_alg : ProperOrthochronousLorentz4 → (MCBorchersAlg ι →ₗ[ℂ] MCBorchersAlg ι))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg ι),
      mcBorchersForm W_mix (L_alg Λ φ) (L_alg Λ ψ) = mcBorchersForm W_mix φ ψ)
    (g : PoincareProper4D) :
    mcGNSHilbert W_mix hpos →L[ℂ] mcGNSHilbert W_mix hpos := by
  let algAct : MCBorchersAlg ι →ₗ[ℂ] MCBorchersAlg ι :=
    (mcBorchersShift g.a).comp (L_alg g.Λ)
  have hinv : ∀ φ ψ : MCBorchersAlg ι,
      mcBorchersForm W_mix (algAct φ) (algAct ψ) = mcBorchersForm W_mix φ ψ := fun φ ψ ↦ by
    dsimp [algAct]
    rw [mcBorchersForm_shift_inv hW_shift g.a, hL_form g.Λ]
  let qLin : MCBorchersQuot W_mix hpos →ₗ[ℂ] MCBorchersQuot W_mix hpos :=
    Submodule.mapQ (mcBorchersNull W_mix hpos) (mcBorchersNull W_mix hpos) algAct (by
      intro φ hφ
      change (mcBorchersForm W_mix (algAct φ) (algAct φ)).re = 0
      rw [hinv]; exact hφ)
  let qCLM : MCBorchersQuot W_mix hpos →L[ℂ] MCBorchersQuot W_mix hpos :=
    LinearMap.mkContinuous qLin 1 fun q ↦ by
      refine Quotient.inductionOn' q fun φ ↦ ?_
      rw [one_mul]
      have hsq : ‖qLin (Submodule.Quotient.mk φ)‖ ^ 2 =
          ‖(Submodule.Quotient.mk φ : MCBorchersQuot W_mix hpos)‖ ^ 2 := by
        have h1 := congrArg Complex.re
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (qLin (Submodule.Quotient.mk φ)))
        have h2 := congrArg Complex.re
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Submodule.Quotient.mk φ : MCBorchersQuot W_mix
              hpos))
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re] at h1 h2
        rw [← h1, ← h2]
        exact congrArg Complex.re (hinv φ φ)
      have habs := sq_le_sq.mp hsq.le
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  exact qCLM.completion

lemma mcGNSPoincare_embed {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (hW_shift : ∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_mix n αs (schwartzShiftN n a F) = W_mix n αs F)
    (L_alg : ProperOrthochronousLorentz4 → (MCBorchersAlg ι →ₗ[ℂ] MCBorchersAlg ι))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg ι),
      mcBorchersForm W_mix (L_alg Λ φ) (L_alg Λ ψ) = mcBorchersForm W_mix φ ψ)
    (g : PoincareProper4D) (φ : MCBorchersAlg ι) :
    mcGNSPoincare W_mix hpos hW_shift L_alg hL_form g (mcGNSEmbed W_mix hpos φ) =
      mcGNSEmbed W_mix hpos (mcBorchersShift g.a (L_alg g.Λ φ)) := by
  simp only [mcGNSPoincare, mcGNSEmbed, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe, UniformSpace.Completion.coe_toComplL,
    ContinuousLinearMap.completion_apply_coe]
  rfl

/-- **Complete Unitary Poincaré Laws & Strong Translation Continuity for `mcGNSPoincare`
    (`mcGNSPoincare_laws`):** -/
theorem mcGNSPoincare_laws {ι : Type*}
    (W_mix : ∀ n : ℕ, (Fin n → ι) → TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : MCBorchersPosDef W_mix)
    (hW_shift : ∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_mix n αs (schwartzShiftN n a F) = W_mix n αs F)
    (L_alg : ProperOrthochronousLorentz4 → (MCBorchersAlg ι →ₗ[ℂ] MCBorchersAlg ι))
    (hL_one : L_alg 1 = LinearMap.id)
    (hL_mul : ∀ Λ₁ Λ₂ : ProperOrthochronousLorentz4, L_alg (Λ₁ * Λ₂) = (L_alg Λ₁).comp (L_alg Λ₂))
    (hL_vac : ∀ Λ : ProperOrthochronousLorentz4,
      L_alg Λ
          (DFinsupp.single (β := fun w : MCWordIdx ι ↦ SchwartzMap (SpacetimeN w.1) ℂ)
            ⟨0, Fin.elim0⟩ vacTest0) =
        DFinsupp.single (β := fun w : MCWordIdx ι ↦ SchwartzMap (SpacetimeN w.1) ℂ)
          ⟨0, Fin.elim0⟩ vacTest0)
    (hL_shift : ∀ (Λ : ProperOrthochronousLorentz4) (a : Spacetime4) (φ : MCBorchersAlg ι),
      L_alg Λ (mcBorchersShift a φ) = mcBorchersShift (Matrix.mulVec Λ.mat a) (L_alg Λ φ))
    (hL_form : ∀ (Λ : ProperOrthochronousLorentz4) (φ ψ : MCBorchersAlg ι),
      mcBorchersForm W_mix (L_alg Λ φ) (L_alg Λ ψ) = mcBorchersForm W_mix φ ψ) :
    let U := mcGNSPoincare W_mix hpos hW_shift L_alg hL_form
    U 1 = ContinuousLinearMap.id ℂ (mcGNSHilbert W_mix hpos) ∧
    (∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂)) ∧
    (∀ g : PoincareProper4D, U g (mcGNSVacuum W_mix hpos) = mcGNSVacuum W_mix hpos) ∧
    (∀ (g : PoincareProper4D) (x y : mcGNSHilbert W_mix hpos), ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    (∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      U ⟨a, 1⟩ (mcGNSState W_mix hpos n αs F) = mcGNSState W_mix hpos n αs (schwartzShiftN n a F)) ∧
    (∀ (α : ι) (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ),
      U ⟨a, 1⟩ (mcGNSChannelState W_mix hpos α f) =
        mcGNSChannelState W_mix hpos α (SchwartzMap.compSubConstCLM ℂ a f)) ∧
    (∀ ψ : mcGNSHilbert W_mix hpos, Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ ψ)) := by
  intro U
  have hunit : ∀ (g : PoincareProper4D) (x y : mcGNSHilbert W_mix hpos),
      ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro g x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq
        (continuous_inner.comp (((U g).continuous.comp continuous_fst).prodMk
          ((U g).continuous.comp continuous_snd)))
        continuous_inner
    | ih q₁ q₂ =>
      refine Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ ?_
      change ⟪U g (mcGNSEmbed W_mix hpos φ), U g (mcGNSEmbed W_mix hpos ψ)⟫_ℂ =
        ⟪mcGNSEmbed W_mix hpos φ, mcGNSEmbed W_mix hpos ψ⟫_ℂ
      rw [mcGNSPoincare_embed, mcGNSPoincare_embed, mcGNSEmbed_inner, mcGNSEmbed_inner,
        mcBorchersForm_shift_inv hW_shift g.a, hL_form g.Λ]
  have hst_trans : ∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      U ⟨a, 1⟩ (mcGNSState W_mix hpos n αs F) =
        mcGNSState W_mix hpos n αs (schwartzShiftN n a F) := by
    intro n αs a F
    change U ⟨a, 1⟩ (mcGNSEmbed W_mix hpos (DFinsupp.single ⟨n, αs⟩ F)) = _
    rw [mcGNSPoincare_embed]
    change mcGNSEmbed W_mix hpos (mcBorchersShift a (L_alg 1 (DFinsupp.single ⟨n, αs⟩ F))) = _
    rw [hL_one, LinearMap.id_apply, mcBorchersShift_single]
    rfl
  refine ⟨?_, ?_, ?_, hunit, hst_trans, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (U 1).continuous continuous_id
    | ih q =>
      refine Quotient.inductionOn' q fun φ ↦ ?_
      change U 1 (mcGNSEmbed W_mix hpos φ) = mcGNSEmbed W_mix hpos φ
      rw [mcGNSPoincare_embed]
      change mcGNSEmbed W_mix hpos (mcBorchersShift 0 (L_alg 1 φ)) = _
      rw [hL_one, LinearMap.id_apply, mcBorchersShift_zero]
  · intro g₁ g₂
    refine ContinuousLinearMap.ext fun x ↦ ?_
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (U (g₁ * g₂)).continuous ((U g₁).comp (U g₂)).continuous
    | ih q =>
      refine Quotient.inductionOn' q fun φ ↦ ?_
      change U (g₁ * g₂) (mcGNSEmbed W_mix hpos φ) =
        U g₁ (U g₂ (mcGNSEmbed W_mix hpos φ))
      rw [mcGNSPoincare_embed, mcGNSPoincare_embed, mcGNSPoincare_embed]
      change mcGNSEmbed W_mix hpos
          (mcBorchersShift (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a) (L_alg (g₁.Λ * g₂.Λ) φ)) =
        mcGNSEmbed W_mix hpos
          (mcBorchersShift g₁.a (L_alg g₁.Λ (mcBorchersShift g₂.a (L_alg g₂.Λ φ))))
      rw [hL_shift, hL_mul, LinearMap.comp_apply, mcBorchersShift_add]
  · intro g
    change U g (mcGNSEmbed W_mix hpos
      (DFinsupp.single (β := fun w : MCWordIdx ι ↦ SchwartzMap (SpacetimeN w.1) ℂ)
        ⟨0, Fin.elim0⟩ vacTest0)) = _
    rw [mcGNSPoincare_embed, hL_vac, mcBorchersShift_single]
    have hv0 : schwartzShiftN 0 g.a vacTest0 = vacTest0 := by
      ext x; exact congrArg vacTest0 (Subsingleton.elim _ _)
    rw [hv0]; rfl
  · intro α a f
    unfold mcGNSChannelState
    simp only [ContinuousLinearMap.comp_apply]
    rw [hst_trans]
    congr 1
  · -- Strong continuity of `a ↦ U ⟨a, 1⟩ ψ` via isometric equicontinuity + dense `mcGNSEmbed`!
    intro ψ
    have hnorm_U : ∀ (a : Spacetime4) (w : mcGNSHilbert W_mix hpos), ‖U ⟨a, 1⟩ w‖ = ‖w‖ :=
      fun a w ↦ by
        have hsq : ‖U ⟨a, 1⟩ w‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (U ⟨a, 1⟩ w),
            ← inner_self_eq_norm_sq (𝕜 := ℂ) w, hunit ⟨a, 1⟩ w w]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hemb_cont : ∀ φ : MCBorchersAlg ι,
        Continuous (fun a : Spacetime4 ↦ U ⟨a, 1⟩ (mcGNSEmbed W_mix hpos φ)) := by
      classical
      intro φ
      have hφ : φ = ∑ idx ∈ φ.support, DFinsupp.single idx (φ idx) := by
        simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
      have hfn : (fun a : Spacetime4 ↦ U ⟨a, 1⟩ (mcGNSEmbed W_mix hpos φ)) =
          fun a ↦ ∑ idx ∈ φ.support,
            mcGNSState W_mix hpos idx.1 idx.2 (schwartzShiftN idx.1 a (φ idx)) := by
        funext a
        conv_lhs => rw [hφ, map_sum, map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ hst_trans idx.1 idx.2 a (φ idx)
      rw [hfn]
      exact continuous_finsetSum φ.support fun idx _ ↦
        (mcGNSState W_mix hpos idx.1 idx.2).continuous.comp
          (continuous_schwartzShiftN idx.1 (φ idx))
    have hdense : DenseRange (mcGNSEmbed W_mix hpos) := by
      refine (UniformSpace.Completion.denseRange_coe (α := MCBorchersQuot W_mix hpos)).mono ?_
      rintro _ ⟨q, rfl⟩
      exact Quotient.inductionOn' q fun φ ↦ ⟨φ, rfl⟩
    rw [continuous_iff_continuousAt]
    intro a₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨φ, hw_dist⟩ :=
      Metric.denseRange_iff.mp hdense ψ (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp (hemb_cont φ).continuousAt (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun a ha ↦ ?_⟩
    calc dist (U ⟨a, 1⟩ ψ) (U ⟨a₀, 1⟩ ψ)
        ≤ dist (U ⟨a, 1⟩ ψ) (U ⟨a, 1⟩ (mcGNSEmbed W_mix hpos φ)) +
            dist (U ⟨a, 1⟩ (mcGNSEmbed W_mix hpos φ)) (U ⟨a₀, 1⟩ (mcGNSEmbed W_mix hpos φ)) +
            dist (U ⟨a₀, 1⟩ (mcGNSEmbed W_mix hpos φ)) (U ⟨a₀, 1⟩ ψ) :=
          dist_triangle4 _ _ _ _
      _ = dist ψ (mcGNSEmbed W_mix hpos φ) +
            dist (U ⟨a, 1⟩ (mcGNSEmbed W_mix hpos φ)) (U ⟨a₀, 1⟩ (mcGNSEmbed W_mix hpos φ)) +
            dist (mcGNSEmbed W_mix hpos φ) ψ := by
          congr 1
          · congr 1
            rw [dist_eq_norm, ← map_sub, hnorm_U, ← dist_eq_norm]
          · rw [dist_eq_norm, ← map_sub, hnorm_U, ← dist_eq_norm]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (mcGNSEmbed W_mix hpos φ) ψ]
          exact add_lt_add (add_lt_add hw_dist (hball ha)) hw_dist
      _ = ε := by ring

/-- Multi-channel slab-ordered generator `MCPChain ι`: order `r`, channel tuple `Fin r → ι`, and
    test-function tuple `f` carrying a `SlabBounds` witness. -/
abbrev MCPChain (ι : Type*) : Type _ :=
  Σ r : ℕ, (Fin r → ι) ×
    {f : Fin r → SchwartzMap Spacetime4 ℂ //
      ∃ (tLow tHigh : Fin r → ℝ) (R : ℝ), SlabBounds f tLow tHigh R}

/-- Underlying scalar `PChain` of `Q : MCPChain ι`. -/
@[reducible] def mcToPChain {ι : Type*} (Q : MCPChain ι) : PChain :=
  ⟨Q.1, Q.2.2.1, Q.2.2.2⟩

/-- Empty vacuum generator in `MCPChain ι`. -/
@[reducible] def mcVac (ι : Type*) : MCPChain ι :=
  ⟨0, (Fin.elim0, ⟨Fin.elim0, vac.hex⟩)⟩

/-- Positive-time shift of `Q : MCPChain ι`, keeping `Q.1` and `Q.2.1` definitionally fixed. -/
@[reducible] def mcShift {ι : Type*} (t : ℝ) (ht : 0 ≤ t) (Q : MCPChain ι) : MCPChain ι :=
  ⟨Q.1, (Q.2.1, ⟨fun k ↦ shiftFn t (Q.2.2.1 k), ((mcToPChain Q).shift t ht).hex⟩)⟩

/-- Total-real-line shift `mcShiftT` on `MCPChain ι` (identity for `t < 0`). -/
def mcShiftT {ι : Type*} (t : ℝ) (Q : MCPChain ι) : MCPChain ι :=
  if h : 0 ≤ t then mcShift t h Q else Q

lemma MCPChain_eq_of_parts {ι : Type*} {r : ℕ} {αs : Fin r → ι}
    {f g : Fin r → SchwartzMap Spacetime4 ℂ}
    {hf : ∃ (tLow tHigh : Fin r → ℝ) (R : ℝ), SlabBounds f tLow tHigh R}
    {hg : ∃ (tLow tHigh : Fin r → ℝ) (R : ℝ), SlabBounds g tLow tHigh R}
    (h : f = g) :
    (⟨r, (αs, ⟨f, hf⟩)⟩ : MCPChain ι) = ⟨r, (αs, ⟨g, hg⟩)⟩ := by
  subst h; rfl

lemma mcShift_zero {ι : Type*} (Q : MCPChain ι) : mcShift 0 le_rfl Q = Q := by
  rcases Q with ⟨r, ⟨αs, ⟨f, hf⟩⟩⟩
  exact MCPChain_eq_of_parts (funext fun k ↦ shiftFn_zero (f k))

lemma mcShift_add {ι : Type*} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (Q : MCPChain ι) :
    mcShift (s + t) (add_nonneg hs ht) Q = mcShift s hs (mcShift t ht Q) := by
  rcases Q with ⟨r, ⟨αs, ⟨f, hf⟩⟩⟩
  exact MCPChain_eq_of_parts (funext fun k ↦ shiftFn_add s t (f k))

lemma mcVac_shift {ι : Type*} {t : ℝ} (ht : 0 ≤ t) : mcShift t ht (mcVac ι) = mcVac ι :=
  MCPChain_eq_of_parts (funext fun k ↦ Fin.elim0 k)

lemma mcShiftT_of_nonneg {ι : Type*} {t : ℝ} (ht : 0 ≤ t) (Q : MCPChain ι) :
    mcShiftT t Q = mcShift t ht Q := by
  simp [mcShiftT, ht]

/-- Time-reversed reflected channel tuple `(α_{r-1}, …, α_0, β_0, …, β_{s-1})` for `P, Q : MCPChain
    ι`. -/
def mcPairChan {ι : Type*} (P Q : MCPChain ι) : Fin (P.1 + Q.1) → ι :=
  Fin.append (fun i : Fin P.1 ↦ P.2.1 (Fin.rev i)) Q.2.1

/-- Reflected multi-channel Schwinger pairing `mcPairVal S_mix θ_sign P Q`. -/
def mcPairVal {ι : Type*}
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : ι → ℝ) (P Q : MCPChain ι) : ℂ :=
  ((∏ i : Fin P.1, θ_sign (P.2.1 (Fin.rev i)) : ℝ) : ℂ) *
    S_mix (P.1 + Q.1) (mcPairChan P Q)
      (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain)

/-- The five Euclidean OS axioms for a multi-channel off-diagonal Schwinger family `S_mix` with
    time-reflection parities `θ_sign : ι → ℝ` (`θ_sign α ∈ {-1, +1}`). -/
abbrev MCOffDiagOSHyp {ι : Type*}
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : ι → ℝ) : Prop :=
  (∀ α : ι, θ_sign α * θ_sign α = 1) ∧
  (∀ (αs : Fin 0 → ι) (F : OffDiagSchwartzSubmodule 0), S_mix 0 αs F = F.1 0) ∧
  (∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
    S_mix n αs (offDiagShiftN n a F) = S_mix n αs F) ∧
  (∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
    ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S_mix n αs F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖) ∧
  (∀ {M : ℕ} (C : Fin M → MCPChain ι) (c : Fin M → ℂ),
    0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (c p) * c q * mcPairVal S_mix θ_sign (C p) (C q)).re)

lemma mcPairVal_shift {ι : Type*}
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign)
    {t : ℝ} (ht : 0 ≤ t) (P Q : MCPChain ι) :
    mcPairVal S_mix θ_sign (mcShift t ht P) Q = mcPairVal S_mix θ_sign P (mcShift t ht Q) := by
  have he : timeOrderedOSPairOffDiag ((mcToPChain P).shift t ht).toChain (mcToPChain Q).toChain =
      offDiagShiftN (P.1 + Q.1) (-timeVec t)
        (timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift t ht).toChain) := by
    apply Subtype.ext
    ext x
    refine (timeOrderedOSPairOffDiag_apply ((mcToPChain P).shift t ht).toChain (mcToPChain
        Q).toChain x).trans ?_
    refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply (mcToPChain P).toChain ((mcToPChain Q).shift
        t ht).toChain
      (fun k ↦ x k - -timeVec t)).symm
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · refine (DFunLike.congr_fun (osPairFactors_left ((mcToPChain P).shift t ht).toChain
        (mcToPChain Q).toChain i) _).trans ?_
      refine Eq.trans ?_
        (DFunLike.congr_fun (osPairFactors_left (mcToPChain P).toChain ((mcToPChain Q).shift t
            ht).toChain i) _).symm
      change reflFn (shiftFn t ((mcToPChain P).f (Fin.rev i))) (x (Fin.castAdd Q.1 i)) =
        reflFn ((mcToPChain P).f (Fin.rev i)) (x (Fin.castAdd Q.1 i) - -timeVec t)
      rw [reflFn_apply, reflFn_apply, shiftFn_apply, sub_neg_eq_add, timeRefl_add_timeVec]
    · refine (DFunLike.congr_fun (osPairFactors_right ((mcToPChain P).shift t ht).toChain
        (mcToPChain Q).toChain j) _).trans ?_
      refine Eq.trans ?_
        (DFunLike.congr_fun (osPairFactors_right (mcToPChain P).toChain ((mcToPChain Q).shift t
            ht).toChain j) _).symm
      change (mcToPChain Q).f j (x (Fin.natAdd P.1 j)) =
        shiftFn t ((mcToPChain Q).f j) (x (Fin.natAdd P.1 j) - -timeVec t)
      rw [shiftFn_apply, sub_neg_eq_add, add_sub_cancel_right]
  unfold mcPairVal
  change ((∏ i : Fin P.1, θ_sign (P.2.1 (Fin.rev i)) : ℝ) : ℂ) *
      S_mix (P.1 + Q.1) (mcPairChan P Q)
        (timeOrderedOSPairOffDiag ((mcToPChain P).shift t ht).toChain (mcToPChain Q).toChain) =
    ((∏ i : Fin P.1, θ_sign (P.2.1 (Fin.rev i)) : ℝ) : ℂ) *
      S_mix (P.1 + Q.1) (mcPairChan P Q)
        (timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift t ht).toChain)
  rw [he, hmc.2.2.1]

lemma norm_sign_prod_eq_one {ι : Type*} {θ_sign : ι → ℝ}
    (hθ : ∀ α : ι, θ_sign α * θ_sign α = 1) {r : ℕ} (f : Fin r → ι) :
    |∏ i : Fin r, θ_sign (f i)| = 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hsq : |θ_sign (f i)| ^ 2 = 1 ^ 2 := by rw [sq_abs, sq, hθ (f i), one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq

/-- Symmetrized real Euclidean bilinear kernel on `MCPChain ι`. -/
def mcKern {ι : Type*}
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : ι → ℝ) (P Q : MCPChain ι) : ℝ :=
  ((mcPairVal S_mix θ_sign P Q).re + (mcPairVal S_mix θ_sign Q P).re) / 2

/-- Bilinear OS form on `MCPChain ι →₀ ℝ`. -/
def mcForm {ι : Type*}
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : ι → ℝ) :
    (MCPChain ι →₀ ℝ) →ₗ[ℝ] (MCPChain ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P : MCPChain ι ↦
    Finsupp.linearCombination ℝ fun Q : MCPChain ι ↦ mcKern S_mix θ_sign P Q

/-- Time shift linear map on `MCPChain ι →₀ ℝ`. -/
def mcShiftLin {ι : Type*} (t : ℝ) : (MCPChain ι →₀ ℝ) →ₗ[ℝ] (MCPChain ι →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (mcShiftT t)

lemma mcForm_single {ι : Type*}
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : ι → ℝ) (P Q : MCPChain ι) (a b : ℝ) :
    mcForm S_mix θ_sign (Finsupp.single P a) (Finsupp.single Q b) =
      a * b * mcKern S_mix θ_sign P Q := by
  unfold mcForm
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single,
    smul_eq_mul, smul_eq_mul]
  ring

lemma mcForm_apply {ι : Type*}
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : ι → ℝ) (x y : MCPChain ι →₀ ℝ) :
    mcForm S_mix θ_sign x y =
      ∑ P ∈ x.support, ∑ Q ∈ y.support, x P * y Q * mcKern S_mix θ_sign P Q := by
  unfold mcForm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [smul_eq_mul]; ring

lemma mcForm_mapDomain_right {ι : Type*}
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : ι → ℝ) (τ : MCPChain ι → MCPChain ι) (x y : MCPChain ι →₀ ℝ) :
    mcForm S_mix θ_sign x (Finsupp.mapDomain τ y) =
      ∑ P ∈ x.support, ∑ Q ∈ y.support, x P * y Q * mcKern S_mix θ_sign P (τ Q) := by
  unfold mcForm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [smul_eq_mul, Function.comp_apply]; ring

/-- **Multi-Channel Osterwalder–Schrader Datum (`mcOSData`):**
    Constructs `OSData (MCPChain ι →₀ ℝ)` for any `S_mix` satisfying `MCOffDiagOSHyp S_mix
    θ_sign`. -/
def mcOSData {ι : Type*}
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign) :
    Aperanton.OSData (MCPChain ι →₀ ℝ) where
  S := mcForm S_mix θ_sign
  S_symm x y := by
    rw [mcForm_apply, mcForm_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun P _ ↦ ?_
    unfold mcKern; ring
  S_nonneg x := by
    classical
    rw [mcForm_apply]
    have hT : ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * mcKern S_mix θ_sign P Q =
        ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign P Q).re := by
      have h2 : ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign Q P).re =
          ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign P Q).re := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1 : ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * mcKern S_mix θ_sign P Q =
          (∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign P Q).re +
            ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign Q P).re) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        unfold mcKern; ring
      rw [h1, h2]; ring
    rw [hT]
    let e := x.support.equivFin
    have hpos := hmc.2.2.2.2 (fun p : Fin x.support.card ↦ (e.symm p).1)
      (fun p ↦ ((x (e.symm p).1 : ℝ) : ℂ))
    have hterm : ∀ p q : Fin x.support.card,
        (star ((x (e.symm p).1 : ℝ) : ℂ) * ((x (e.symm q).1 : ℝ) : ℂ) *
          mcPairVal S_mix θ_sign (e.symm p).1 (e.symm q).1).re =
          x (e.symm p).1 * x (e.symm q).1 * (mcPairVal S_mix θ_sign (e.symm p).1 (e.symm q).1).re
              := by
      intro p q
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    simp only [hterm] at hpos
    have hin : ∀ P : MCPChain ι,
        ∑ q : Fin x.support.card, x P * x (e.symm q).1
            * (mcPairVal S_mix θ_sign P (e.symm q).1).re =
          ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign P Q).re := fun P ↦ by
      rw [← Finset.sum_coe_sort x.support (fun Q ↦ x P * x Q * (mcPairVal S_mix θ_sign P Q).re)]
      exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
    have hre : ∑ p : Fin x.support.card, ∑ q : Fin x.support.card,
        x (e.symm p).1 * x (e.symm q).1 * (mcPairVal S_mix θ_sign (e.symm p).1 (e.symm q).1).re =
          ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign P Q).re := by
      rw [← Finset.sum_coe_sort x.support
        (fun P ↦ ∑ Q ∈ x.support, x P * x Q * (mcPairVal S_mix θ_sign P Q).re)]
      exact Fintype.sum_equiv e.symm _ _ (fun p ↦ hin (e.symm p).1)
    rwa [← hre]
  u0 := Finsupp.single (mcVac ι) 1
  S_u0 := by
    rw [mcForm_single]
    have h0 := hmc.2.1 (mcPairChan (mcVac ι) (mcVac ι))
      (timeOrderedOSPairOffDiag (mcToPChain (mcVac ι)).toChain (mcToPChain (mcVac ι)).toChain)
    have h1 : (timeOrderedOSPairOffDiag (mcToPChain (mcVac ι)).toChain
        (mcToPChain (mcVac ι)).toChain).1 (0 : SpacetimeN 0) = 1 := by
      refine (timeOrderedOSPairOffDiag_apply (mcToPChain (mcVac ι)).toChain
        (mcToPChain (mcVac ι)).toChain (0 : SpacetimeN 0)).trans ?_
      exact Finset.prod_eq_one fun k _ ↦ Fin.elim0 k
    have hpv : mcPairVal S_mix θ_sign (mcVac ι) (mcVac ι) = 1 := by
      unfold mcPairVal
      change ((∏ i : Fin 0, θ_sign ((mcVac ι).2.1 (Fin.rev i)) : ℝ) : ℂ) *
          S_mix 0 (mcPairChan (mcVac ι) (mcVac ι))
            (timeOrderedOSPairOffDiag (mcToPChain (mcVac ι)).toChain (mcToPChain (mcVac
                ι)).toChain) = 1
      rw [h0.trans h1]
      simp
    unfold mcKern
    rw [hpv]; norm_num
  shift := mcShiftLin
  shift_zero x := by
    have h : (mcShiftT 0 : MCPChain ι → MCPChain ι) = id := funext fun P ↦ by
      rw [mcShiftT_of_nonneg le_rfl, mcShift_zero]; rfl
    change Finsupp.mapDomain (mcShiftT 0) x = x
    rw [h, Finsupp.mapDomain_id]
  shift_add {s t} hs ht x := by
    have h : (mcShiftT (s + t) : MCPChain ι → MCPChain ι) = mcShiftT s ∘ mcShiftT t :=
      funext fun P ↦ by
        rw [Function.comp_apply, mcShiftT_of_nonneg (add_nonneg hs ht), mcShiftT_of_nonneg ht,
          mcShiftT_of_nonneg hs, mcShift_add hs ht]
    change Finsupp.mapDomain (mcShiftT (s + t)) x =
      Finsupp.mapDomain (mcShiftT s) (Finsupp.mapDomain (mcShiftT t) x)
    rw [h, Finsupp.mapDomain_comp]
  shift_u0 {t} ht := by
    change Finsupp.mapDomain (mcShiftT t) (Finsupp.single (mcVac ι) 1) = Finsupp.single (mcVac ι) 1
    rw [Finsupp.mapDomain_single, mcShiftT_of_nonneg ht, mcVac_shift ht]
  shift_symm {t} _ x y := by
    have hk_comm : ∀ A B : MCPChain ι, mcKern S_mix θ_sign A B = mcKern S_mix θ_sign B A :=
      fun A B ↦ by unfold mcKern; ring
    have hk_sh : ∀ A B : MCPChain ι,
        mcKern S_mix θ_sign (mcShiftT t A) B = mcKern S_mix θ_sign A (mcShiftT t B) := by
      intro A B
      by_cases ht : 0 ≤ t
      · rw [mcShiftT_of_nonneg ht, mcShiftT_of_nonneg ht]
        unfold mcKern
        rw [mcPairVal_shift hmc ht A B, mcPairVal_shift hmc ht B A]
      · simp [mcShiftT, ht]
    change mcForm S_mix θ_sign (Finsupp.mapDomain (mcShiftT t) x) y =
      mcForm S_mix θ_sign x (Finsupp.mapDomain (mcShiftT t) y)
    have hsymm : mcForm S_mix θ_sign (Finsupp.mapDomain (mcShiftT t) x) y =
        mcForm S_mix θ_sign y (Finsupp.mapDomain (mcShiftT t) x) := by
      rw [mcForm_apply, mcForm_apply, Finset.sum_comm]
      exact Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun P _ ↦ by
        rw [hk_comm]; ring
    rw [hsymm, mcForm_mapDomain_right, mcForm_mapDomain_right, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [hk_comm Q (mcShiftT t P), hk_sh P Q]; ring
  shift_bdd x := by
    classical
    have hpair_bdd : ∀ P Q : MCPChain ι, ∃ Bd : ℝ, 0 ≤ Bd ∧
        ∀ {s : ℝ} (hs : 0 ≤ s), ‖mcPairVal S_mix θ_sign P (mcShift s hs Q)‖ ≤ Bd := by
      intro P Q
      obtain ⟨B, hB0, hB⟩ := hmc.2.2.2.1 (P.1 + Q.1) (mcPairChan P Q)
        (osPairSep_pos (mcToPChain P).toChain (mcToPChain Q).toChain)
      refine ⟨B * ∫ z : SpacetimeN (P.1 + Q.1),
          ‖(timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1 z‖,
        mul_nonneg hB0 (integral_nonneg fun _ ↦ norm_nonneg _), fun {s} hs ↦ ?_⟩
      unfold mcPairVal
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sign_prod_eq_one hmc.1, one_mul]
      change ‖S_mix (P.1 + Q.1) (mcPairChan P Q)
          (timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift s hs).toChain)‖ ≤ _
      have h1 := hB (timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift s
          hs).toChain)
        (fun z hz ↦ pair_shift_right_shell (mcToPChain P) (mcToPChain Q) hs z hz)
      have h2 := pair_shift_right_integral (mcToPChain P) (mcToPChain Q) hs
      exact h1.trans (le_of_eq (congrArg (fun u : ℝ ↦ B * u) h2))
    have hkern_bdd : ∀ P Q : MCPChain ι, ∃ Bd : ℝ, 0 ≤ Bd ∧
        ∀ {s : ℝ} (hs : 0 ≤ s), |mcKern S_mix θ_sign P (mcShift s hs Q)| ≤ Bd := by
      intro P Q
      obtain ⟨B1, h10, h1⟩ := hpair_bdd P Q
      obtain ⟨B2, h20, h2⟩ := hpair_bdd Q P
      refine ⟨(B1 + B2) / 2, div_nonneg (add_nonneg h10 h20) (by norm_num), fun {s} hs ↦ ?_⟩
      have ha : |(mcPairVal S_mix θ_sign P (mcShift s hs Q)).re| ≤ B1 :=
        (Complex.abs_re_le_norm _).trans (h1 hs)
      have hb : |(mcPairVal S_mix θ_sign (mcShift s hs Q) P).re| ≤ B2 := by
        rw [mcPairVal_shift hmc hs Q P]
        exact (Complex.abs_re_le_norm _).trans (h2 hs)
      have h3 := (abs_add_le _ _).trans (add_le_add ha hb)
      unfold mcKern; rw [abs_div, abs_two]; linarith
    choose K hK0 hKb using hkern_bdd
    refine ⟨∑ P ∈ x.support, ∑ Q ∈ x.support, |x P| * |x Q| * K P Q,
      Finset.sum_nonneg fun P _ ↦ Finset.sum_nonneg fun Q _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hK0 P Q),
      fun {t} ht ↦ ?_⟩
    have h2 : (0 : ℝ) ≤ t + t := add_nonneg ht ht
    have hk_comm : ∀ A B : MCPChain ι, mcKern S_mix θ_sign A B = mcKern S_mix θ_sign B A :=
      fun A B ↦ by unfold mcKern; ring
    have he : mcForm S_mix θ_sign (mcShiftLin t x) (mcShiftLin t x) =
        mcForm S_mix θ_sign x (mcShiftLin (t + t) x) := by
      change mcForm S_mix θ_sign (Finsupp.mapDomain (mcShiftT t) x) (Finsupp.mapDomain (mcShiftT t)
          x) =
        mcForm S_mix θ_sign x (Finsupp.mapDomain (mcShiftT (t + t)) x)
      have hcomp : (mcShiftT (t + t) : MCPChain ι → MCPChain ι) = mcShiftT t ∘ mcShiftT t :=
        funext fun P ↦ by
          rw [Function.comp_apply, mcShiftT_of_nonneg h2, mcShiftT_of_nonneg ht,
            mcShiftT_of_nonneg ht, mcShift_add ht ht]
      rw [hcomp, Finsupp.mapDomain_comp]
      set y := Finsupp.mapDomain (mcShiftT t) x
      rw [mcForm_mapDomain_right, mcForm_mapDomain_right, Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [hk_comm Q (mcShiftT t P), mcShiftT_of_nonneg ht, mcShiftT_of_nonneg ht]
      unfold mcKern
      rw [mcPairVal_shift hmc ht P Q, mcPairVal_shift hmc ht Q P]; ring
    rw [he]
    change mcForm S_mix θ_sign x (Finsupp.mapDomain (mcShiftT (t + t)) x) ≤ _
    rw [mcForm_mapDomain_right]
    refine Finset.sum_le_sum fun P _ ↦ Finset.sum_le_sum fun Q _ ↦ ?_
    have hk : |mcKern S_mix θ_sign P (mcShiftT (t + t) Q)| ≤ K P Q := by
      rw [mcShiftT_of_nonneg h2]; exact hKb P Q h2
    calc x P * x Q * mcKern S_mix θ_sign P (mcShiftT (t + t) Q)
        ≤ |x P * x Q * mcKern S_mix θ_sign P (mcShiftT (t + t) Q)| := le_abs_self _
      _ = |x P| * |x Q| * |mcKern S_mix θ_sign P (mcShiftT (t + t) Q)| := by rw [abs_mul, abs_mul]
      _ ≤ |x P| * |x Q| * K P Q :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **Time-Zero Continuity of `mcOSData` (`mcOS_hcont`):**
    Proves `Tendsto (fun ε ↦ (mcOSData hmc).S x ((mcOSData hmc).shift ε x)) (𝓝[>] 0) (𝓝
    ((mcOSData hmc).S x x))`
    from `MCOffDiagOSHyp` alone. -/
theorem mcOS_hcont {ι : Type*}
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign)
    (x : MCPChain ι →₀ ℝ) :
    Tendsto (fun ε : ℝ ↦ (mcOSData hmc).S x ((mcOSData hmc).shift ε x))
      (𝓝[>] (0 : ℝ)) (𝓝 ((mcOSData hmc).S x x)) := by
  have hpv_tend : ∀ P Q : MCPChain ι,
      Tendsto (fun ε : ℝ ↦ mcPairVal S_mix θ_sign P (mcShiftT ε Q))
        (𝓝[>] (0 : ℝ)) (𝓝 (mcPairVal S_mix θ_sign P Q)) := by
    intro P Q
    obtain ⟨B, _, hB⟩ := hmc.2.2.2.1 (P.1 + Q.1) (mcPairChan P Q)
      (osPairSep_pos (mcToPChain P).toChain (mcToPChain Q).toChain)
    have hL1 := Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub (P.1 + Q.1)
      (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1
    have hslot : Tendsto (fun ε : ℝ ↦ slotVec (mcToPChain P) (mcToPChain Q) ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (continuous_slotVec (mcToPChain P) (mcToPChain Q)).tendsto 0
      rw [slotVec_zero] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    have hmod : Tendsto (fun ε : ℝ ↦ B * ∫ z : SpacetimeN (P.1 + Q.1),
        ‖(timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1
            (z - slotVec (mcToPChain P) (mcToPChain Q) ε) -
          (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1 z‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hL1.comp hslot).const_mul B; rwa [mul_zero] at h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmod
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 ≤ ε := le_of_lt (Set.mem_Ioi.mp hε)
    rw [mcShiftT_of_nonneg hε0]
    unfold mcPairVal
    change ‖((∏ i : Fin P.1, θ_sign (P.2.1 (Fin.rev i)) : ℝ) : ℂ) *
          S_mix (P.1 + Q.1) (mcPairChan P Q)
            (timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift ε hε0).toChain) -
        ((∏ i : Fin P.1, θ_sign (P.2.1 (Fin.rev i)) : ℝ) : ℂ) *
          S_mix (P.1 + Q.1) (mcPairChan P Q)
            (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain)‖ ≤ _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_sign_prod_eq_one hmc.1, one_mul, ← map_sub]
    let diffSub : OffDiagSchwartzSubmodule (P.1 + Q.1) :=
      timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift ε hε0).toChain -
        timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain
    have hshell : ∀ z : SpacetimeN (P.1 + Q.1), diffSub.1 z ≠ 0 →
        z ∈ offDiagShell4D (P.1 + Q.1) (osPairSep (mcToPChain P).toChain (mcToPChain Q).toChain) :=
            by
      intro z hz
      change (timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift ε
          hε0).toChain).1 z -
        (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1 z ≠ 0 at hz
      by_cases h1 : (timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift ε
          hε0).toChain).1 z ≠ 0
      · exact pair_shift_right_shell (mcToPChain P) (mcToPChain Q) hε0 z h1
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hz
        have hzero_diff :
            ‖(timeOrderedOSPairOffDiag (mcToPChain P).toChain
                ((mcToPChain Q).shift 0 le_rfl).toChain).1 z -
              (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1 z‖ = 0 :=
            by
          rw [pair_shift_right_apply (mcToPChain P) (mcToPChain Q) le_rfl z,
            slotVec_zero, sub_zero, sub_self, norm_zero]
        have h2 : (timeOrderedOSPairOffDiag (mcToPChain P).toChain
            ((mcToPChain Q).shift 0 le_rfl).toChain).1 z ≠ 0 := by
          rwa [sub_eq_zero.mp (norm_eq_zero.mp hzero_diff)]
        exact pair_shift_right_shell (mcToPChain P) (mcToPChain Q) le_rfl z h2
    refine (hB diffSub hshell).trans (le_of_eq (congrArg (fun u : ℝ ↦ B * u) ?_))
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change ‖(timeOrderedOSPairOffDiag (mcToPChain P).toChain ((mcToPChain Q).shift ε
        hε0).toChain).1 z -
      (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1 z‖ = _
    rw [pair_shift_right_apply]
  have hk_tend : ∀ P Q : MCPChain ι,
      Tendsto (fun ε : ℝ ↦ mcKern S_mix θ_sign P (mcShiftT ε Q))
        (𝓝[>] (0 : ℝ)) (𝓝 (mcKern S_mix θ_sign P Q)) := by
    intro P Q
    have h1 := (Complex.continuous_re.tendsto _).comp (hpv_tend P Q)
    have h2 : Tendsto (fun ε : ℝ ↦ (mcPairVal S_mix θ_sign (mcShiftT ε Q) P).re)
        (𝓝[>] (0 : ℝ)) (𝓝 ((mcPairVal S_mix θ_sign Q P).re)) := by
      refine ((Complex.continuous_re.tendsto _).comp (hpv_tend Q P)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      rw [mcShiftT_of_nonneg hε.le, mcShiftT_of_nonneg hε.le, ← mcPairVal_shift hmc hε.le Q P]
    exact (h1.add h2).div_const 2
  have heq : (fun ε : ℝ ↦ (mcOSData hmc).S x ((mcOSData hmc).shift ε x)) =
      fun ε : ℝ ↦ ∑ P ∈ x.support, ∑ Q ∈ x.support,
        x P * x Q * mcKern S_mix θ_sign P (mcShiftT ε Q) :=
    funext fun ε ↦ mcForm_mapDomain_right S_mix θ_sign (mcShiftT ε) x x
  rw [heq]
  have htarget : (mcOSData hmc).S x x =
      ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * mcKern S_mix θ_sign P Q :=
    mcForm_apply S_mix θ_sign x x
  rw [htarget]
  exact tendsto_finsetSum x.support fun P _ ↦
    tendsto_finsetSum x.support fun Q _ ↦ (hk_tend P Q).const_mul (x P * x Q)

/-- **Separability of `OSHilbertC (mcOSData hmc)` (`separableSpace_mcOSHilbertC`):**
    For any countable channel index `ι` (`[Countable ι]`), `OSHilbertC (mcOSData hmc)` is
    separable. -/
theorem separableSpace_mcOSHilbertC {ι : Type*} [Countable ι]
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign) :
    TopologicalSpace.SeparableSpace (OSHilbertC (mcOSData hmc)) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let D := mcOSData hmc
  let mcClassGen : ∀ (r : ℕ) (αs : Fin r → ι) (n : ℕ), ClassT r n → MCPChain ι :=
    fun r αs n g ↦ ⟨r, (αs, ⟨g.1, (cGen g).hex⟩)⟩
  have hclass_sep : ∀ (r : ℕ) (αs : Fin r → ι) (n : ℕ),
      TopologicalSpace.IsSeparable
        (Set.range fun g : ClassT r n ↦ osEmbed D (Finsupp.single (mcClassGen r αs n g) 1)) := by
    intro r αs n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    let chan_rr : Fin (r + r) → ι := Fin.append (fun i ↦ αs (Fin.rev i)) αs
    obtain ⟨B, hB0, hB⟩ := hmc.2.2.2.1 (r + r) chan_rr hδ
    have hnorm_le : ∀ g g' : ClassT r n,
        ‖osEmbed D (Finsupp.single (mcClassGen r αs n g) 1) -
          osEmbed D (Finsupp.single (mcClassGen r αs n g') 1)‖ ^ 2 ≤
        B * (∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) ^ 2 := by
      intro g g'
      rw [← map_sub (osEmbed D), osEmbed_norm_sq]
      change mcForm S_mix θ_sign
        (Finsupp.single (mcClassGen r αs n g) 1 - Finsupp.single (mcClassGen r αs n g') 1)
        (Finsupp.single (mcClassGen r αs n g) 1 - Finsupp.single (mcClassGen r αs n g') 1) ≤ _
      simp only [map_sub, LinearMap.sub_apply, mcForm_single]
      unfold mcKern
      have hpv : ∀ a b : ClassT r n,
          mcPairVal S_mix θ_sign (mcClassGen r αs n a) (mcClassGen r αs n b) =
            ((∏ i : Fin r, θ_sign (αs (Fin.rev i)) : ℝ) : ℂ) * S_mix (r
                + r) chan_rr (pairT a b) := by
        intro a b
        unfold mcPairVal
        congr 2
      refine le_of_eq_of_le (b := (((∏ i : Fin r, θ_sign (αs (Fin.rev i)) : ℝ) : ℂ) *
          S_mix (r + r) chan_rr (Fq g g')).re) ?_ ?_
      · rw [hpv g g, hpv g g', hpv g' g, hpv g' g']
        unfold Fq
        rw [map_add, map_sub, map_sub]
        simp only [Complex.mul_re, Complex.add_re, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      · have h1 := hB (Fq g g') (fun x hx ↦ Fq_shell g g' x hx)
        rw [integral_norm_Fq] at h1
        calc (((∏ i : Fin r, θ_sign (αs (Fin.rev i)) : ℝ) : ℂ) * S_mix (r + r) chan_rr (Fq g g')).re
            ≤ ‖((∏ i : Fin r, θ_sign (αs (Fin.rev i)) : ℝ) : ℂ) * S_mix (r
                + r) chan_rr (Fq g g')‖ :=
              Complex.re_le_norm _
          _ = ‖S_mix (r + r) chan_rr (Fq g g')‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sign_prod_eq_one hmc.1,
                  one_mul]
          _ ≤ B * ((∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) *
                ∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) := h1
          _ = B * (∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) ^ 2 := by ring
    have hsep_L1 : TopologicalSpace.IsSeparable
        (Set.range (toL1 : ClassT r n → Lp ℂ 1 (volume : Measure (SpacetimeN r)))) :=
      TopologicalSpace.IsSeparable.of_separableSpace _
    obtain ⟨t, hts, htc, hst⟩ := hsep_L1.exists_countable_dense_subset
    choose pre hpre' using fun τ : t ↦ hts τ.2
    have : Countable t := htc.to_subtype
    refine ⟨Set.range fun τ : t ↦ osEmbed D (Finsupp.single (mcClassGen r αs n (pre τ)) 1),
      Set.countable_range _, ?_⟩
    rintro _ ⟨g, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hB1 : 0 < B + 1 := by linarith
    have hδ0 : 0 < ε / (B + 1) := div_pos hε hB1
    have hδB : B * (ε / (B + 1)) ^ 2 < ε ^ 2 := by
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (pow_pos hB1 2)]
      have he : 0 < ε ^ 2 := pow_pos hε 2
      have hq : 0 < B ^ 2 + B + 1 := by nlinarith [sq_nonneg B]
      nlinarith [mul_pos he hq]
    obtain ⟨τ, hτt, hτd⟩ := Metric.mem_closure_iff.mp (hst ⟨g, rfl⟩) (ε / (B + 1)) hδ0
    refine ⟨_, ⟨⟨τ, hτt⟩, rfl⟩, ?_⟩
    have hd : ∫ z : SpacetimeN r, ‖tens g z - tens (pre ⟨τ, hτt⟩) z‖ < ε / (B + 1) := by
      rwa [← dist_toL1, hpre' ⟨τ, hτt⟩]
    have hβ0 : 0 ≤ ∫ z : SpacetimeN r, ‖tens g z - tens (pre ⟨τ, hτt⟩) z‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have h2 : ‖osEmbed D (Finsupp.single (mcClassGen r αs n g) 1) -
        osEmbed D (Finsupp.single (mcClassGen r αs n (pre ⟨τ, hτt⟩)) 1)‖ ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt
        ((hnorm_le g (pre ⟨τ, hτt⟩)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hd.le 2) hB0)) hδB
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h2
  let ClassIdx : Type _ := Σ r : ℕ, (Fin r → ι) × ℕ
  have : Countable ClassIdx := inferInstance
  have hgen_sep : TopologicalSpace.IsSeparable
      (Set.range fun Q : MCPChain ι ↦ osEmbed D (Finsupp.single Q 1)) := by
    have hU : TopologicalSpace.IsSeparable
        (⋃ idx : ClassIdx, Set.range fun g : ClassT idx.1 idx.2.2 ↦
          osEmbed D (Finsupp.single (mcClassGen idx.1 idx.2.1 idx.2.2 g) 1)) :=
      TopologicalSpace.IsSeparable.iUnion fun idx ↦ hclass_sep idx.1 idx.2.1 idx.2.2
    refine hU.mono ?_
    rintro _ ⟨⟨r, ⟨αs, ⟨f, hex⟩⟩⟩, rfl⟩
    obtain ⟨n, hn⟩ := exists_class hex
    let idx₀ : ClassIdx := ⟨r, (αs, n)⟩
    let g₀ : ClassT idx₀.1 idx₀.2.2 := ⟨f, hn⟩
    exact Set.mem_iUnion.mpr ⟨idx₀, ⟨g₀, rfl⟩⟩
  have : TopologicalSpace.SeparableSpace (OSHilbert D) := by
    have hspan := hgen_sep.span (R := ℝ)
    have hrange : Set.range (osEmbed D) ⊆
        (Submodule.span ℝ (Set.range fun Q : MCPChain ι ↦ osEmbed D (Finsupp.single Q 1)) :
          Set (OSHilbert D)) := by
      rintro _ ⟨x, rfl⟩
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | single Q a =>
        have e : Finsupp.single Q a = a • Finsupp.single Q (1 : ℝ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [e, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Q, rfl⟩)
    exact ((denseRange_osEmbed D).mono hrange).isSeparable_iff.mp hspan
  exact separableSpace_cx

end MultiChannelPoincareAndOSData

end

end Aperanton.MultiChannelOSReconstruction4D
