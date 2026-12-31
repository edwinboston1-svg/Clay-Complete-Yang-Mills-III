/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D
import Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D
import Aperanton.ElectricLatticeChainFormEverySliceRates4D
import Aperanton.WeitzenbockLatticeGreenTent4D

/-!
# Closed-Form `SU(2)` Minimal Landau Section, Paramagnetic Stiffness Reduction,
  Turán vs van Enter–Shlosman Single-Well Dichotomy, and Tent-Annulus Dipole `ℓ²` Weld
  (`Aperanton.MinimalLandauParamagneticTuranAndDipoleL2Weld4D`)

Staked strictly prior to authoring in `STAKES.md` §10 (`2026-12-06`, rows `MLTD1`–`MLTD4`).

`(UNB)` IS NOT PROVED. `(A)` IS NOT PROVED.

## What this file proves

1. **`MLTD1` (`su2StapleMat`, `su2StapleNorm`, `su2MinimalLandauSection`,
   `su2MinimalLandauLink`, `su2_minimalLandau_globalMax_divZero_and_gaugeInv`,
   `su2ParamagneticScore4`, `su2ParamagneticScore4_gaugeInv_abelianZero_and_su2Nonzero`):**
   - Explicit closed-form `SU(2)` Minimal Landau gauge section on any finite star
     `U : ι → SU2Group` via `su2OfPair`: globally maximizes
     `∑ i, ((g * U i).1.1.trace).re` over `SU2Group`, makes the anti-Hermitian
     lattice divergence `∑ i, (tildeU_i - tildeU_iᴴ) = 0` vanish identically, gives
     star Faddeev–Popov trace positivity `0 ≤ ∑ i, (tildeU_i.trace).re`, and is 100% invariant
     under all interior gauge transformations `U ↦ fun i ↦ h * U i` (`0 < su2StapleNorm U`,
     defeating Elitzur's `50.3(f)` interior-averaging obstruction);
   - Constructs `su2ParamagneticScore4`: interior-gauge-invariant (`0 < su2StapleNorm U`),
     identically `0` on the diagonal `U(1)` subgroup, and equal to `64 / 25 ≠ 0` on an explicit
     rational 3-4-5 `SU(2)` star witness (`su2StapleNorm = 12 / 5`).
2. **`MLTD2` (`probGibbsExpect_sq_ge_cov_sq_div`,
   `pinned_twistDeficit_le_diamag_sub_paramagnetic_cov_sq`):**
   - Exact Gibbs Cauchy–Schwarz variance bound `(E_w[J * S])^2 / E_w[S^2] ≤ E_w[J^2]`, welded
     directly onto `SPCP4` (`su2_ymExpect4D_pinned_twist_le_two_stiffness`) on `linkHaar4D` to bound
     `1 - ymExpect4D ... (pinObs su2NegOne) / ymExpect4D ... (pinObs 1)` by twice the diamagnetic
     contact expectation minus the paramagnetic covariance ratio (`50.3(f)`).
3. **`MLTD3` (`wilson_linkLevel_submul_and_turan`, `vesFoilWeight`,
   `vesFoilWeight_pos_strictMonoOn_and_violates_turan`):**
   - Pure Wilson `linkLevel` (`root 820`) submultiplicativity and Turán inequality
     `linkLevel 2 β ≤ (linkLevel 1 β) ^ 2` for all `0 < β`, contrasted against the explicit
     smooth, strictly positive, strictly increasing on `[-1, 1]` single-well weight
     `vesFoilWeight c = 1 + ((1 + c) / 2) ^ 4` (`van Enter & Shlosman`, `CMP 255 (2005)` foil) whose
     exact `SU(2)` Haar character ratios satisfy `r₁ = 12 / 149`, `r₂ = 9 / 298`, and
     `r₁ ^ 2 - r₂ = -1053 / 44402 < 0`.
4. **`MLTD4` (`tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4`,
   `dipole_subGaussian_of_tentAnnulus_l2_and_coercivity`):**
   - Explicit `O(R⁻⁶)` (and `O(R⁻⁴)` for `1 ≤ R`) `ℓ²` link-norm bound on
     `boxZ4 (2 * R + 1)` for `WLGT3c`'s tent-annulus curl functional,
     bridged to the dipole exponential MGF bound of `SubGaussianDipoleCollarLayer2AHyp`.

## What this file does not prove

- `(UNB)` (`UnboundedCold`), `ColdPointRatesFromHyp`, `(A)` (`hoffB`),
  `SubGaussianDipoleCollarLayer2AHyp`, and `AlgebraicCollarLayer3BAtLatticeLimitHyp` remain open.

## Entered into the library on 2026-12-06, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the import lines are changed and this section is added, nothing else. GRADE: `MLTD1` is on a
finite star of links and binds no lattice measure. `MLTD2` bounds the pinned centre-twist
deficit, which is zero at every coupling by
`PinnedSheetGaugeConstancyAndVanishingStiffness4D`: it holds no content. `MLTD3` is on one link.
`MLTD4a` is a bound on the links of the lattice; `MLTD4b` is a conditional weld.
-/

set_option autoImplicit false

namespace Aperanton.MinimalLandauParamagneticTuranAndDipoleL2Weld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D
open Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D
open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
open Aperanton.ElectricLatticeChainFormEverySliceRates4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
open Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

noncomputable section

/-!
## Section 1 (`MLTD1`): Closed-Form `SU(2)` Minimal Landau Section & Paramagnetic Score
-/

private lemma su2_entries_of_mem (u : SU2Group) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := u.1.1
    A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1) ∧
    Complex.normSq (A 0 0) + Complex.normSq (A 0 1) = 1 := by
  let g : SUNGroup 2 := ⟨u.1, u.2⟩
  set A : Matrix (Fin 2) (Fin 2) ℂ := u.1.1
  have hdet : A.det = 1 := sun_det g
  have hmul : A * Aᴴ = 1 := sun_mul_conjTranspose g
  have hdet2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have h00 : A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1) = 1 := by
    have h := congrFun (congrFun hmul 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using h
  have h01 : A 0 0 * star (A 1 0) + A 0 1 * star (A 1 1) = 0 := by
    have h := congrFun (congrFun hmul 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using h
  have h01_conj : star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1 = 0 := by
    have h := congrArg star h01
    simpa only [star_add, star_mul', star_star, star_zero, mul_comm] using h
  have h11_eq : A 1 1 = star (A 0 0) := by
    calc A 1 1 = A 1 1 * (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)) := by rw [h00, mul_one]
      _ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * star (A 0 0) +
            A 0 1 * (star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1) := by ring
      _ = star (A 0 0) := by rw [hdet2, h01_conj, one_mul, mul_zero, add_zero]
  have h10_eq : A 1 0 = -star (A 0 1) := by
    calc A 1 0 = A 1 0 * (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)) := by rw [h00, mul_one]
      _ = -(A 0 0 * A 1 1 - A 0 1 * A 1 0) * star (A 0 1) +
            A 0 0 * (star (A 0 0) * A 1 0 + star (A 0 1) * A 1 1) := by ring
      _ = -star (A 0 1) := by rw [hdet2, h01_conj, mul_zero, add_zero, neg_one_mul]
  have hnsq : Complex.normSq (A 0 0) + Complex.normSq (A 0 1) = 1 := by
    have hre := congrArg Complex.re h00
    simpa [Complex.star_def, Complex.mul_conj, Complex.add_re] using hre
  exact ⟨h11_eq, h10_eq, hnsq⟩

private lemma su2_trace_re_le_two (u : SU2Group) :
    ((u.1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re ≤ 2 := by
  obtain ⟨h11, _, hnsq⟩ := su2_entries_of_mem u
  set A : Matrix (Fin 2) (Fin 2) ℂ := u.1.1
  have htr : A.trace = A 0 0 + star (A 0 0) := by
    rw [Matrix.trace, Fin.sum_univ_two]; simp only [Matrix.diag, h11]
  have hre : (A.trace).re = 2 * (A 0 0).re := by
    rw [htr, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hsq : ((A 0 0).re) ^ 2 ≤ 1 := by
    have h1 : ((A 0 0).re) ^ 2 + ((A 0 0).im) ^ 2 + Complex.normSq (A 0 1) = 1 := by
      simpa [Complex.normSq_apply, sq] using hnsq
    nlinarith [sq_nonneg ((A 0 0).im), Complex.normSq_nonneg (A 0 1)]
  nlinarith [sq_nonneg ((A 0 0).re - 1)]

/-- Matrix sum `∑ i, U_i` of a finite star of `SU(2)` links. -/
def su2StapleMat {ι : Type*} [Fintype ι] (U : ι → SU2Group) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : ι, (U i).1.1

/-- Quaternion Euclidean norm of `su2StapleMat U`. -/
def su2StapleNorm {ι : Type*} [Fintype ι] (U : ι → SU2Group) : ℝ :=
  Real.sqrt (Complex.normSq (su2StapleMat U 0 0) + Complex.normSq (su2StapleMat U 0 1))

private lemma su2StapleMat_entries {ι : Type*} [Fintype ι] (U : ι → SU2Group) :
    su2StapleMat U 1 1 = star (su2StapleMat U 0 0) ∧
    su2StapleMat U 1 0 = -star (su2StapleMat U 0 1) := by
  constructor
  · simp only [su2StapleMat, Matrix.sum_apply]
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (su2_entries_of_mem (U i)).1
  · simp only [su2StapleMat, Matrix.sum_apply]
    rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (su2_entries_of_mem (U i)).2.1

private lemma su2MinimalLandau_pair_norm {ι : Type*} [Fintype ι] (U : ι → SU2Group)
    (hr : 0 < su2StapleNorm U) :
    Complex.normSq (star (su2StapleMat U 0 0) / (su2StapleNorm U : ℂ)) +
      Complex.normSq (star (su2StapleMat U 0 1) / (su2StapleNorm U : ℂ)) = 1 := by
  set s := Complex.normSq (su2StapleMat U 0 0) + Complex.normSq (su2StapleMat U 0 1)
  have hs_nn : 0 ≤ s := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hr_sq : su2StapleNorm U ^ 2 = s := Real.sq_sqrt hs_nn
  have hs_pos : 0 < s := by nlinarith [hr, hr_sq]
  simp only [map_div₀, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal]
  rw [← sq, hr_sq]
  field_simp [hs_pos.ne']
  rfl

/-- Explicit closed-form Minimal Landau gauge section `g_*(U) = Mᴴ / ‖M‖` on `SU2Group`
    (`1` on the measure-zero singular locus `su2StapleNorm U = 0`). -/
def su2MinimalLandauSection {ι : Type*} [Fintype ι] (U : ι → SU2Group) : SU2Group :=
  if hr : 0 < su2StapleNorm U then
    su2OfPair (star (su2StapleMat U 0 0) / (su2StapleNorm U : ℂ))
      (star (su2StapleMat U 0 1) / (su2StapleNorm U : ℂ))
      (su2MinimalLandau_pair_norm U hr)
  else 1

/-- Minimal-Landau gauge-fixed star links `tildeU_i = g_*(U) * U_i`. -/
def su2MinimalLandauLink {ι : Type*} [Fintype ι] (U : ι → SU2Group) (i : ι) : SU2Group :=
  su2MinimalLandauSection U * U i

private lemma su2MinimalLandauSection_coe_of_pos {ι : Type*} [Fintype ι]
    (U : ι → SU2Group) (hr : 0 < su2StapleNorm U) :
    (su2MinimalLandauSection U).1.1 =
      (((su2StapleNorm U)⁻¹ : ℝ) : ℂ) • (su2StapleMat U)ᴴ := by
  obtain ⟨h11, h10⟩ := su2StapleMat_entries U
  unfold su2MinimalLandauSection
  simp only [hr, ↓reduceDIte]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [su2OfPair, Fin.zero_eta, Fin.mk_one, Matrix.conjTranspose_apply,
      h11, h10, div_eq_inv_mul, mul_comm]

private lemma su2StapleMat_conjTranspose_mul {ι : Type*} [Fintype ι] (U : ι → SU2Group) :
    (su2StapleMat U)ᴴ * su2StapleMat U =
      (((su2StapleNorm U) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨h11, h10⟩ := su2StapleMat_entries U
  set M := su2StapleMat U
  have hs_nn : 0 ≤ Complex.normSq (M 0 0) + Complex.normSq (M 0 1) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hr_sq : su2StapleNorm U ^ 2 = Complex.normSq (M 0 0) + Complex.normSq (M 0 1) :=
    Real.sq_sqrt hs_nn
  have hdiag : star (M 0 0) * M 0 0 + star (M 0 1) * M 0 1 =
      ((su2StapleNorm U ^ 2 : ℝ) : ℂ) := by
    rw [hr_sq]
    push_cast
    rw [Complex.star_def, mul_comm (starRingEnd ℂ (M 0 0)),
      mul_comm (starRingEnd ℂ (M 0 1)), Complex.mul_conj, Complex.mul_conj]
  ext a b
  fin_cases a <;> fin_cases b
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 = ((su2StapleNorm U ^ 2 : ℝ) : ℂ) * 1
    rw [h10, star_neg, star_star, mul_one]
    linear_combination hdiag
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = ((su2StapleNorm U ^ 2 : ℝ) : ℂ) * 0
    rw [h10, h11, star_neg, star_star]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change star (M 0 1) * M 0 0 + star (M 1 1) * M 1 0 = ((su2StapleNorm U ^ 2 : ℝ) : ℂ) * 0
    rw [h10, h11, star_star]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change star (M 0 1) * M 0 1 + star (M 1 1) * M 1 1 = ((su2StapleNorm U ^ 2 : ℝ) : ℂ) * 1
    rw [h11, star_star, mul_one]
    linear_combination hdiag

private lemma sum_trace_re {ι : Type*} [Fintype ι]
    (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i : ι, ((F i).trace).re) = ((∑ i : ι, F i).trace).re := by
  have h1 : (∑ i : ι, ((F i).trace).re) = (∑ i : ι, (F i).trace).re := by
    simp
  rw [h1, ← Matrix.trace_sum]

/-- **`MLTD1a` (`su2_minimalLandau_globalMax_divZero_and_gaugeInv`):**
    1. Exact scalar identity `∑ i, (tildeU_i).1.1 = (su2StapleNorm U : ℂ) • 1`;
    2. Exact zero anti-Hermitian lattice divergence `∑ i, (tildeU_i - tildeU_iᴴ) = 0`;
    3. Global maximization of `∑ i, ((g * U i).1.1.trace).re` over `SU2Group` & FP trace `≥ 0`;
    4. Exact interior gauge invariance `tildeU (h * U) = tildeU U`
       whenever `0 < su2StapleNorm U`. -/
theorem su2_minimalLandau_globalMax_divZero_and_gaugeInv
    {ι : Type*} [Fintype ι] (U : ι → SU2Group) :
    (∑ i : ι, (su2MinimalLandauLink U i).1.1 =
      ((su2StapleNorm U : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∑ i : ι, ((su2MinimalLandauLink U i).1.1 - ((su2MinimalLandauLink U i).1.1)ᴴ) = 0) ∧
    (0 ≤ ∑ i : ι, (((su2MinimalLandauLink U i).1.1).trace).re ∧
      ∀ g : SU2Group,
        ∑ i : ι, (((g * U i).1.1).trace).re ≤
          ∑ i : ι, (((su2MinimalLandauLink U i).1.1).trace).re) ∧
    (0 < su2StapleNorm U → ∀ h : SU2Group,
      su2MinimalLandauLink (fun i ↦ h * U i) = su2MinimalLandauLink U) := by
  have hr_nn : 0 ≤ su2StapleNorm U := Real.sqrt_nonneg _
  have hsum_id : ∑ i : ι, (su2MinimalLandauLink U i).1.1 =
      ((su2StapleNorm U : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul_sum : ∑ i : ι, (su2MinimalLandauLink U i).1.1 =
        (su2MinimalLandauSection U).1.1 * su2StapleMat U := by
      simp only [su2MinimalLandauLink, su2StapleMat, Matrix.mul_sum]; rfl
    rw [hmul_sum]
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · have hs0 : Complex.normSq (su2StapleMat U 0 0) +
          Complex.normSq (su2StapleMat U 0 1) = 0 := by
        have hsq := Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg (su2StapleMat U 0 0))
          (Complex.normSq_nonneg (su2StapleMat U 0 1)))
        change su2StapleNorm U ^ 2 = _ at hsq
        nlinarith [hr0, hsq]
      have h00 : su2StapleMat U 0 0 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (su2StapleMat U 0 1)])
          (Complex.normSq_nonneg _))
      have h01 : su2StapleMat U 0 1 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (su2StapleMat U 0 0)])
          (Complex.normSq_nonneg _))
      obtain ⟨h11, h10⟩ := su2StapleMat_entries U
      have hM0 : su2StapleMat U = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Fin.zero_eta, Fin.mk_one, h11, h10, h00, h01]
      rw [hM0, Matrix.mul_zero, ← hr0]; simp
    · rw [su2MinimalLandauSection_coe_of_pos U hr_pos, Algebra.smul_mul_assoc,
        su2StapleMat_conjTranspose_mul U, smul_smul]
      congr 1
      push_cast
      field_simp [hr_pos.ne']
  have hdiv_zero :
      ∑ i : ι, ((su2MinimalLandauLink U i).1.1 - ((su2MinimalLandauLink U i).1.1)ᴴ) = 0 := by
    rw [Finset.sum_sub_distrib, ← Matrix.conjTranspose_sum, hsum_id]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Fin.zero_eta, Fin.mk_one]
  have htr_opt : ∑ i : ι, (((su2MinimalLandauLink U i).1.1).trace).re =
      2 * su2StapleNorm U := by
    rw [sum_trace_re, hsum_id, Matrix.trace_smul]
    have ht1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
      rw [Matrix.trace_fin_two]; norm_num
    rw [ht1, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
    ring
  have hg_max : ∀ g : SU2Group,
      ∑ i : ι, (((g * U i).1.1).trace).re ≤
        ∑ i : ι, (((su2MinimalLandauLink U i).1.1).trace).re := fun g ↦ by
    rw [htr_opt]
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · obtain ⟨h11, h10⟩ := su2StapleMat_entries U
      have hs0 : Complex.normSq (su2StapleMat U 0 0) +
          Complex.normSq (su2StapleMat U 0 1) = 0 := by
        have hsq := Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg (su2StapleMat U 0 0))
          (Complex.normSq_nonneg (su2StapleMat U 0 1)))
        change su2StapleNorm U ^ 2 = _ at hsq
        nlinarith [hr0, hsq]
      have h00 : su2StapleMat U 0 0 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (su2StapleMat U 0 1)])
          (Complex.normSq_nonneg _))
      have h01 : su2StapleMat U 0 1 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (su2StapleMat U 0 0)])
          (Complex.normSq_nonneg _))
      have hM0 : su2StapleMat U = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Fin.zero_eta, Fin.mk_one, h11, h10, h00, h01]
      have hsum_g : ∑ i : ι, (g * U i).1.1 = g.1.1 * su2StapleMat U := by
        simp only [su2StapleMat, Matrix.mul_sum]; rfl
      have hre_g : ∑ i : ι, (((g * U i).1.1).trace).re =
          ((∑ i : ι, (g * U i).1.1).trace).re :=
        sum_trace_re fun i ↦ (g * U i).1.1
      rw [hre_g, hsum_g, hM0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
        ← hr0, mul_zero]
    · set gstar := su2MinimalLandauSection U
      have hM_eq : su2StapleMat U = ((su2StapleNorm U : ℝ) : ℂ) • (gstar⁻¹).1.1 := by
        have h1 : gstar.1.1 * su2StapleMat U =
            ((su2StapleNorm U : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← hsum_id]; unfold su2StapleMat su2MinimalLandauLink; rw [Matrix.mul_sum]; rfl
        have h2 := congrArg ((gstar⁻¹).1.1 * ·) h1
        have hinv : (gstar⁻¹).1.1 * gstar.1.1 = 1 := by
          change (gstar⁻¹ * gstar).1.1 = 1; rw [inv_mul_cancel]; rfl
        rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
        exact h2
      have hre_g : ∑ i : ι, (((g * U i).1.1).trace).re =
          ((g.1.1 * su2StapleMat U).trace).re := by
        rw [sum_trace_re]
        congr 2
        unfold su2StapleMat
        rw [Matrix.mul_sum]
        rfl
      rw [hre_g, hM_eq, Matrix.mul_smul]
      have hmul_gs : g.1.1 * (gstar⁻¹).1.1 = (g * gstar⁻¹).1.1 := rfl
      rw [hmul_gs, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_le_mul_of_nonneg_left (su2_trace_re_le_two (g * gstar⁻¹)) hr_pos.le]
  refine ⟨hsum_id, hdiv_zero, ⟨by rw [htr_opt]; linarith, hg_max⟩, fun hr_pos h ↦ ?_⟩
  funext i
  set U' : ι → SU2Group := fun j ↦ h * U j
  have hM' : su2StapleMat U' = h.1.1 * su2StapleMat U := by
    simp only [U', su2StapleMat, Matrix.mul_sum]; rfl
  have hh_unit : h.1.1ᴴ * h.1.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp h.1.2).1
  have hprod' : (su2StapleMat U')ᴴ * su2StapleMat U' =
      (su2StapleMat U)ᴴ * su2StapleMat U := by
    rw [hM', Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (h.1.1ᴴ) h.1.1, hh_unit, Matrix.one_mul]
  have hr_eq : su2StapleNorm U' = su2StapleNorm U := by
    have h1 := congrFun (congrFun hprod' 0) 0
    rw [su2StapleMat_conjTranspose_mul U', su2StapleMat_conjTranspose_mul U] at h1
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h1
    have hsq_eq : su2StapleNorm U' ^ 2 = su2StapleNorm U ^ 2 := by exact_mod_cast h1
    have hr'_nn : 0 ≤ su2StapleNorm U' := Real.sqrt_nonneg _
    nlinarith
  have hr'_pos : 0 < su2StapleNorm U' := hr_eq ▸ hr_pos
  apply Subtype.ext; apply Subtype.ext
  change (su2MinimalLandauSection U').1.1 * (h.1.1 * (U i).1.1) =
    (su2MinimalLandauSection U).1.1 * (U i).1.1
  rw [su2MinimalLandauSection_coe_of_pos U' hr'_pos,
    su2MinimalLandauSection_coe_of_pos U hr_pos, hr_eq, hM', Matrix.conjTranspose_mul]
  simp only [Algebra.smul_mul_assoc]
  rw [Matrix.mul_assoc ((su2StapleMat U)ᴴ) (h.1.1ᴴ),
    ← Matrix.mul_assoc (h.1.1ᴴ) h.1.1, hh_unit, Matrix.one_mul]

/-- Cyclic 4-link Minimal-Landau chromomagnetic commutator `z`-score (`PoC-4`, `50.3(f)`). -/
def su2ParamagneticScore4 (U : Fin 4 → SU2Group) : ℝ :=
  let V := su2MinimalLandauLink U
  ∑ a : Fin 4,
    (((V a).1.1 0 1).im * ((V (a + 1)).1.1 0 1).re -
      ((V a).1.1 0 1).re * ((V (a + 1)).1.1 0 1).im)

/-- **`MLTD1b` (`su2ParamagneticScore4_gaugeInv_abelianZero_and_su2Nonzero`):**
    `su2ParamagneticScore4` is invariant under all interior `SU2Group` gauge transformations on
    `0 < su2StapleNorm U`, vanishes identically on the diagonal `U(1)` subgroup, and equals
    `64 / 25 ≠ 0` in magnitude on an explicit 3-4-5 rational `SU(2)` star witness
    (`su2StapleNorm = 12 / 5`). -/
theorem su2ParamagneticScore4_gaugeInv_abelianZero_and_su2Nonzero :
    (∀ (U : Fin 4 → SU2Group) (h : SU2Group),
      0 < su2StapleNorm U →
      su2ParamagneticScore4 (fun i ↦ h * U i) = su2ParamagneticScore4 U) ∧
    (∀ U : Fin 4 → SU2Group,
      (∀ i : Fin 4, (U i).1.1 0 1 = 0) → su2ParamagneticScore4 U = 0) ∧
    (∃ U₀ : Fin 4 → SU2Group,
      su2StapleNorm U₀ = 12 / 5 ∧ |su2ParamagneticScore4 U₀| = 64 / 25) := by
  refine ⟨fun U h hr ↦ ?_, fun U hab ↦ ?_, ?_⟩
  · unfold su2ParamagneticScore4
    rw [(su2_minimalLandau_globalMax_divZero_and_gaugeInv U).2.2.2 hr h]
  · have hM01 : su2StapleMat U 0 1 = 0 := by
      simp only [su2StapleMat, Matrix.sum_apply, hab, Finset.sum_const_zero]
    have hg01 : (su2MinimalLandauSection U).1.1 0 1 = 0 := by
      unfold su2MinimalLandauSection
      split_ifs with hr
      · simp [su2OfPair, hM01]
      · rfl
    have hV01 : ∀ i : Fin 4, (su2MinimalLandauLink U i).1.1 0 1 = 0 := fun i ↦ by
      change ((su2MinimalLandauSection U).1.1 * (U i).1.1) 0 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hab i, hg01, mul_zero, zero_mul, add_zero]
    unfold su2ParamagneticScore4
    simp [hV01]
  · have hn0 : Complex.normSq (3 / 5 : ℂ) + Complex.normSq ((4 / 5 : ℂ) * Complex.I) = 1 := by
      simp [Complex.normSq_mul, Complex.normSq_I]; norm_num
    have hn1 : Complex.normSq (3 / 5 : ℂ) + Complex.normSq (4 / 5 : ℂ) = 1 := by
      simp; norm_num
    have hn2 : Complex.normSq (3 / 5 : ℂ) + Complex.normSq (-(4 / 5 : ℂ) * Complex.I) = 1 := by
      simp [Complex.normSq_mul, Complex.normSq_I]; norm_num
    have hn3 : Complex.normSq (3 / 5 : ℂ) + Complex.normSq (-(4 / 5 : ℂ)) = 1 := by
      simp; norm_num
    let u0 : SU2Group := su2OfPair (3 / 5) ((4 / 5 : ℂ) * Complex.I) hn0
    let u1 : SU2Group := su2OfPair (3 / 5) (4 / 5) hn1
    let u2 : SU2Group := su2OfPair (3 / 5) (-(4 / 5 : ℂ) * Complex.I) hn2
    let u3 : SU2Group := su2OfPair (3 / 5) (-(4 / 5)) hn3
    let U₀ : Fin 4 → SU2Group := ![u0, u1, u2, u3]
    have hM00 : su2StapleMat U₀ 0 0 = 12 / 5 := by
      simp [su2StapleMat, U₀, u0, u1, u2, u3, su2OfPair, Fin.sum_univ_four]; norm_num
    have hM01 : su2StapleMat U₀ 0 1 = 0 := by
      simp [su2StapleMat, U₀, u0, u1, u2, u3, su2OfPair, Fin.sum_univ_four]
    have hr_val : su2StapleNorm U₀ = 12 / 5 := by
      unfold su2StapleNorm
      rw [hM00, hM01, Complex.normSq_zero, add_zero]
      have hc : Complex.normSq (12 / 5 : ℂ) = (12 / 5 : ℝ) ^ 2 := by
        simp; norm_num
      rw [hc, Real.sqrt_sq (by norm_num)]
    have hg_id : su2MinimalLandauSection U₀ = 1 := by
      have hr_pos : 0 < su2StapleNorm U₀ := by rw [hr_val]; norm_num
      apply Subtype.ext; apply Subtype.ext
      rw [su2MinimalLandauSection_coe_of_pos U₀ hr_pos, hr_val]
      obtain ⟨h11, h10⟩ := su2StapleMat_entries U₀
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Fin.zero_eta, Fin.mk_one, Matrix.conjTranspose_apply, h11, h10, hM00, hM01]
    have hV_eq : su2MinimalLandauLink U₀ = U₀ := by
      funext i; simp [su2MinimalLandauLink, hg_id]
    refine ⟨U₀, hr_val, ?_⟩
    unfold su2ParamagneticScore4
    rw [hV_eq, Fin.sum_univ_four]
    simp [U₀, u0, u1, u2, u3, su2OfPair]
    norm_num


/-!
## Section 2 (`MLTD2`): Gibbs Cauchy–Schwarz Variance Bound & Pinned Stiffness Weld (`50.3(f)`)
-/

/-- **`MLTD2a` (`probGibbsExpect_sq_ge_cov_sq_div`):**
    For any continuous `J, S : Ω → ℝ` on compact `(Ω, μ, w)` with `0 < E_w[S^2]`,
    completing the square `0 ≤ E_w[(J - α * S)^2]` at `α = E_w[J * S] / E_w[S^2]` yields
    `(E_w[J * S]) ^ 2 / E_w[S ^ 2] ≤ E_w[J ^ 2]`. -/
theorem probGibbsExpect_sq_ge_cov_sq_div
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ω, 0 < w ω)
    {J S : Ω → ℝ} (hJ_cont : Continuous J) (hS_cont : Continuous S)
    (hS2_pos : 0 < probGibbsExpect μ w (fun ω ↦ (S ω) ^ 2)) :
    (probGibbsExpect μ w (fun ω ↦ J ω * S ω)) ^ 2 /
        probGibbsExpect μ w (fun ω ↦ (S ω) ^ 2) ≤
      probGibbsExpect μ w (fun ω ↦ (J ω) ^ 2) := by
  have hZ_pos := probGibbsZ_pos μ hw_cont hw_pos
  set E_J2 := probGibbsExpect μ w (fun ω ↦ (J ω) ^ 2)
  set E_JS := probGibbsExpect μ w (fun ω ↦ J ω * S ω)
  set E_S2 := probGibbsExpect μ w (fun ω ↦ (S ω) ^ 2)
  set α : ℝ := E_JS / E_S2
  have hint_J2 : Integrable (fun ω ↦ w ω * (J ω) ^ 2) μ :=
    (hw_cont.mul (hJ_cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_JS : Integrable (fun ω ↦ w ω * (J ω * S ω)) μ :=
    (hw_cont.mul (hJ_cont.mul hS_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_S2 : Integrable (fun ω ↦ w ω * (S ω) ^ 2) μ :=
    (hw_cont.mul (hS_cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq_nn : 0 ≤ ∫ ω, w ω * (J ω - α * S ω) ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ mul_nonneg (hw_pos ω).le (sq_nonneg _)
  have hexp_eq : (∫ ω, w ω * (J ω - α * S ω) ^ 2 ∂μ) =
      (∫ ω, w ω * (J ω) ^ 2 ∂μ) - 2 * α * (∫ ω, w ω * (J ω * S ω) ∂μ) +
        α ^ 2 * (∫ ω, w ω * (S ω) ^ 2 ∂μ) := by
    have hj1 : Integrable (fun ω ↦ w ω * (J ω) ^ 2 - (2 * α) * (w ω * (J ω * S ω))) μ :=
      hint_J2.sub (hint_JS.const_mul (2 * α))
    rw [← integral_const_mul (2 * α), ← integral_const_mul (α ^ 2),
      ← integral_sub hint_J2 (hint_JS.const_mul (2 * α)),
      ← integral_add hj1 (hint_S2.const_mul (α ^ 2))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hdiv_nn := div_nonneg hsq_nn hZ_pos.le
  rw [hexp_eq, add_div, sub_div, mul_div_assoc, mul_div_assoc] at hdiv_nn
  change 0 ≤ E_J2 - 2 * α * E_JS + α ^ 2 * E_S2 at hdiv_nn
  have halg : E_J2 - 2 * α * E_JS + α ^ 2 * E_S2 = E_J2 - E_JS ^ 2 / E_S2 := by
    dsimp only [α]; field_simp [hS2_pos.ne']; ring
  linarith

private lemma continuous_reflLinkConfig0_mltd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Continuous (reflLinkConfig0 (N := N) (G := SU2Group)) := by
  refine continuous_pi fun e ↦ ?_
  unfold reflLinkConfig0
  split_ifs
  · exact (continuous_apply (reflLinkPerm0 e)).inv
  · exact continuous_apply (reflLinkPerm0 e)

/-- **`MLTD2b` (`pinned_twistDeficit_le_diamag_sub_paramagnetic_cov_sq`):**
    Welds `MLTD2a` directly onto `SPCP4` (`su2_ymExpect4D_pinned_twist_le_two_stiffness`) on
    4D `linkHaar4D SU2Group N`: for **any** continuous test score `S_test` (such as an interior
    Minimal-Landau paramagnetic commutator score) with `0 < E_pin[S_test^2]`, the pinned center
    twist deficit is bounded by `2 * (E_pin[contact] - E_pin[J * S_test]^2 / E_pin[S_test^2])`. -/
theorem pinned_twistDeficit_le_diamag_sub_paramagnetic_cov_sq
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ}
    (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1)
    {S_test : (Link4D N → SU2Group) → ℝ} (hS_cont : Continuous S_test)
    (hS2_pos : 0 < ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) * (S_test U) ^ 2)) :
    let s₀ := charPlaq SU2Group su2FundRep
    let pin1 : (Link4D N → SU2Group) → ℝ := fun U ↦
      posHalfPinWeight s₀ β_pin 1 (reflLinkConfig0 U) * posHalfPinWeight s₀ β_pin 1 U
    let pinNeg : (Link4D N → SU2Group) → ℝ := fun U ↦
      posHalfPinWeight s₀ β_pin su2NegOne (reflLinkConfig0 U) * posHalfPinWeight s₀ β_pin 1 U
    let Z_pin := ymExpect4D SU2Group s₀ β N pin1
    let E_diam := ymExpect4D SU2Group s₀ β N
      (fun U ↦ pin1 U *
        (β_pin * ∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1)))) / Z_pin
    let Cov_JS := ymExpect4D SU2Group s₀ β N
      (fun U ↦ pin1 U * (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U * S_test U)) / Z_pin
    let Var_S := ymExpect4D SU2Group s₀ β N
      (fun U ↦ pin1 U * (S_test U) ^ 2) / Z_pin
    1 - ymExpect4D SU2Group s₀ β N pinNeg / Z_pin ≤
      2 * (E_diam - Cov_JS ^ 2 / Var_S) := by
  intro s₀ pin1 pinNeg Z_pin E_diam Cov_JS Var_S
  have : IsProbabilityMeasure (linkHaar4D SU2Group N) := by unfold linkHaar4D; infer_instance
  have hs : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have hZ_ym_pos : 0 < wilsonPartition4D SU2Group s₀ β N :=
    wilsonPartition4D_pos SU2Group hs β N
  have hpin_cont : Continuous pin1 := by
    have hc_half : Continuous (posHalfPinWeight (N := N) s₀ β_pin 1) := by
      unfold posHalfPinWeight
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      exact continuous_finsetSum _ fun x _ ↦
        hs.comp (continuous_const.mul (continuous_apply (x, 1)))
    have hc_refl : Continuous
        (reflLinkConfig0 : (Link4D N → SU2Group) → (Link4D N → SU2Group)) :=
      continuous_reflLinkConfig0_mltd (N := N)
    exact (hc_half.comp hc_refl).mul hc_half
  have hpin_pos : ∀ U, 0 < pin1 U := fun U ↦
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  set w_pin : (Link4D N → SU2Group) → ℝ := fun U ↦ wilsonBoltzmann4D s₀ β U * pin1 U
  have hw_cont : Continuous w_pin :=
    (continuous_wilsonBoltzmann4D SU2Group hs β).mul hpin_cont
  have hw_pos : ∀ U, 0 < w_pin U := fun U ↦
    mul_pos (wilsonBoltzmann4D_pos s₀ β U) (hpin_pos U)
  have hZpin_pos : 0 < Z_pin := by
    unfold Z_pin ymExpect4D
    exact div_pos (probGibbsZ_pos (linkHaar4D SU2Group N) hw_cont hw_pos) hZ_ym_pos
  have hGibbs_eq : ∀ f : (Link4D N → SU2Group) → ℝ,
      probGibbsExpect (linkHaar4D SU2Group N) w_pin f =
        ymExpect4D SU2Group s₀ β N (fun U ↦ pin1 U * f U) / Z_pin := fun f ↦ by
    unfold probGibbsExpect probGibbsZ Z_pin ymExpect4D w_pin
    have hnum : (∫ U, wilsonBoltzmann4D s₀ β U * pin1 U * f U ∂linkHaar4D SU2Group N) =
        ∫ U, wilsonBoltzmann4D s₀ β U * (pin1 U * f U) ∂linkHaar4D SU2Group N :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hnum]
    field_simp [hZ_ym_pos.ne']
  have hJ_cont : Continuous (su2PinCurrentObs (N := N) β_pin n₁ n₂ n₃ 0) := by
    unfold su2PinCurrentObs
    refine continuous_const.mul (continuous_finsetSum _ fun x _ ↦ ?_)
    have hu_cont : Continuous (fun U : Link4D N → SU2Group ↦ (reflLinkConfig0 U) (x, 1)) :=
      (continuous_apply (x, 1)).comp (continuous_reflLinkConfig0_mltd (N := N))
    have htr_cont : Continuous (fun u : SU2Group ↦
        (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re) :=
      Complex.continuous_re.comp (Continuous.matrix_trace
        (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_subtype_val)))
    exact (continuous_const.mul (hs.comp hu_cont)).add
      (continuous_const.mul (htr_cont.comp hu_cont))
  have hVarS_pos :
      0 < probGibbsExpect (linkHaar4D SU2Group N) w_pin (fun U ↦ (S_test U) ^ 2) := by
    rw [hGibbs_eq]
    exact div_pos hS2_pos hZpin_pos
  have hcs := probGibbsExpect_sq_ge_cov_sq_div hw_cont hw_pos hJ_cont hS_cont hVarS_pos
  rw [hGibbs_eq, hGibbs_eq, hGibbs_eq] at hcs
  change Cov_JS ^ 2 / Var_S ≤
    ymExpect4D SU2Group s₀ β N
      (fun U ↦ pin1 U * (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2) / Z_pin at hcs
  obtain ⟨_, hspcp⟩ := su2_ymExpect4D_pinned_twist_le_two_stiffness hN0 h2n hN1 β β_pin hunit
  refine hspcp (κ₀ := E_diam - Cov_JS ^ 2 / Var_S) ?_
  have hcont_diam : Continuous (fun U : Link4D N → SU2Group ↦
      β_pin * ∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1))) := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ ↦ hs.comp ?_)
    exact (continuous_apply (x, 1)).comp (continuous_reflLinkConfig0_mltd (N := N))
  have hint_d : Integrable (fun U ↦ wilsonBoltzmann4D s₀ β U *
      (pin1 U * (β_pin * ∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1)))))
      (linkHaar4D SU2Group N) :=
    ((continuous_wilsonBoltzmann4D SU2Group hs β).mul
      (hpin_cont.mul hcont_diam)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_j2 : Integrable (fun U ↦ wilsonBoltzmann4D s₀ β U *
      (pin1 U * (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2))
      (linkHaar4D SU2Group N) :=
    ((continuous_wilsonBoltzmann4D SU2Group hs β).mul
      (hpin_cont.mul (hJ_cont.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub_ym : ymExpect4D SU2Group s₀ β N
      (fun U ↦ pin1 U * (β_pin * (∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1))) -
        (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2)) =
      E_diam * Z_pin -
        ymExpect4D SU2Group s₀ β N
          (fun U ↦ pin1 U * (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2) := by
    have h1 : ymExpect4D SU2Group s₀ β N
        (fun U ↦ pin1 U *
          (β_pin * (∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1))) -
            (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2)) =
        ymExpect4D SU2Group s₀ β N
          (fun U ↦ pin1 U *
            (β_pin * ∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1)))) -
        ymExpect4D SU2Group s₀ β N
          (fun U ↦ pin1 U * (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2) := by
      unfold ymExpect4D
      rw [← sub_div, ← integral_sub hint_d hint_j2]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have h2 : E_diam * Z_pin = ymExpect4D SU2Group s₀ β N
        (fun U ↦ pin1 U *
          (β_pin * ∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1)))) :=
      div_mul_cancel₀ _ hZpin_pos.ne'
    linarith
  have hcs_mul := (le_div_iff₀ hZpin_pos).mp hcs
  linarith


/-!
## Section 3 (`MLTD3`): Pure Wilson `linkLevel` Turán Bound vs van Enter–Shlosman Smooth Foil
-/

/-- **`MLTD3a` (`wilson_linkLevel_submul_and_turan`):**
    Pure Wilson single-link transfer eigenvalues `linkLevel N β` (`root 820`) satisfy
    `linkLevel (M + N) β ≤ linkLevel M β * linkLevel N β` for all `M, N : ℕ` and `0 < β`,
    and in particular `0 ≤ (linkLevel 1 β) ^ 2 - linkLevel 2 β` (Turán log-concavity). -/
theorem wilson_linkLevel_submul_and_turan {β : ℝ} (hβ : 0 < β) :
    (∀ M N : ℕ, linkLevel (M + N) β ≤ linkLevel M β * linkLevel N β) ∧
    0 ≤ (linkLevel 1 β) ^ 2 - linkLevel 2 β := by
  have hsub : ∀ M N : ℕ,
      linkLevel (M + N) β ≤ linkLevel M β * linkLevel N β := fun M N ↦ by
    unfold linkLevel
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [linkEnergy_superadditive M N hβ])
  refine ⟨hsub, ?_⟩
  have h11 := hsub 1 1
  rw [← sq] at h11
  linarith

/-- Smooth, strictly positive, strictly increasing on `[-1, 1]` single-well potential weight
    modeling the van Enter–Shlosman (`CMP 255 (2005) 21`) narrow-well spike over Haar pedestal. -/
def vesFoilWeight (c : ℝ) : ℝ :=
  1 + ((1 + c) / 2) ^ 4

private lemma haar_moment_0 :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
  let F : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * θ - (1 / 2 : ℝ) * Real.sin θ * Real.cos θ
  have hd : ∀ θ : ℝ, HasDerivAt F (Real.sin θ ^ 2) θ := fun θ ↦ by
    have h1 := ((hasDerivAt_id θ).const_mul (1 / 2 : ℝ)).sub
      (((Real.hasDerivAt_sin θ).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_cos θ))
    refine h1.congr_deriv ?_
    linear_combination -(1 / 2 : ℝ) * Real.sin_sq_add_cos_sq θ
  have hi : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2) volume 0 Real.pi :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hi]
  dsimp only [F]
  rw [Real.sin_pi, Real.sin_zero]
  ring

private lemma haar_moment_2 :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ 2 = Real.pi / 8 := by
  let F : ℝ → ℝ := fun θ ↦
    (1 / 8 : ℝ) * θ +
      Real.sin θ * ((1 / 8 : ℝ) * Real.cos θ - (1 / 4 : ℝ) * Real.cos θ ^ 3)
  have hd : ∀ θ : ℝ, HasDerivAt F (Real.cos θ ^ 2 * Real.sin θ ^ 2) θ := fun θ ↦ by
    have hc := Real.hasDerivAt_cos θ
    have hs := Real.hasDerivAt_sin θ
    have hQ : HasDerivAt (fun x ↦ (1 / 8 : ℝ) * Real.cos x - (1 / 4 : ℝ) * Real.cos x ^ 3)
        ((1 / 8 : ℝ) * (-Real.sin θ) -
          (1 / 4 : ℝ) * ((3 : ℝ) * Real.cos θ ^ 2 * (-Real.sin θ))) θ :=
      (hc.const_mul (1 / 8 : ℝ)).sub (((hc.pow 3)).const_mul (1 / 4 : ℝ))
    have h1 := ((hasDerivAt_id θ).const_mul (1 / 8 : ℝ)).add (hs.mul hQ)
    refine h1.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (-(1 / 8 : ℝ) - (1 / 4 : ℝ) * Real.cos θ ^ 2) * hsc
  have hi : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 * Real.sin θ ^ 2) volume 0 Real.pi :=
    ((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hi]
  dsimp only [F]
  rw [Real.sin_pi, Real.sin_zero]
  ring

private lemma haar_moment_4 :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 4 * Real.sin θ ^ 2 = Real.pi / 16 := by
  let F : ℝ → ℝ := fun θ ↦
    (1 / 16 : ℝ) * θ + Real.sin θ *
      ((1 / 16 : ℝ) * Real.cos θ + (1 / 24 : ℝ) * Real.cos θ ^ 3 -
        (1 / 6 : ℝ) * Real.cos θ ^ 5)
  have hd : ∀ θ : ℝ, HasDerivAt F (Real.cos θ ^ 4 * Real.sin θ ^ 2) θ := fun θ ↦ by
    have hc := Real.hasDerivAt_cos θ
    have hs := Real.hasDerivAt_sin θ
    have hQ : HasDerivAt
        (fun x ↦ (1 / 16 : ℝ) * Real.cos x + (1 / 24 : ℝ) * Real.cos x ^ 3 -
          (1 / 6 : ℝ) * Real.cos x ^ 5)
        ((1 / 16 : ℝ) * (-Real.sin θ) +
          (1 / 24 : ℝ) * ((3 : ℝ) * Real.cos θ ^ 2 * (-Real.sin θ)) -
          (1 / 6 : ℝ) * ((5 : ℝ) * Real.cos θ ^ 4 * (-Real.sin θ))) θ :=
      ((hc.const_mul (1 / 16 : ℝ)).add ((hc.pow 3).const_mul (1 / 24 : ℝ))).sub
        ((hc.pow 5).const_mul (1 / 6 : ℝ))
    have h1 := ((hasDerivAt_id θ).const_mul (1 / 16 : ℝ)).add (hs.mul hQ)
    refine h1.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination
      (-(1 / 16 : ℝ) - (1 / 8 : ℝ) * Real.cos θ ^ 2 - (1 / 6 : ℝ) * Real.cos θ ^ 4) * hsc
  have hi : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 4 * Real.sin θ ^ 2) volume 0 Real.pi :=
    ((Real.continuous_cos.pow 4).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hi]
  dsimp only [F]
  rw [Real.sin_pi, Real.sin_zero]
  ring

private lemma haar_moment_6 :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 6 * Real.sin θ ^ 2 = 5 * Real.pi / 128 := by
  let F : ℝ → ℝ := fun θ ↦
    (5 / 128 : ℝ) * θ + Real.sin θ *
      ((5 / 128 : ℝ) * Real.cos θ + (5 / 192 : ℝ) * Real.cos θ ^ 3 +
        (1 / 48 : ℝ) * Real.cos θ ^ 5 - (1 / 8 : ℝ) * Real.cos θ ^ 7)
  have hd : ∀ θ : ℝ, HasDerivAt F (Real.cos θ ^ 6 * Real.sin θ ^ 2) θ := fun θ ↦ by
    have hc := Real.hasDerivAt_cos θ
    have hs := Real.hasDerivAt_sin θ
    have hQ : HasDerivAt
        (fun x ↦ (5 / 128 : ℝ) * Real.cos x + (5 / 192 : ℝ) * Real.cos x ^ 3 +
          (1 / 48 : ℝ) * Real.cos x ^ 5 - (1 / 8 : ℝ) * Real.cos x ^ 7)
        ((5 / 128 : ℝ) * (-Real.sin θ) +
          (5 / 192 : ℝ) * ((3 : ℝ) * Real.cos θ ^ 2 * (-Real.sin θ)) +
          (1 / 48 : ℝ) * ((5 : ℝ) * Real.cos θ ^ 4 * (-Real.sin θ)) -
          (1 / 8 : ℝ) * ((7 : ℝ) * Real.cos θ ^ 6 * (-Real.sin θ))) θ :=
      (((hc.const_mul (5 / 128 : ℝ)).add ((hc.pow 3).const_mul (5 / 192 : ℝ))).add
        ((hc.pow 5).const_mul (1 / 48 : ℝ))).sub ((hc.pow 7).const_mul (1 / 8 : ℝ))
    have h1 := ((hasDerivAt_id θ).const_mul (5 / 128 : ℝ)).add (hs.mul hQ)
    refine h1.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination
      (-(5 / 128 : ℝ) - (5 / 64 : ℝ) * Real.cos θ ^ 2 - (5 / 48 : ℝ) * Real.cos θ ^ 4 -
        (1 / 8 : ℝ) * Real.cos θ ^ 6) * hsc
  have hi : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 6 * Real.sin θ ^ 2) volume 0 Real.pi :=
    ((Real.continuous_cos.pow 6).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) hi]
  dsimp only [F]
  rw [Real.sin_pi, Real.sin_zero]
  ring

private lemma haar_moment_odd (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * m + 1) * Real.sin θ ^ 2 = 0 := by
  let f : ℝ → ℝ := fun θ ↦ Real.cos θ ^ (2 * m + 1) * Real.sin θ ^ 2
  have hcomp : (∫ θ in (0 : ℝ)..Real.pi, f (Real.pi - θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have h1 := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ)) (b := Real.pi)
    rwa [sub_self, sub_zero] at h1
  have hodd : (fun θ ↦ f (Real.pi - θ)) = fun θ ↦ -f θ := by
    funext θ
    dsimp only [f]
    rw [Real.cos_pi_sub, Real.sin_pi_sub, Odd.neg_pow ⟨m, by omega⟩, neg_mul]
  rw [hodd, intervalIntegral.integral_neg] at hcomp
  linarith

/-- **`MLTD3b` (`vesFoilWeight_pos_strictMonoOn_and_violates_turan`):**
    Even though `vesFoilWeight c = 1 + ((1 + c) / 2) ^ 4` is smooth, strictly positive (`≥ 1`),
    and strictly increasing on `[-1, 1]` (unique global maximum at the identity `c = 1`), its
    normalized `SU(2)` Haar character ratios satisfy `r₁ = 12 / 149`, `r₂ = 9 / 298`, and
    `r₁ ^ 2 - r₂ = -1053 / 44402 < 0` (violating Turán, unlike pure Wilson `MLTD3a`!). -/
theorem vesFoilWeight_pos_strictMonoOn_and_violates_turan :
    (∀ c : ℝ, 1 ≤ vesFoilWeight c) ∧
    StrictMonoOn vesFoilWeight (Set.Icc (-1 : ℝ) 1) ∧
    (let I0 := (2 / Real.pi) *
       ∫ θ in (0 : ℝ)..Real.pi, vesFoilWeight (Real.cos θ) * Real.sin θ ^ 2
     let I1 := (2 / Real.pi) *
       ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * vesFoilWeight (Real.cos θ) * Real.sin θ ^ 2
     let I2 := (2 / Real.pi) *
       ∫ θ in (0 : ℝ)..Real.pi,
         ((4 * Real.cos θ ^ 2 - 1) / 3) * vesFoilWeight (Real.cos θ) * Real.sin θ ^ 2
     I0 = 149 / 128 ∧ I1 / I0 = 12 / 149 ∧ I2 / I0 = 9 / 298 ∧
       (I1 / I0) ^ 2 - (I2 / I0) = -1053 / 44402) := by
  have hge1 : ∀ c : ℝ, 1 ≤ vesFoilWeight c := fun c ↦ by
    unfold vesFoilWeight
    have hnn : 0 ≤ ((1 + c) / 2) ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
    linarith
  have hsmono : StrictMonoOn vesFoilWeight (Set.Icc (-1 : ℝ) 1) := by
    intro a ha b hb hab
    unfold vesFoilWeight
    have ha0 : 0 ≤ (1 + a) / 2 := by linarith [ha.1]
    have hlt : (1 + a) / 2 < (1 + b) / 2 := by linarith
    have hp := pow_lt_pow_left₀ hlt ha0 (by decide : 4 ≠ 0)
    linarith
  refine ⟨hge1, hsmono, ?_⟩
  intro I0 I1 I2
  have hi_c : ∀ k : ℕ, IntervalIntegrable (fun θ ↦ Real.cos θ ^ k * Real.sin θ ^ 2)
      volume 0 Real.pi := fun k ↦
    ((Real.continuous_cos.pow k).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have h0 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 0 * Real.sin θ ^ 2 = Real.pi / 2 := by
    simp only [pow_zero, one_mul]; exact haar_moment_0
  have h1 := haar_moment_odd 0
  have h3 := haar_moment_odd 1
  have h5 := haar_moment_odd 2
  have hI0 : I0 = 149 / 128 := by
    dsimp only [I0, vesFoilWeight]
    have hpt : (fun θ ↦ (1 + ((1 + Real.cos θ) / 2) ^ 4) * Real.sin θ ^ 2) =
        fun θ ↦ (((((17 / 16 : ℝ) * (Real.cos θ ^ 0 * Real.sin θ ^ 2) +
          (1 / 4 : ℝ) * (Real.cos θ ^ 1 * Real.sin θ ^ 2)) +
          (3 / 8 : ℝ) * (Real.cos θ ^ 2 * Real.sin θ ^ 2)) +
          (1 / 4 : ℝ) * (Real.cos θ ^ 3 * Real.sin θ ^ 2)) +
          (1 / 16 : ℝ) * (Real.cos θ ^ 4 * Real.sin θ ^ 2)) :=
      funext fun _ ↦ by ring
    rw [hpt,
      intervalIntegral.integral_add
        ((((hi_c 0).const_mul _).add ((hi_c 1).const_mul _)).add
          ((hi_c 2).const_mul _) |>.add ((hi_c 3).const_mul _))
        ((hi_c 4).const_mul _),
      intervalIntegral.integral_add
        (((hi_c 0).const_mul _).add ((hi_c 1).const_mul _) |>.add ((hi_c 2).const_mul _))
        ((hi_c 3).const_mul _),
      intervalIntegral.integral_add
        (((hi_c 0).const_mul _).add ((hi_c 1).const_mul _))
        ((hi_c 2).const_mul _),
      intervalIntegral.integral_add ((hi_c 0).const_mul _) ((hi_c 1).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, h0, h1, h3, mul_zero, add_zero]
    rw [haar_moment_2, haar_moment_4]
    field_simp [Real.pi_pos.ne']
    ring
  have hI1 : I1 = 3 / 32 := by
    dsimp only [I1, vesFoilWeight]
    have hpt : (fun θ ↦ Real.cos θ * (1 + ((1 + Real.cos θ) / 2) ^ 4) * Real.sin θ ^ 2) =
        fun θ ↦ (((((17 / 16 : ℝ) * (Real.cos θ ^ 1 * Real.sin θ ^ 2) +
          (1 / 4 : ℝ) * (Real.cos θ ^ 2 * Real.sin θ ^ 2)) +
          (3 / 8 : ℝ) * (Real.cos θ ^ 3 * Real.sin θ ^ 2)) +
          (1 / 4 : ℝ) * (Real.cos θ ^ 4 * Real.sin θ ^ 2)) +
          (1 / 16 : ℝ) * (Real.cos θ ^ 5 * Real.sin θ ^ 2)) :=
      funext fun _ ↦ by ring
    rw [hpt,
      intervalIntegral.integral_add
        ((((hi_c 1).const_mul _).add ((hi_c 2).const_mul _)).add
          ((hi_c 3).const_mul _) |>.add ((hi_c 4).const_mul _))
        ((hi_c 5).const_mul _),
      intervalIntegral.integral_add
        (((hi_c 1).const_mul _).add ((hi_c 2).const_mul _) |>.add ((hi_c 3).const_mul _))
        ((hi_c 4).const_mul _),
      intervalIntegral.integral_add
        (((hi_c 1).const_mul _).add ((hi_c 2).const_mul _))
        ((hi_c 3).const_mul _),
      intervalIntegral.integral_add ((hi_c 1).const_mul _) ((hi_c 2).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, h1, h3, h5, mul_zero, add_zero, zero_add]
    rw [haar_moment_2, haar_moment_4]
    field_simp [Real.pi_pos.ne']
    ring
  have hI2 : I2 = 9 / 256 := by
    dsimp only [I2, vesFoilWeight]
    have hpt : (fun θ ↦
          ((4 * Real.cos θ ^ 2 - 1) / 3) * (1 + ((1 + Real.cos θ) / 2) ^ 4) * Real.sin θ ^ 2) =
        fun θ ↦ ((((((-(17 / 48 : ℝ)) * (Real.cos θ ^ 0 * Real.sin θ ^ 2) +
          (-(1 / 12 : ℝ)) * (Real.cos θ ^ 1 * Real.sin θ ^ 2)) +
          (31 / 24 : ℝ) * (Real.cos θ ^ 2 * Real.sin θ ^ 2)) +
          (1 / 4 : ℝ) * (Real.cos θ ^ 3 * Real.sin θ ^ 2)) +
          (23 / 48 : ℝ) * (Real.cos θ ^ 4 * Real.sin θ ^ 2)) +
          (1 / 3 : ℝ) * (Real.cos θ ^ 5 * Real.sin θ ^ 2)) +
          (1 / 12 : ℝ) * (Real.cos θ ^ 6 * Real.sin θ ^ 2) :=
      funext fun _ ↦ by ring
    have hs1 := ((hi_c 0).const_mul (-(17 / 48 : ℝ))).add ((hi_c 1).const_mul (-(1 / 12 : ℝ)))
    have hs2 := hs1.add ((hi_c 2).const_mul (31 / 24 : ℝ))
    have hs3 := hs2.add ((hi_c 3).const_mul (1 / 4 : ℝ))
    have hs4 := hs3.add ((hi_c 4).const_mul (23 / 48 : ℝ))
    have hs5 := hs4.add ((hi_c 5).const_mul (1 / 3 : ℝ))
    rw [hpt,
      intervalIntegral.integral_add hs5 ((hi_c 6).const_mul _),
      intervalIntegral.integral_add hs4 ((hi_c 5).const_mul _),
      intervalIntegral.integral_add hs3 ((hi_c 4).const_mul _),
      intervalIntegral.integral_add hs2 ((hi_c 3).const_mul _),
      intervalIntegral.integral_add hs1 ((hi_c 2).const_mul _),
      intervalIntegral.integral_add ((hi_c 0).const_mul _) ((hi_c 1).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, h0, h1, h3, h5, mul_zero, add_zero]
    rw [haar_moment_2, haar_moment_4, haar_moment_6]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hI0, hI1, hI2]
  norm_num


/-!
## Section 4 (`MLTD4`): Tent-Annulus Curl Link `ℓ²` `O(R⁻⁶)` Bound & Dipole Variance Weld
-/

private lemma card_boxZ4_eq (K : ℕ) :
    (boxZ4 K).card = (2 * K + 1) ^ 4 := by
  unfold boxZ4
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- **`MLTD4a` (`tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4`):**
    Explicit `O(R⁻⁶)` (and `O(R⁻⁴)` for all `1 ≤ R`) `ℓ²` link-norm bound on
    `boxZ4 (2 * R + 1)` for `WLGT3c` (`curl_summation_by_parts_eq_link_functional`):
    when `|bwdDiffZ4 μ W x| ≤ C_dW / R^5` and `|bwdDiffZ4 ν W x| ≤ C_dW / R^5`, the sum over
    `boxZ4 (2 * R + 1)` (`card = (4 * R + 3)^4 ≤ (7 * R)^4 = 2401 * R^4`) is at most
    `4802 * C_dW ^ 2 * R⁻¹ ^ 6 ≤ 4802 * C_dW ^ 2 * R⁻¹ ^ 4`! -/
theorem tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4
    {R : ℕ} (hR : 1 ≤ R) (W : SiteZ4 → ℝ) (μ ν : Fin 4) {C_dW : ℝ} (_hC : 0 ≤ C_dW)
    (hgrad : ∀ x ∈ boxZ4 (2 * R + 1),
      |bwdDiffZ4 μ W x| ≤ C_dW / (R : ℝ) ^ 5 ∧
      |bwdDiffZ4 ν W x| ≤ C_dW / (R : ℝ) ^ 5) :
    (∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2) ≤
      (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 6) ∧
    (∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2) ≤
      (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hterm : ∀ x ∈ boxZ4 (2 * R + 1),
      (-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2 ≤
        2 * C_dW ^ 2 / (R : ℝ) ^ 10 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hgrad x hx
    have hs1 : (-(bwdDiffZ4 μ W x)) ^ 2 ≤ (C_dW / (R : ℝ) ^ 5) ^ 2 := by
      rw [neg_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (bwdDiffZ4 ν W x) ^ 2 ≤ (C_dW / (R : ℝ) ^ 5) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have heq : 2 * (C_dW / (R : ℝ) ^ 5) ^ 2 = 2 * C_dW ^ 2 / (R : ℝ) ^ 10 := by
      field_simp [hR_pos.ne']
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, card_boxZ4_eq (2 * R + 1), nsmul_eq_mul] at hsum_le
  have hcard_le : ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4 ≤ 2401 * (R : ℝ) ^ 4 := by
    have h7 : ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ≤ 7 * (R : ℝ) := by
      push_cast; linarith
    calc ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4
        ≤ (7 * (R : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h7 4
      _ = 2401 * (R : ℝ) ^ 4 := by ring
  have hp6 : ∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2) ≤
      (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 6 := by
    calc ∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2)
        ≤ ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4 * (2 * C_dW ^ 2 / (R : ℝ) ^ 10) := by
            simpa [Nat.cast_pow] using hsum_le
      _ ≤ (2401 * (R : ℝ) ^ 4) * (2 * C_dW ^ 2 / (R : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 6 := by
          rw [inv_pow]; field_simp [hR_pos.ne']; ring
  have hinv_le1 : (R : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hp4_ge_p6 : ((R : ℝ)⁻¹) ^ 6 ≤ ((R : ℝ)⁻¹) ^ 4 := by
    have hsq_le1 : ((R : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr hR_pos, hinv_le1]
    calc ((R : ℝ)⁻¹) ^ 6 = ((R : ℝ)⁻¹) ^ 4 * ((R : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ ((R : ℝ)⁻¹) ^ 4 * 1 := mul_le_mul_of_nonneg_left hsq_le1 (by positivity)
      _ = ((R : ℝ)⁻¹) ^ 4 := mul_one _
  exact ⟨hp6, hp6.trans (mul_le_mul_of_nonneg_left hp4_ge_p6 (by positivity))⟩

/-- **`MLTD4b` (`dipole_subGaussian_of_tentAnnulus_l2_and_coercivity`):**
    Bridges `MLTD4a` directly to the linear dipole sub-Gaussian condition of
    `SubGaussianDipoleCollarLayer2AHyp`: under small-field stiffness `κ_sf ≥ c_0 * β_min > 0`
    and `MLTD4a`'s `ℓ²` bound `L_sq ≤ 4802 * C_dW ^ 2 * R⁻¹ ^ 6`, any observable `X` with
    Brascamp–Lieb Laplace bound `≤ exp ((L_sq / (2 * κ_sf)) * t ^ 2)` satisfies
    `≤ exp (((c_dip * R⁻¹ ^ 4) / 2) * t ^ 2)` with
    `c_dip = 4802 * C_dW ^ 2 / (c_0 * β_min)`. -/
theorem dipole_subGaussian_of_tentAnnulus_l2_and_coercivity
    {R : ℕ} (hR : 1 ≤ R) (W : SiteZ4 → ℝ) (μ ν : Fin 4)
    {C_dW c_0 β_min κ_sf : ℝ} (hC : 0 ≤ C_dW) (hc0 : 0 < c_0) (hβ_min : 0 < β_min)
    (hκ : c_0 * β_min ≤ κ_sf)
    (hgrad : ∀ x ∈ boxZ4 (2 * R + 1),
      |bwdDiffZ4 μ W x| ≤ C_dW / (R : ℝ) ^ 5 ∧
      |bwdDiffZ4 ν W x| ≤ C_dW / (R : ℝ) ^ 5)
    {E_mgf : ℝ → ℝ}
    (hbl : ∀ t : ℝ,
      E_mgf t ≤
        Real.exp (((∑ x ∈ boxZ4 (2 * R + 1),
          ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2)) / (2 * κ_sf)) * t ^ 2)) :
    let c_dip := 4802 * C_dW ^ 2 / (c_0 * β_min)
    ∀ t : ℝ, E_mgf t ≤ Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2) := by
  intro c_dip t
  have hcb_pos : 0 < c_0 * β_min := mul_pos hc0 hβ_min
  have hκ_pos : 0 < κ_sf := lt_of_lt_of_le hcb_pos hκ
  have hl2 := (tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4 hR W μ ν hC hgrad).2
  refine (hbl t).trans (Real.exp_le_exp.mpr ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
  have h1 : (∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2)) /
      (2 * κ_sf) ≤
      ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / (2 * (c_0 * β_min)) := by
    have hd1 : (∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2)) /
        (2 * κ_sf) ≤
        ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / (2 * κ_sf) :=
      div_le_div_of_nonneg_right hl2 (by positivity)
    have hd2 : ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / (2 * κ_sf) ≤
        ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / (2 * (c_0 * β_min)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact hd1.trans hd2
  have heq : ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / (2 * (c_0 * β_min)) =
      (c_dip * ((R : ℝ)⁻¹) ^ 4) / 2 := by
    dsimp only [c_dip]
    field_simp [hcb_pos.ne']
  linarith

end

end Aperanton.MinimalLandauParamagneticTuranAndDipoleL2Weld4D
