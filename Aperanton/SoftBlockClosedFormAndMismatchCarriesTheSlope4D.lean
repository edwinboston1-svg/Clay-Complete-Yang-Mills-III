/-
  Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D
  The constants of the soft block of root 975 in closed form. The flatness error is
  `(4 · 16^(J-1) V) (64 V) (botHi - botLo) α^(J-2) / (1 - α)`, `V` the number of sites of the
  coarsest box, and `16^J (1 - softLam ^ 2)` is at most
  `2^22 V² ((botHi - botLo) / botLo) (256 α)^(J-2) / (1 - α)`: with `256 α < 1` the factor of a
  block of `J` rungs on cells of `16^J` descendants tends to 0 with `J`.
  The mismatch of the centres of the two boxes is the slope of the defect up to the
  oscillation term.
-/
import Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D

/-!
# The constants of the soft block in closed form

## What it binds

The low links `LowLink`, the counts `softTopCount` and `softBotOsc`, the flatness error
`softErr`, the Dobrushin constant `softAlpha` and the contraction constant `softLam` of root
975; the count of the links of a box `card_link4D` and the scaled boxes `scaleBox4D`.

## What the module proves

* `SBC1` (`card_link4D_scaleBox4D`, `sum_lowLink_level`). THE LINKS OF A LEVEL. The box of the
  level `j` has `4 · 16^j V` links, `V = ∏ Nc μ`. A sum over the low links of a function of
  the level is the sum over the levels `1` to `J - 1` of the number of links of the level
  times the function.
* `SBC2` (`softTopCount_eq`, `softBotOsc_eq`, `softErr_eq`). THE FLATNESS ERROR IN CLOSED FORM.
  For `2 ≤ J ≤ r`: `softTopCount` is the number of links of the level `J - 1`, `softBotOsc` is
  the number of links of the level `1` times `botHi - botLo`, and
  `softErr = (4 · 16^(J-1) V) (64 V (botHi - botLo)) α^(J-2) / (1 - α)`. It does not read `r`.
* `SBC3` (`one_sub_softLam_sq_le`, `softBlock_factor_le`, `softBlock_factor_le_one`). THE
  FACTOR OF THE BLOCK ON CELLS. `1 - softLam ^ 2 ≤ 4 softErr / botLo`, and for
  `softAlpha amax b < 1`:
  `16^J (1 - softLam ^ 2) ≤ 2^22 V² ((botHi - botLo) / botLo) (256 α)^(J-2) / (1 - α)`.
  So when that number is at most 1 the base cells with `16^J` cells of the level `J` each
  have level blocks at `0` of oscillation at most the oscillation `K` at the level `J`.
* `SBC4` (`abs_centres_mismatch_le_abs_defectSlope_add_osc`,
  `abs_pinnedBlock_mismatch_le_abs_defectSlope_add_osc`). THE MISMATCH OF THE CENTRES CARRIES THE
  SLOPE. Under the hypotheses of root 970's bound of the slope through the pinned blocks, the
  mismatch of the centres of the half box and of the full box is at most the absolute value
  of the slope plus the oscillation term `(card_h + card_f / 2) K₀`. With root 970's bound the
  mismatch and the slope differ by at most the oscillation term, at every ladder.

## How it meets the other roots

Root 975's theorem carries `softLam` as a sum over the low links. This module reads it: the
number of the plan that closes the soft block on cells,
`D (1 - softLam ^ 2) K_fine 16^(n_x) e^E ≤ K₀` with `D = 16^J`, holds with `K₀` the bound of
the rungs above as soon as `2^22 V² ((botHi - botLo)/botLo) (256 α)^(J-2) / (1 - α) ≤ 1`, which
is met for every `J` above a number of the coarsest box when `256 α < 1`. At a ladder whose
bottom rungs are in the soft block the oscillation term is bounded by `SBC3`; by `SBC4` a
bound of the mismatch of the two boxes is then a bound of the slope and conversely: the
first line of Phase X carries S2 as the mismatch of the half box and the full box. The count
read from root 961 stays seven.

## Its strength

Every statement has no hypothesis beyond the ones it names (`2 ≤ J ≤ r`, `softAlpha amax b < 1`,
the bound of the sharpness, `|s| ≤ b`, continuity).

## The domain of the theorems

Every coarsest box with nonzero sides, every `r` and `J` with `2 ≤ J ≤ r`; in `SBC3` every
compact second countable Hausdorff group, every continuous plaquette function bounded by `b`,
every sharpness sequence with `|a_i| ≤ amax` at `1 ≤ i < J`.
-/

set_option autoImplicit false

namespace Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D

noncomputable section

/-! ## Section 1 (`SBC1`). The links of a level -/

/-- **`SBC1` (`card_link4D_scaleBox4D`).** The box of the level `j` has `4 · 16^j V` links,
    `V` the number of sites of the coarsest box. -/
theorem card_link4D_scaleBox4D (j : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ) =
      4 * (16 : ℝ) ^ j * ∏ μ : Fin 4, (Nc μ : ℝ) := by
  have h : ∀ μ : Fin 4, ((scaleBox4D j Nc μ : ℕ) : ℝ) = (2 : ℝ) ^ j * (Nc μ : ℝ) := fun μ ↦ by
    rw [scaleBox4D_apply]
    push_cast
    ring
  have h16 : ((2 : ℝ) ^ j) ^ 4 = (16 : ℝ) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [card_link4D]
  push_cast
  rw [Finset.prod_congr rfl fun μ _ ↦ h μ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, h16]
  ring

/-- **`SBC1` (`sum_lowLink_level`).** A sum over the low links of a function of the level is
    the sum over the levels below `J` of the number of links of the level times the
    function. -/
theorem sum_lowLink_level (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (g : ℕ → ℝ) :
    ∑ t : LowLink Nc r J, g t.1.1.1 =
      ∑ i : Fin r, if i.1 + 1 < J then
        (Fintype.card (Link4D (scaleBox4D (i.1 + 1) Nc)) : ℝ) * g i.1 else 0 := by
  have h1 : ∑ t : LowLink Nc r J, g t.1.1.1 =
      ∑ q ∈ Finset.univ.filter (lowPred Nc r J), g q.1.1 :=
    (Finset.sum_subtype (Finset.univ.filter (lowPred Nc r J)) (fun x ↦ by simp)
      (fun q : TrajLink4D Nc r ↦ g q.1.1)).symm
  have h2 : ∑ q ∈ Finset.univ.filter (lowPred Nc r J), g q.1.1 =
      ∑ q : TrajLink4D Nc r, if lowPred Nc r J q then g q.1.1 else 0 :=
    Finset.sum_filter _ _
  have h3 : ∑ q : TrajLink4D Nc r, (if lowPred Nc r J q then g q.1.1 else 0) =
      ∑ i : Fin r, ∑ e : Link4D (scaleBox4D (i.1 + 1) Nc),
        (if lowPred Nc r J ⟨i, e⟩ then g i.1 else 0) :=
    Fintype.sum_sigma _
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.1 + 1 < J
  · rw [ite_eq_left h]
    have hl : ∀ e : Link4D (scaleBox4D (i.1 + 1) Nc),
        (if lowPred Nc r J ⟨i, e⟩ then g i.1 else 0) = g i.1 := fun e ↦
      ite_eq_left (show lowPred Nc r J ⟨i, e⟩ from h)
    rw [Finset.sum_congr rfl fun e _ ↦ hl e, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun e _ ↦
      ite_eq_right (show ¬ lowPred Nc r J ⟨i, e⟩ from h)

/-! ## Section 2 (`SBC2`). The flatness error in closed form -/

/-- **`SBC2` (`softTopCount_eq`).** The count of the highest low level is the number of links
    of the level `J - 1`. -/
theorem softTopCount_eq (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ2 : 2 ≤ J)
    (hJ : J ≤ r) :
    softTopCount Nc r J = (Fintype.card (Link4D (scaleBox4D (J - 2 + 1) Nc)) : ℝ) := by
  have hlt : J - 2 + 1 < J := by omega
  have heq : J - 2 + 1 + 1 = J := by omega
  refine (sum_lowLink_level Nc r J (fun i ↦ if i + 1 + 1 = J then (1 : ℝ) else 0)).trans ?_
  rw [Finset.sum_eq_single (⟨J - 2, by omega⟩ : Fin r)]
  · simp only [Fin.val_mk, hlt, heq, ↓reduceIte, mul_one]
  · intro i _ hne
    by_cases h : i.1 + 1 < J
    · have h2 : ¬ (i.1 + 1 + 1 = J) := fun h2 ↦ hne (Fin.ext (by
        change i.1 = J - 2
        omega))
      simp only [h, h2, ↓reduceIte, mul_zero]
    · simp only [h, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`SBC2` (`softBotOsc_eq`).** The oscillation sum at the level 1 is the number of links
    of the level 1 times the oscillation of the kernel of the lowest step. -/
theorem softBotOsc_eq (aSeq : ℕ → ℝ) (b : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hJ2 : 2 ≤ J) (hJ : J ≤ r) :
    softBotOsc aSeq b Nc r J =
      (Fintype.card (Link4D (scaleBox4D (0 + 1) Nc)) : ℝ) *
        (botHi aSeq b Nc - botLo aSeq b Nc) := by
  have hlt : 0 + 1 < J := by omega
  refine (sum_lowLink_level Nc r J
    (fun i ↦ if i = 0 then botHi aSeq b Nc - botLo aSeq b Nc else 0)).trans ?_
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
  · simp only [Fin.val_mk, hlt, ↓reduceIte]
  · intro i _ hne
    have h2 : ¬ (i.1 = 0) := fun h2 ↦ hne (Fin.ext h2)
    by_cases h : i.1 + 1 < J
    · simp only [h, h2, ↓reduceIte, mul_zero]
    · simp only [h, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`SBC2` (`softErr_eq`).** THE FLATNESS ERROR IN CLOSED FORM, for `J = n + 2 ≤ r`:
    `(4 · 16^(n+1) V) (64 V (botHi - botLo)) α^n / (1 - α)`. -/
theorem softErr_eq (aSeq : ℕ → ℝ) (b amax : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r n : ℕ) (hJ : n + 2 ≤ r) :
    softErr aSeq b amax Nc r (n + 2) =
      (4 * (16 : ℝ) ^ (n + 1) * ∏ μ : Fin 4, (Nc μ : ℝ)) *
        (64 * (∏ μ : Fin 4, (Nc μ : ℝ)) * (botHi aSeq b Nc - botLo aSeq b Nc)) *
        softAlpha amax b ^ n / (1 - softAlpha amax b) := by
  unfold softErr
  rw [softTopCount_eq Nc r (n + 2) (by omega) hJ,
    softBotOsc_eq aSeq b Nc r (n + 2) (by omega) hJ]
  have e1 : n + 2 - 2 + 1 = n + 1 := by omega
  have e2 : n + 2 - 2 = n := by omega
  rw [e1, e2, card_link4D_scaleBox4D (n + 1) Nc, card_link4D_scaleBox4D (0 + 1) Nc]
  norm_num

/-! ## Section 3 (`SBC3`). The factor of the block on cells -/

/-- For `0 < m` and `0 ≤ E`: `1 - ((m / (m + E))²)² ≤ 4 E / m`. -/
theorem one_sub_ratio_sq_sq_le {m E : ℝ} (hm : 0 < m) (hE : 0 ≤ E) :
    1 - ((m / (m + E)) ^ 2) ^ 2 ≤ 4 * E / m := by
  have hmE : 0 < m + E := by linarith
  have hc0 : 0 ≤ m / (m + E) := (div_pos hm hmE).le
  have hc1 : m / (m + E) ≤ 1 := by
    rw [div_le_one hmE]
    linarith
  have hfac : 1 - ((m / (m + E)) ^ 2) ^ 2 =
      (1 - m / (m + E)) * ((1 + m / (m + E)) * (1 + (m / (m + E)) ^ 2)) := by ring
  have hsq : (m / (m + E)) ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  have hprod : (1 + m / (m + E)) * (1 + (m / (m + E)) ^ 2) ≤ 2 * 2 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have hsum : m / (m + E) + E / (m + E) = 1 := by
    rw [← add_div, div_self hmE.ne']
  have h3 : E / (m + E) ≤ E / m := div_le_div_of_nonneg_left hE hm (by linarith)
  calc 1 - ((m / (m + E)) ^ 2) ^ 2
      = (1 - m / (m + E)) * ((1 + m / (m + E)) * (1 + (m / (m + E)) ^ 2)) := hfac
    _ ≤ (1 - m / (m + E)) * (2 * 2) := mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = 4 * (E / (m + E)) := by linarith
    _ ≤ 4 * (E / m) := by linarith
    _ = 4 * E / m := by ring

/-- **`SBC3` (`one_sub_softLam_sq_le`).** The factor of the soft block is at most four times
    the flatness error over the lower bound of the kernel of the lowest step. -/
theorem one_sub_softLam_sq_le (aSeq : ℕ → ℝ) (b amax : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hE : 0 ≤ softErr aSeq b amax Nc r J) :
    1 - softLam aSeq b amax Nc r J ^ 2 ≤
      4 * softErr aSeq b amax Nc r J / botLo aSeq b Nc :=
  one_sub_ratio_sq_sq_le (botLo_pos aSeq b Nc) hE

/-- **`SBC3` (`softBlock_factor_le`).** THE FACTOR OF THE BLOCK ON CELLS, for `J = n + 2 ≤ r`
    and `softAlpha amax b < 1`: `16^J (1 - softLam²)` is at most
    `2^22 V² ((botHi - botLo) / botLo) (256 α)^n / (1 - α)`. -/
theorem softBlock_factor_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r n : ℕ) (hJ : n + 2 ≤ r)
    {amax : ℝ} (hamax0 : 0 ≤ amax) (hamax : ∀ i, 1 ≤ i → i < n + 2 → |aSeq i| ≤ amax)
    (hα : softAlpha amax b < 1) :
    (16 : ℝ) ^ (n + 2) * (1 - softLam aSeq b amax Nc r (n + 2) ^ 2) ≤
      4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
        ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc) *
        (256 * softAlpha amax b) ^ n / (1 - softAlpha amax b) := by
  have hE := softErr_nonneg hs hb aSeq Nc r (n + 2) hJ (by omega) hamax0 hamax hα
  have h1 := one_sub_softLam_sq_le aSeq b amax Nc r (n + 2) hE
  have h16 : (0 : ℝ) ≤ (16 : ℝ) ^ (n + 2) := by positivity
  have hm := botLo_pos aSeq b Nc
  have h1α : 0 < 1 - softAlpha amax b := by linarith
  have h256 : (16 : ℝ) ^ (n + 2) * (16 : ℝ) ^ (n + 1) = 4096 * (256 : ℝ) ^ n := by
    have e : n + 2 + (n + 1) = 2 * n + 3 := by ring
    rw [← pow_add, e, pow_add, pow_mul]
    norm_num
    ring
  calc (16 : ℝ) ^ (n + 2) * (1 - softLam aSeq b amax Nc r (n + 2) ^ 2)
      ≤ (16 : ℝ) ^ (n + 2) * (4 * softErr aSeq b amax Nc r (n + 2) / botLo aSeq b Nc) :=
        mul_le_mul_of_nonneg_left h1 h16
    _ = 4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
          ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc) *
          (256 * softAlpha amax b) ^ n / (1 - softAlpha amax b) := by
        rw [softErr_eq aSeq b amax Nc r n hJ, mul_pow]
        have key : (16 : ℝ) ^ (n + 2) * (4 * (4 * (16 : ℝ) ^ (n + 1) *
              (∏ μ : Fin 4, (Nc μ : ℝ)) * (64 * (∏ μ : Fin 4, (Nc μ : ℝ)) *
                (botHi aSeq b Nc - botLo aSeq b Nc)) * softAlpha amax b ^ n /
              (1 - softAlpha amax b)) / botLo aSeq b Nc) =
            ((16 : ℝ) ^ (n + 2) * (16 : ℝ) ^ (n + 1)) * (1024 *
              (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
              ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc) *
              softAlpha amax b ^ n / (1 - softAlpha amax b)) := by
          field_simp
          ring
        rw [key, h256]
        ring

/-- **`SBC3` (`softBlock_factor_le_one`).** THE BLOCK COSTS NOTHING ABOVE A HEIGHT: when
    `2^22 V² ((botHi - botLo) / botLo) (256 α)^n / (1 - α) ≤ 1`, base cells that are each the
    sum of at most `16^(n+2)` cells of the level `n + 2` have level blocks at `0` of
    oscillation at most the oscillation `K` of the level blocks at `n + 2`. -/
theorem softBlock_factor_le_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r n : ℕ) (hJ : n + 2 ≤ r)
    {amax : ℝ} (hamax0 : 0 ≤ amax) (hamax : ∀ i, 1 ≤ i → i < n + 2 → |aSeq i| ≤ amax)
    (hα : softAlpha amax b < 1)
    (hsmall : 4194304 * (∏ μ : Fin 4, (Nc μ : ℝ)) ^ 2 *
        ((botHi aSeq b Nc - botLo aSeq b Nc) / botLo aSeq b Nc) *
        (256 * softAlpha amax b) ^ n / (1 - softAlpha amax b) ≤ 1)
    {ι ι' : Type*} [Fintype ι'] [DecidableEq ι]
    (φ₀ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (φJ : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ) (anc : ι' → ι)
    (hφJ : ∀ c', Continuous (φJ c'))
    (hsum : ∀ (c : ι) (U : Link4D (scaleBox4D r Nc) → G),
      φ₀ c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ anc c' = c), φJ c' U)
    (hcard : ∀ c : ι, (Finset.univ.filter (fun c' ↦ anc c' = c)).card ≤ 16 ^ (n + 2)) :
    ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι', OscLe (levelBlock s aSeq β Nc r (n + 2) (φJ c')) K) →
      ∀ c : ι, OscLe (levelBlock s aSeq β Nc r 0 (φ₀ c)) K := by
  intro K hK0 hK c
  have h := softBlock_cells_oscLe hs hb aSeq β Nc r (n + 2) hJ (by omega) hamax0 hamax hα
    φ₀ φJ anc hφJ hsum hcard K hK0 hK c
  refine h.mono ?_
  have hfac := softBlock_factor_le hs hb aSeq Nc r n hJ hamax0 hamax hα
  have hle : (16 : ℝ) ^ (n + 2) * (1 - softLam aSeq b amax Nc r (n + 2) ^ 2) ≤ 1 :=
    hfac.trans hsmall
  have hcast : ((16 ^ (n + 2) : ℕ) : ℝ) = (16 : ℝ) ^ (n + 2) := by push_cast; ring
  calc ((16 ^ (n + 2) : ℕ) : ℝ) * ((1 - softLam aSeq b amax Nc r (n + 2) ^ 2) * K)
      = ((16 : ℝ) ^ (n + 2) * (1 - softLam aSeq b amax Nc r (n + 2) ^ 2)) * K := by
        rw [hcast]
        ring
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hle hK0
    _ = K := one_mul K

/-! ## Section 4 (`SBC4`). The mismatch of the centres carries the slope -/

section Mismatch

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- Wilson's mean of the plaquette sum on two boxes that are equal. -/
private lemma ymExpect4D_plaqSum_congr_box_sbc {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)]
    [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) (s : G → ℝ) (β : ℝ) :
    ymExpect4D G s β N₂ (plaqSum s) = ymExpect4D G s β N₁ (plaqSum s) := by
  subst h
  rfl

/-- **`SBC4` (`abs_centres_mismatch_le_abs_defectSlope_add_osc`).** THE MISMATCH OF THE CENTRES
    IS THE SLOPE UP TO THE OSCILLATION. On the side `2 ^ r * M_b`: FROM cell functions of the
    half box and of the full box that sum to the plaquette sum and pinned blocks within
    `K₀ / 2` of centres at every coarsest field: the mismatch `|2 Σ g_h - Σ g_f|` of the
    centres is at most the absolute value of the slope of the swap defect plus
    `(card_h + card_f / 2) K₀`. With root 970's bound the two differ by at most that
    number. -/
theorem abs_centres_mismatch_le_abs_defectSlope_add_osc {s : G → ℝ} (hs : Continuous s)
    (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ) {M_b : ℕ} [NeZero M_b] (r : ℕ)
    {ι_h ι_f : Type*} [Fintype ι_h] [Fintype ι_f]
    (φ_h : ι_h → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : ι_f → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U)
    (g_h : ι_h → ℝ) (g_f : ι_f → ℝ) {K₀ : ℝ}
    (hosc_h : ∀ (c : ι_h) (V : Link4D (boxHalf4D M_b) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V - g_h c| ≤ K₀ / 2)
    (hosc_f : ∀ (c : ι_f) (V : Link4D (boxFull4D M_b) → G),
      |pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V - g_f c| ≤ K₀ / 2) :
    |2 * ∑ c, g_h c - ∑ c, g_f c| ≤
      |defectSlope s β (2 ^ r * M_b)| +
        ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * K₀ := by
  have hL : 0 < 2 ^ r * M_b := Nat.mul_pos (pow_pos two_pos r) (NeZero.pos M_b)
  have : NeZero (2 ^ r * M_b) := ⟨hL.ne'⟩
  have hH : meanActionHalf s β (2 ^ r * M_b) =
      ymExpect4D G s β (scaleBox4D r (boxHalf4D M_b)) (plaqSum s) := by
    rw [meanActionHalf_of_pos s β hL]
    exact ymExpect4D_plaqSum_congr_box_sbc (scaleBox4D_boxHalf4D r M_b) s β
  have hF : meanActionFull s β (2 ^ r * M_b) =
      ymExpect4D G s β (scaleBox4D r (boxFull4D M_b)) (plaqSum s) := by
    rw [meanActionFull_of_pos s β hL]
    exact ymExpect4D_plaqSum_congr_box_sbc (scaleBox4D_boxFull4D r M_b) s β
  have hfun_h : (plaqSum s : (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_h c U := funext fun U ↦ (hsum_h U).symm
  have hfun_f : (plaqSum s : (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_f c U := funext fun U ↦ (hsum_f U).symm
  have hEh := abs_ymExpect4D_sum_sub_le_of_pinnedBlock hs aSeq_h β (boxHalf4D M_b) r φ_h
    hφ_h g_h hosc_h
  have hEf := abs_ymExpect4D_sum_sub_le_of_pinnedBlock hs aSeq_f β (boxFull4D M_b) r φ_f
    hφ_f g_f hosc_f
  rw [← hfun_h] at hEh
  rw [← hfun_f] at hEf
  have hD : defectSlope s β (2 ^ r * M_b) =
      2 * ymExpect4D G s β (scaleBox4D r (boxHalf4D M_b)) (plaqSum s) -
        ymExpect4D G s β (scaleBox4D r (boxFull4D M_b)) (plaqSum s) := by
    unfold defectSlope
    rw [hH, hF]
  have h1 := abs_le.mp hEh
  have h2 := abs_le.mp hEf
  have h3 := le_abs_self (defectSlope s β (2 ^ r * M_b))
  have h4 := neg_abs_le (defectSlope s β (2 ^ r * M_b))
  rw [hD] at h3 h4
  rw [hD, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3, h4]

/-- **`SBC4` (`abs_pinnedBlock_mismatch_le_abs_defectSlope_add_osc`).** THE MISMATCH OF THE
    PINNED BLOCKS OF THE WHOLE PLAQUETTE SUM at two reference coarsest fields is at most the
    absolute value of the slope plus `(card_h + card_f / 2) (2 K)`, FROM cells of the two
    boxes that sum to the plaquette sum with level blocks at the level `0` of oscillation at
    most `K`. With root 971's bound: the mismatch and the slope differ by at most the
    oscillation term. -/
theorem abs_pinnedBlock_mismatch_le_abs_defectSlope_add_osc {s : G → ℝ} (hs : Continuous s)
    (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ) {M_b : ℕ} [NeZero M_b] (r : ℕ)
    {ι_h ι_f : Type*} [Fintype ι_h] [Fintype ι_f]
    (φ_h : ι_h → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : ι_f → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U) {K : ℝ}
    (V₀_h : Link4D (boxHalf4D M_b) → G) (V₀_f : Link4D (boxFull4D M_b) → G)
    (hosc_h : ∀ c, OscLe (levelBlock s aSeq_h β (boxHalf4D M_b) r 0 (φ_h c)) K)
    (hosc_f : ∀ c, OscLe (levelBlock s aSeq_f β (boxFull4D M_b) r 0 (φ_f c)) K) :
    |2 * pinnedBlock s aSeq_h β (boxHalf4D M_b) r (plaqSum s) V₀_h -
        pinnedBlock s aSeq_f β (boxFull4D M_b) r (plaqSum s) V₀_f| ≤
      |defectSlope s β (2 ^ r * M_b)| +
        ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * (2 * K) := by
  have hfun_h : (plaqSum s : (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_h c U := funext fun U ↦ (hsum_h U).symm
  have hfun_f : (plaqSum s : (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_f c U := funext fun U ↦ (hsum_f U).symm
  have hcent_h : pinnedBlock s aSeq_h β (boxHalf4D M_b) r (plaqSum s) V₀_h =
      ∑ c, pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V₀_h := by
    rw [hfun_h]
    exact pinnedBlock_finset_sum hs aSeq_h β (boxHalf4D M_b) r Finset.univ φ_h
      (fun c _ ↦ hφ_h c) V₀_h
  have hcent_f : pinnedBlock s aSeq_f β (boxFull4D M_b) r (plaqSum s) V₀_f =
      ∑ c, pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V₀_f := by
    rw [hfun_f]
    exact pinnedBlock_finset_sum hs aSeq_f β (boxFull4D M_b) r Finset.univ φ_f
      (fun c _ ↦ hφ_f c) V₀_f
  have habs_h : ∀ (c : ι_h) (V : Link4D (boxHalf4D M_b) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V -
        pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V₀_h| ≤ 2 * K / 2 := by
    intro c V
    have hω : Nonempty (TrajLink4D (boxHalf4D M_b) r → G) := ⟨fun _ ↦ 1⟩
    obtain ⟨ω⟩ := hω
    rw [pinnedBlock_eq_levelBlock_zero hs aSeq_h β (boxHalf4D M_b) r (hφ_h c) V ω,
      pinnedBlock_eq_levelBlock_zero hs aSeq_h β (boxHalf4D M_b) r (hφ_h c) V₀_h ω]
    have h1 := hosc_h c V ω V₀_h ω
    have h2 := hosc_h c V₀_h ω V ω
    rw [abs_le]
    constructor <;> linarith
  have habs_f : ∀ (c : ι_f) (V : Link4D (boxFull4D M_b) → G),
      |pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V -
        pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V₀_f| ≤ 2 * K / 2 := by
    intro c V
    have hω : Nonempty (TrajLink4D (boxFull4D M_b) r → G) := ⟨fun _ ↦ 1⟩
    obtain ⟨ω⟩ := hω
    rw [pinnedBlock_eq_levelBlock_zero hs aSeq_f β (boxFull4D M_b) r (hφ_f c) V ω,
      pinnedBlock_eq_levelBlock_zero hs aSeq_f β (boxFull4D M_b) r (hφ_f c) V₀_f ω]
    have h1 := hosc_f c V ω V₀_f ω
    have h2 := hosc_f c V₀_f ω V ω
    rw [abs_le]
    constructor <;> linarith
  rw [hcent_h, hcent_f]
  exact abs_centres_mismatch_le_abs_defectSlope_add_osc hs aSeq_h aSeq_f β r φ_h φ_f hφ_h
    hφ_f hsum_h hsum_f _ _ habs_h habs_f

end Mismatch

end

end Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D
