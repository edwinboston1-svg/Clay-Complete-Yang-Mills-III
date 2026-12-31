import Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D

/-!
# Probe of the closed form of the soft block and of the mismatch (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
open Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D

/- PROBE 1 (the level 0): the coarsest box has `4 V` links, the count of the library. -/
example (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    (Fintype.card (Link4D (scaleBox4D 0 Nc)) : ℝ) = 4 * ∏ μ : Fin 4, (Nc μ : ℝ) := by
  have h := card_link4D_scaleBox4D 0 Nc
  simpa using h

/- PROBE 2 (the sharpness zero, `J = n + 3`): the flatness error in closed form is 0, the
   answer of root 975's probe by the other route. -/
example (aSeq : ℕ → ℝ) (b : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r n : ℕ)
    (hJ : n + 1 + 2 ≤ r) : softErr aSeq b 0 Nc r (n + 1 + 2) = 0 := by
  have ha : softAlpha 0 b = 0 := by
    rw [softAlpha_eq]
    simp
  rw [softErr_eq aSeq b 0 Nc r (n + 1) hJ, ha, zero_pow (Nat.succ_ne_zero n), mul_zero,
    zero_div]

/- PROBE 3 (the factor at the flatness error 0): it is 0. -/
example (m : ℝ) (hm : 0 < m) : 1 - ((m / (m + 0)) ^ 2) ^ 2 ≤ 0 := by
  have h := one_sub_ratio_sq_sq_le hm (le_refl (0 : ℝ))
  simpa using h

/- PROBE 4 (the two sides together): with root 970's bound, the mismatch of the centres and
   the slope are within the oscillation term of each other. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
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
    |defectSlope s β (2 ^ r * M_b)| ≤
        ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * K₀ +
          |2 * ∑ c, g_h c - ∑ c, g_f c| ∧
      |2 * ∑ c, g_h c - ∑ c, g_f c| ≤
        |defectSlope s β (2 ^ r * M_b)| +
          ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * K₀ :=
  ⟨abs_defectSlope_le_of_pinnedBlock_osc hs aSeq_h aSeq_f β r φ_h φ_f hφ_h hφ_f hsum_h hsum_f
      g_h g_f hosc_h hosc_f le_rfl,
    abs_centres_mismatch_le_abs_defectSlope_add_osc hs aSeq_h aSeq_f β r φ_h φ_f hφ_h hφ_f
      hsum_h hsum_f g_h g_f hosc_h hosc_f⟩
