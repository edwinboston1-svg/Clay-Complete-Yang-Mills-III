import Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SoftBlockClosedFormAndMismatchCarriesTheSlope4D

/- FORGED CONTROL. A false claim that must be rejected: the mismatch of the centres at most
   the oscillation term alone, the slope left out. Root 970's SU(2) statement
   (`su2_exists_pinnedBlock_const_and_slope_pos`) has pinned blocks that are constant in the
   coarsest field (`K₀ = 0`, the centres Wilson's means) with a positive slope: there the
   mismatch is the slope and the claim fails. The statement that holds (with the slope) is
   taken from the module's law first; the false claim is then compared with it. -/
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
    |2 * ∑ c, g_h c - ∑ c, g_f c| ≤
      ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * K₀ := by
  have htrue : |2 * ∑ c, g_h c - ∑ c, g_f c| ≤
      |defectSlope s β (2 ^ r * M_b)| +
        ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * K₀ :=
    abs_centres_mismatch_le_abs_defectSlope_add_osc hs aSeq_h aSeq_f β r φ_h φ_f hφ_h hφ_f
      hsum_h hsum_f g_h g_f hosc_h hosc_f
  exact htrue
