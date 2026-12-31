import Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

/- THE KNOWN ANSWER, FROM THE MODULE'S OWN LAW: with one cell at each site of the base boxes
   the slope is at most `16 M_b ^ 4 K₀ + ρ` in absolute value, the mismatch `ρ` of the centres
   included. (That the mismatch cannot be left out is the module's statement
   `su2_exists_pinnedBlock_const_and_slope_pos`.) -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ)
    {M_b : ℕ} [NeZero M_b] (r : ℕ)
    (φ_h : Site4D (boxHalf4D M_b) → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : Site4D (boxFull4D M_b) → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U)
    (g_h : Site4D (boxHalf4D M_b) → ℝ) (g_f : Site4D (boxFull4D M_b) → ℝ) {K₀ ρ : ℝ}
    (hosc_h : ∀ (c : Site4D (boxHalf4D M_b)) (V : Link4D (boxHalf4D M_b) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V - g_h c| ≤ K₀ / 2)
    (hosc_f : ∀ (c : Site4D (boxFull4D M_b)) (V : Link4D (boxFull4D M_b) → G),
      |pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V - g_f c| ≤ K₀ / 2)
    (hshield : |2 * ∑ c, g_h c - ∑ c, g_f c| ≤ ρ) :
    |defectSlope s β (2 ^ r * M_b)| ≤ 16 * (M_b : ℝ) ^ 4 * K₀ + ρ :=
  abs_defectSlope_le_of_pinnedBlock_osc_baseCells hs aSeq_h aSeq_f β r φ_h φ_f hφ_h hφ_f
    hsum_h hsum_f g_h g_f hosc_h hosc_f hshield

/- FORGED CONTROL. A false claim that must be rejected: the same hypotheses give the bound
   with the mismatch of the centres left out. The statement that holds is taken from the
   module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ)
    {M_b : ℕ} [NeZero M_b] (r : ℕ)
    (φ_h : Site4D (boxHalf4D M_b) → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : Site4D (boxFull4D M_b) → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U)
    (g_h : Site4D (boxHalf4D M_b) → ℝ) (g_f : Site4D (boxFull4D M_b) → ℝ) {K₀ ρ : ℝ}
    (hosc_h : ∀ (c : Site4D (boxHalf4D M_b)) (V : Link4D (boxHalf4D M_b) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V - g_h c| ≤ K₀ / 2)
    (hosc_f : ∀ (c : Site4D (boxFull4D M_b)) (V : Link4D (boxFull4D M_b) → G),
      |pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V - g_f c| ≤ K₀ / 2)
    (hshield : |2 * ∑ c, g_h c - ∑ c, g_f c| ≤ ρ) :
    |defectSlope s β (2 ^ r * M_b)| ≤ 16 * (M_b : ℝ) ^ 4 * K₀ := by
  have htrue : |defectSlope s β (2 ^ r * M_b)| ≤ 16 * (M_b : ℝ) ^ 4 * K₀ + ρ :=
    abs_defectSlope_le_of_pinnedBlock_osc_baseCells hs aSeq_h aSeq_f β r φ_h φ_f hφ_h hφ_f
      hsum_h hsum_f g_h g_f hosc_h hosc_f hshield
  exact htrue
