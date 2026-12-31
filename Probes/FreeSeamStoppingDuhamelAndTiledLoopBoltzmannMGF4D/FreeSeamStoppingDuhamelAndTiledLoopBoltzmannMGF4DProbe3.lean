import Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

set_option autoImplicit false

namespace Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4DProbe3

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.RegionConditionalExpectation4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

-- Third positive text (written 2026-12-02). The module's rows use the exact identity of
-- `FSSD1b` (its fifth conclusion) only through its sixth conclusion, a bound of every seam
-- plaquette's two covariances in absolute value. The three statements below put the exact
-- identity itself to work: a bound of the SIGNED seam sum at every seam coupling bounds the
-- conditional shift (S1); the termwise bounds give that summed bound with the seam count
-- (S2); together they give the step of the proof of `FSSD2a` (S3). So the summed hypothesis
-- of S1 is asked by less than the termwise hypotheses of `FSSD2a` and `FSSD2b`.

private theorem abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]

-- S1: the signed seam sum, bounded at every seam coupling of `(0, 1]`, bounds the shift.
theorem summed_seam_bound_bounds_the_conditional_shift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ (u_in : Subtype (domIntLinkPred M D) → G)
      (W₁ W₂ : Link4D (cube4 M) → G),
      Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₂))
    {B : ℝ}
    (hsum : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p)))| ≤ B) :
    |domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ| ≤ B := by
  have h := (freeSeam_zero_decoupling_and_exact_ftc_diff hs β D hΦ W hΦ_int).2.2.2.2.1
  rw [h]
  have key : ‖∫ t in (0 : ℝ)..1, (β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))))‖ ≤
      B * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      exact hsum t ht
  rw [Real.norm_eq_abs] at key
  simpa using key

-- S2: at one seam coupling, the termwise bounds give the summed bound with the seam count.
theorem termwise_seam_bounds_give_the_summed_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ}
    (W : Link4D (cube4 M) → G) (t : ℝ) {B_two : ℝ}
    (hterm : ∀ p ∈ domSeamPlaqs M D,
      |domSeamCov G s β M D W t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
        |fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))| ≤ B_two) :
    |β * ∑ p ∈ domSeamPlaqs M D,
        (domSeamCov G s β M D W t Φ
            (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p)) -
          fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p)))| ≤
      β * (((domSeamPlaqs M D).card : ℝ) * B_two) := by
  rw [abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have hconst : (∑ _p ∈ domSeamPlaqs M D, B_two) = ((domSeamPlaqs M D).card : ℝ) * B_two := by
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun p hp ↦
    (abs_sub_le_add_abs _ _).trans (hterm p hp)).trans hconst.le

-- S3: S1 and S2 together give the step of the proof of `FSSD2a` (the module's lines 1460 to
-- 1467): the shift is at most `β * card(seam) * B_two`. The seam count is the one place where
-- the size of the seam enters.
theorem termwise_seam_bounds_bound_the_conditional_shift_by_the_seam_count
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G)
    (hΦ_int : ∀ (u_in : Subtype (domIntLinkPred M D) → G)
      (W₁ W₂ : Link4D (cube4 M) → G),
      Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₂))
    {B_two : ℝ}
    (hterm : ∀ p ∈ domSeamPlaqs M D, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |domSeamCov G s β M D W t Φ
          (fun u_in ↦ s (plaquetteHolonomy4D (patchDomLinks M D u_in W) p))| +
        |fullSeamCov G s β M D t Φ (fun U ↦ s (plaquetteHolonomy4D U p))| ≤ B_two) :
    |domCondExpect G s β M D Φ W - ymExpect4D G s β (cube4 M) Φ| ≤
      β * (((domSeamPlaqs M D).card : ℝ) * B_two) :=
  summed_seam_bound_bounds_the_conditional_shift hs β D hΦ W hΦ_int fun t ht ↦
    termwise_seam_bounds_give_the_summed_bound hβ D W t fun p hp ↦ hterm p hp t ht

#print axioms summed_seam_bound_bounds_the_conditional_shift
#print axioms termwise_seam_bounds_give_the_summed_bound
#print axioms termwise_seam_bounds_bound_the_conditional_shift_by_the_seam_count

end Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4DProbe3
