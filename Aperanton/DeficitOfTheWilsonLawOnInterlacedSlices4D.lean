import Aperanton.AClippedProductOfMarginalsForTwoWilsonUpdates4D

/-!
# Joint versus independent observations on interlaced Wilson slices

The observations are whole spatial configurations. Retain one such
configuration at each of two distinct offsets in every period, and
integrate the remaining spatial variables and all the temporal links.
If the retained spectral trace exceeds the cold threshold, the joint
density falls detectably below even a small multiple of the independent
density somewhere. Quantify the integrated shortfall for every period
dividing the averaging interval, on the exponential Wilson distribution.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D (variance variance_ge hot_strip)
open Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D
open Aperanton.ConditionalIndependenceAcrossStaggeredWilsonSlices4D (cut_of_left)
open Aperanton.OneInteriorWilsonAverageAtEveryResamplingScale4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound matrixError matrixError_summable wall1_of_low)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)
open Aperanton.MixedWilsonSweepsOnTheTwoLoopIntervals4D (length_identity)
open Aperanton.AClippedProductOfMarginalsForTwoWilsonUpdates4D

namespace Aperanton.DeficitOfTheWilsonLawOnInterlacedSlices4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ}

def grid [∀ i, NeZero (S i)] (n d a : ℕ) : Mask S where
  links i := if n ≤ i ∧ i < 2 * n + d ∧ i % d = a then ∅ else univ
  sites _ := univ

def both (m r : Mask S) : Mask S where
  links i := m.links i ∩ r.links i
  sites i := m.sites i ∩ r.sites i

theorem both_left (m r : Mask S) : Within (both m r) m :=
  ⟨fun _ ↦ inter_subset_left,fun _ ↦ inter_subset_left⟩

theorem both_right (m r : Mask S) : Within (both m r) r :=
  ⟨fun _ ↦ inter_subset_right,fun _ ↦ inter_subset_right⟩

variable [∀ i, NeZero (S i)]

theorem covered (n d : ℕ) {a b : ℕ} (h : a ≠ b) :
    Cover (S := S) (grid n d a) (grid n d b) := by
  refine ⟨?_, fun _ y ↦ Or.inl (mem_univ y)⟩
  intro i e
  by_cases he : i % d = a
  · right
    simp [grid,he,h]
  · left
    simp [grid,he]

theorem next_offset {d a : ℕ} (ha : a < d) (i : ℕ) :
    ∃ r, i ≤ r ∧ r < i + d ∧ r % d = a := by
  have h := Nat.mod_add_div i d
  have hl := Nat.mod_lt i (by omega : 0 < d)
  by_cases he : i % d ≤ a
  · refine ⟨a + d * (i / d),by omega,by omega,?_⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · refine ⟨a + d * (i / d + 1),?_,?_,?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem grid_mesh (n : ℕ) {d a : ℕ} (ha : a < d) :
    Mesh (S := S) (grid n d a) n d := by
  intro i hi hj
  obtain ⟨r,hr,hs,he⟩ := next_offset ha i
  refine ⟨r,hr,hs,cut_of_left _ _ ?_⟩
  simp [grid,he,hi.trans hr,show r < 2 * n + d by omega]

/-- A lower bound for the deficit, in units of the total mass squared. -/
theorem deficit_arithmetic {x y v z k δ θ : ℝ} (hz : 0 < z) (ht : 0 ≤ θ) (ho : θ ≤ 1)
    (hk : 12000000 ≤ θ * k ^ 2)
    (hx : k ^ 2 * x ≤ 2 * z) (hy : k ^ 2 * y ≤ 2 * z) (hv : z / 600000 ≤ v)
    (hu : θ * z * v ≤ (θ + 2) * z * x + 2 * z * y + 4 * δ) :
    θ * z ^ 2 / 4800000 ≤ δ := by
  have hp : 0 < k ^ 2 := by
    by_contra! he
    exact (by norm_num : ¬ (12000000 : ℝ) ≤ 0)
      (hk.trans (mul_nonpos_of_nonneg_of_nonpos ht he))
  have ha := mul_le_mul_of_nonneg_left hv (mul_nonneg ht hz.le)
  have hb := mul_le_mul_of_nonneg_left (ha.trans hu) hp.le
  have hc := mul_le_mul_of_nonneg_left hx (mul_nonneg
    (show 0 ≤ θ + 2 by linarith) hz.le)
  have hd := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * z by positivity)
  have he := mul_le_mul_of_nonneg_right hk (sq_nonneg z)
  have hf := mul_le_mul_of_nonneg_right ho (sq_nonneg z)
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hb,hc,hd,he,hf]

theorem remove_period {n d k : ℕ} (hd : 0 < d) (he : n = d * k)
    {x z : ℝ} (hx : (n : ℝ) ^ 2 * x ≤ 2 * (d : ℝ) ^ 2 * z) :
    (k : ℝ) ^ 2 * x ≤ 2 * z := by
  rw [he,Nat.cast_mul,mul_pow] at hx
  apply (mul_le_mul_iff_right₀ (show 0 < (d : ℝ) ^ 2 by positivity)).mp
  linarith only [hx]

section Strip

variable {t : ℝ} {p : ℕ} {c : Modes S p}
variable (ht : 0 ≤ t) (hc : gramEig G S R t p c = gramTopEig G S R t p)
  (u : Config S) (N : ℕ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "Q" => cylinder ht hc u N
local notation "Qc" => cylinder_cont ht hc u N
local notation "Qp" => cylinder_pos ht hc u N
local notation "U" => consecutive ht hc u N
local notation "Z" => weight πN Q

def deficit (n d a b : ℕ) (θ : ℝ) :=
  let m : Mask S := grid n d a
  let r : Mask S := grid n d b
  shortfall m r (both m r) Q θ / Z ^ 2

theorem strip_deficit {n : ℕ}
    (hq : ∀ x, Tube (Real.log 2) (pathWeight ht hc u N x) (Q x))
    (hn : 0 < n) (he : N = 4 * n - 1)
    (hv : gramTopEig G S R t p / 300000 ≤ variance ht hc u N N)
    {d k a b : ℕ} (hk : n = d * k) (ha : a < d) (hb : b < d) (hab : a ≠ b)
    {θ : ℝ} (ht' : 0 ≤ θ) (ho : θ ≤ 1) (hs : 12000000 ≤ θ * (k : ℝ) ^ 2) :
    θ / 4800000 ≤ deficit ht hc u N n d a b θ := by
  obtain ⟨hz,hf,_,_,hfloor⟩ := consecutive_floor ht hc u N hq hn he hv
  let m : Mask S := grid n d a
  let r : Mask S := grid n d b
  have hu (i : ℕ) (hi : i < d) :=
    remove_period (by omega : 0 < d) hk (consecutive_cut ht hc u N hq
      (by omega : 3 * n ≤ N) hn (show d ∣ n from ⟨k,hk⟩) (grid_mesh n hi))
  obtain ⟨v,hv'⟩ := variance_bound Qc Qp (covered n d hab) (both_left m r) (both_right m r)
    ht' hf
  have hδ := deficit_arithmetic hz ht' ho hs (hu a ha) (hu b hb) (hfloor v) hv'
  apply (le_div_iff₀ (show 0 < Z ^ 2 by positivity)).mpr
  linarith only [hδ]

end Strip

/-- At one endpoint pin the same deficit bound holds for every pair
of offsets and every divisor of the interior interval. -/
def PoorOverlap (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let n := 2 ^ (j - 3) * M
  ∃ (ht : 0 ≤ t) (c : label l j)
    (hc : gramEig G (space l) R t (4 * j) c = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)),
    ∀ (d k a b : ℕ), n = d * k → a < d → b < d → a ≠ b →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 12000000 ≤ θ * (k : ℝ) ^ 2 →
        θ / 4800000 ≤ deficit ht hc u (l / 2 - 1) n d a b θ

theorem hot_deficit (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 94 < lowTrace M j t → PoorOverlap M j t := by
  have hv := (matrixError_summable M).tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop (120 : ℕ), hv.eventually
    (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))] with j hj he t hβ h
  let l := 2 ^ j * M
  let m := l / 2 - 1
  let n := 2 ^ (j - 3) * M
  have hl : l = 8 * n := length_identity (by omega : 3 ≤ j) M
  have hn : 0 < n := Nat.mul_pos (by positivity) (NeZero.pos M)
  have hN : m = 4 * n - 1 := by omega
  have ht := (band_bound hj hβ).1.le
  obtain ⟨c,hc⟩ := exists_gramEig_eq_top G (space l) R t (4 * j)
  obtain ⟨u,_,_,_,_,hw,_⟩ := hot_strip M hj hβ h hc
  have hQ := fun a ↦ (physical_tube M hj hβ hc u a).enlarge he.le
  refine ⟨ht,c,hc,u,?_⟩
  intro d k a b hk ha hb hab θ ht' ho hs
  exact strip_deficit ht hc u m hQ hn hN (variance_ge ht hc u m hw m)
    hk ha hb hab ht' ho hs

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

theorem wall1_of_overlap (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, ¬ PoorOverlap M j t) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_low M
  filter_upwards [h, hot_deficit M] with j hj hi
  obtain ⟨t,hβ,ht⟩ := hj
  exact ⟨t,hβ,le_of_not_gt (fun hh ↦ ht (hi t hβ hh))⟩

end Aperanton.DeficitOfTheWilsonLawOnInterlacedSlices4D
