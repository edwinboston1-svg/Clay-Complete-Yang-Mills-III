import Aperanton.LayerEnergyOfSpacedWilsonObservations4D

/-!
# Spaced spatial observations of a pinned Wilson strip

At each observation time use the score predicted by the spatial
slice alone. The pair moment of any two scores is the variance of the
later one. Their successive squared differences therefore telescope.
The observations are bounded and invariant under all transformations
of the temporal links and under arbitrary spatial gauge changes.

Carry the lower variance bound and the total variation estimate from
the polynomial strip to the exponential Wilson law, and then control
the energy of replacing an entire group of separated columns.
-/

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (no_change)
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (pairing square_cost)
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D (straight)
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D (Uniform)
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D (Bounded Reads)
open Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D

namespace Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}

local notation "X" => Config S
local notation "Z" => Link3D S
local notation "D" => Field S
local notation "μS" => sliceHaar3D G S
local notation "μD" => Measure.prod μS (siteHaar3D G S)
local notation "Λ" => gramTopEig G S R t k

variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)
    (x : Config S) (N : ℕ)

local notation "Ω" => History S N
local notation "πN" => product μD N
local notation "V" => variance ht hb x N
local notation "U" => signal ht hb x N
local notation "W" => law ht hb x N
local notation "P" => pathWeight ht hb x N
local notation "Q" => cylinder ht hb x N
local notation "avg" => evalAt (N := N) μD (startMass ht hb x N) (jump ht hb x N)

def read (i : ℕ) : C(Ω, ℝ) :=
  ⟨fun a ↦ U i (coord i a).1, (signal_cont ht hb x N i).comp (continuous_fst.comp (coord_cont i))⟩

local notation "F" => read ht hb x N

theorem read_bounded (i : ℕ) : Bounded (F i) := fun _ ↦ signal_abs ht hb x N i _

theorem read_at {i : ℕ} (hi : i ≤ N) (e : Z) : Reads e N i (F i) := by
  intro s _ hs a c
  change U i _ = U i _
  rw [no_change (straight e) s hi hs]

theorem read_early {i j : ℕ} (hi : i ≤ j) : Early j (F i) := by
  intro a c h
  change U i (coord i a).1 = U i (coord i c).1
  rw [h i hi]

theorem read_carries {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N) :
    Carries ht hb x N j (F i) (U j) := by
  induction j, hi using Nat.le_induction with
  | base =>
    intro g hg
    have hu : Continuous (fun p : D ↦ U i p.1) :=
      (signal_cont ht hb x N i).comp continuous_fst
    have he := terminal ht hb x N hj (fun p ↦ U i p.1 * g p) (hu.mul hg)
    simp only [mul_assoc]
    exact he
  | succ j hn ih =>
    exact advance ht hb x N hj (F i).continuous (read_early ht hb x N hn)
      (signal_cont ht hb x N j) (ih (by omega)) (transport_predict ht hb x N j)

theorem read_pair {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N) :
    pairing P (F i) (F j) = V j := by
  have he : Early j (fun a ↦ F i a * F j a) := by
    intro a c h
    exact congrArg₂ (· * ·) (read_early ht hb x N hi a c h)
      (read_early ht hb x N le_rfl a c h)
  have hh := read_carries ht hb x N hi hj (fun p ↦ U j p.1)
    ((signal_cont ht hb x N _).comp continuous_fst)
  change avg N (fun a ↦ F i a * F j a) = _
  refine (cut_at (chain_rule ht hb x N) hj le_rfl (f := fun a ↦ F i a * F j a)
    ((F i).continuous.mul (F j).continuous) he).trans ?_
  refine hh.trans ?_
  rw [integral_prod _ (cInt (f := fun p : D ↦ W j p.1 * U j p.1 * U j p.1)
    ((((law_cont ht hb x N j).comp continuous_fst).mul
      ((signal_cont ht hb x N j).comp continuous_fst)).mul
        ((signal_cont ht hb x N j).comp continuous_fst)))]
  simp only [integral_const, probReal_univ, one_smul, variance, sq, mul_assoc]

theorem read_center {i : ℕ} (hi : i ≤ N) : avg N (F i) = 0 := by
  rw [cut_at (chain_rule ht hb x N) hi le_rfl (F i).continuous (read_early ht hb x N le_rfl)]
  refine (terminal ht hb x N hi (fun p ↦ U i p.1)
    ((signal_cont ht hb x N i).comp continuous_fst)).trans ?_
  rw [integral_prod _ (cInt (f := fun p : D ↦ W i p.1 * U i p.1)
    (((law_cont ht hb x N i).comp continuous_fst).mul
      ((signal_cont ht hb x N i).comp continuous_fst)))]
  simp only [integral_const, probReal_univ, one_smul, law_centered ht hb x N hi]

theorem read_loss {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N) :
    cost πN P (F i) (F j) = V i - V j := by
  rw [square_cost (path_cont ht hb x N), read_pair ht hb x N le_rfl (hi.trans hj),
    read_pair ht hb x N le_rfl hj, read_pair ht hb x N hi hj]
  ring

theorem read_total {n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ i ≤ n, τ i ≤ N)
    (hm : ∀ i < n, τ i ≤ τ (i + 1)) :
    ∑ i ∈ range n, cost πN P (F (τ i)) (F (τ (i + 1))) ≤ Λ := by
  have he : ∑ i ∈ range n, cost πN P (F (τ i)) (F (τ (i + 1))) =
      ∑ i ∈ range n, (V (τ i) - V (τ (i + 1))) :=
    sum_congr rfl fun i hi ↦ read_loss ht hb x N (hm i (mem_range.mp hi))
      (hτ (i + 1) (mem_range.mp hi))
  rw [he, sum_range_sub' (fun i ↦ V (τ i))]
  exact (sub_le_self _ (integral_nonneg fun _ ↦ mul_nonneg
    (law_pos ht hb x N _ _).le (sq_nonneg _))).trans
    (variance_le ht hb x N (hτ 0 (Nat.zero_le n)))

def sampled (n : ℕ) (τ : ℕ → ℕ) := average n fun i ↦ F (τ i)

def Spatial (f : Ω → ℝ) : Prop :=
  ∀ a c, (∀ i ≤ N, ∃ g : Site3D S → G, (coord i c).1 = gauge3D g (coord i a).1) → f c = f a

theorem sampled_spatial {n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ i ≤ n, τ i ≤ N) :
    Spatial (S := S) N (sampled ht hb x N n τ) := by
  intro a c h
  rw [sampled, average_apply, average_apply]
  refine congrArg (_ * ·) (sum_congr rfl fun i hi ↦ ?_)
  obtain ⟨g,hg⟩ := h (τ i) (hτ _ (mem_range.mp hi).le)
  change U (τ i) (coord (τ i) c).1 = U (τ i) (coord (τ i) a).1
  rw [hg, score_inv ht hb x N _ g _]

theorem sampled_interior {n : ℕ} {τ : ℕ → ℕ}
    (hτ : ∀ i < n, (N - 1) / 4 ≤ τ i ∧ τ i + (N - 1) / 4 ≤ N) :
    Interior N (sampled ht hb x N n τ) := by
  intro a c h
  rw [sampled, average_apply, average_apply]
  refine congrArg (_ * ·) (sum_congr rfl fun i hi ↦ ?_)
  obtain ⟨hl,hu⟩ := hτ i (mem_range.mp hi)
  change U (τ i) (coord (τ i) a).1 = U (τ i) (coord (τ i) c).1
  rw [h _ hl hu]

theorem sampled_center {n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ i ≤ n, τ i ≤ N) :
    (∫ a, P a * sampled ht hb x N n τ a ∂πN) = 0 := by
  have he (i : ℕ) (hi : i ∈ range n) : avg N (F (τ i)) = 0 :=
    read_center ht hb x N (hτ _ (mem_range.mp hi).le)
  change avg N (sampled ht hb x N n τ) = 0
  have hs : ⇑(sampled ht hb x N n τ) = fun a ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, F (τ i) a :=
    funext fun _ ↦ average_apply _ _ _
  rw [hs, avg_scale ht hb x N, avg_sum ht hb x N _ (fun i ↦ ⇑(F (τ i)))
    (fun i ↦ (F _).continuous), sum_eq_zero he, mul_zero]

theorem sampled_variance {n : ℕ} (hn : 0 < n) {τ : ℕ → ℕ} (hτ : ∀ i ≤ n, τ i ≤ N) :
    V N ≤ ∫ a, P a * sampled ht hb x N n τ a ^ 2 ∂πN := by
  refine avg_floor ht hb x N _ (sampled ht hb x N n τ).continuous ?_
  change pairing P (sampled ht hb x N n τ) (F N) = _
  unfold sampled
  rw [pairing_average (path_cont ht hb x N)]
  have hs : (∑ i ∈ range n, pairing P (F (τ i)) (F N)) = ∑ _ ∈ range n, V N :=
    sum_congr rfl fun _ hi ↦ read_pair ht hb x N (hτ _ (mem_range.mp hi).le) le_rfl
  rw [hs, sum_const,card_range,nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_mul]

section Transfer

variable (hQ : ∀ a : History S N, Tube (Real.log 2)
    (pathWeight ht hb x N a) (cylinder ht hb x N a))

include hQ in
theorem mass_bounds : Λ ≤ weight πN Q ∧ weight πN Q ≤ 2 * Λ := by
  have he : weight πN P = Λ := path_mass ht hb x N
  have h := weight_tube πN (path_cont ht hb x N) (cylinder_cont ht hb x N) hQ
  rwa [he, Real.exp_log (by norm_num)] at h

include hQ in
theorem sampled_floor {n : ℕ} (hn : 0 < n) {τ : ℕ → ℕ} (hτ : ∀ i ≤ n, τ i ≤ N)
    (hv : Λ / 300000 ≤ V N) (s : ℝ) :
    weight πN Q / 600000 ≤ cost πN Q (sampled ht hb x N n τ) (fun _ ↦ s) := by
  have h₁ := (mass_bounds ht hb x N hQ).2
  have h₂ := sampled_variance ht hb x N hn hτ
  have h₃ := center_min πN (path_cont ht hb x N) (path_pos ht hb x N)
    (sampled ht hb x N n τ).continuous (sampled_center ht hb x N hτ) s
  refine le_trans ?_ ((cost_tube πN (path_cont ht hb x N) (cylinder_cont ht hb x N)
    hQ (sampled ht hb x N n τ).continuous continuous_const).1)
  linarith only [h₁,h₂,h₃,hv]

include hQ in
theorem read_total_wilson {n : ℕ} {τ : ℕ → ℕ} (hτ : ∀ i ≤ n, τ i ≤ N)
    (hm : ∀ i < n, τ i ≤ τ (i + 1)) :
    ∑ i ∈ range n, cost πN Q (F (τ i)) (F (τ (i + 1))) ≤ 2 * weight πN Q := by
  have hu := sum_le_sum (s := range n) fun i _ ↦
    (cost_tube πN (path_cont ht hb x N) (cylinder_cont ht hb x N)
      hQ (F (τ i)).continuous (F (τ (i + 1))).continuous).2
  rw [← Finset.mul_sum, Real.exp_log (by norm_num)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left ((read_total ht hb x N hτ hm).trans
    (mass_bounds ht hb x N hQ).1) (by norm_num))

include hQ in
theorem sampled_layer (hS : ∀ i, 2 ≤ S i)
    {ε : ℝ} (hε : 0 ≤ ε) {r d : ℕ} (h : Uniform t (1 + ε) r)
    (hd : d = 4 * (r + 1)) {n : ℕ} (hn : 0 < n)
    {τ : ℕ → ℕ} (hτ : ∀ i ≤ n, τ i ≤ N) (hm : ∀ i < n, τ i ≤ τ (i + 1))
    (hs : ∀ i < n, ∀ j ≤ n, i ≠ j → τ i + d ≤ τ j ∨ τ j + d ≤ τ i)
    {L : List (Link3D S)} (hl : L.Pairwise Separate) :
    let f := sampled ht hb x N n τ
    (n : ℝ) ^ 2 * cost πN Q f (layer ht hb x L f) ≤
      (2 + ((n : ℝ) ^ 2 + 2 * n) * L.length * (2 * ε)) * weight πN Q := by
  have hh := spaced_energy ht hb x hl hS hε h hd hn τ hτ hs
    (fun i ↦ F (τ i)) (fun i _ ↦ read_bounded ht hb x N (τ i))
    (fun i hi e _ ↦ read_at ht hb x N (hτ i hi) e)
  refine hh.trans ?_
  conv_rhs => rw [add_mul]
  refine add_le_add (read_total_wilson ht hb x N hQ hτ hm) (le_of_eq ?_)
  ring

end Transfer

end Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D
