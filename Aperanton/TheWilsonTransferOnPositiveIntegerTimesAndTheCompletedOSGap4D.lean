import Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
import Aperanton.TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D
import Aperanton.TwoLoopRescaledSchedule4D

/-!
# Positive integer times suffice for the Wilson vacuum test

Use the centered matrix element of a wave which represents a field
already shifted by half a physical time unit. Its squared norm matches
the connected form at time one. The contact at time zero never has to
converge. Only diagonal limits on generators are required. The datum,
generation, convergence and a nonzero signal are separate inputs.
-/

noncomputable section

open Filter Topology MeasureTheory
open Aperanton Aperanton.W4Bridge Aperanton.OutsideDatum
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (energy evolve energy_nonneg)
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.SU2StapledNormalizer4D (chi)

namespace Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)

def connected (x : E) (t : ℝ) : ℝ := D.S x (D.shift t x) - D.S x D.u0 ^ 2

theorem decreasing (x : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    connected D x t ≤ connected D x s := by
  have ht := hs.trans hst
  rw [connected, connected, cluster_eq D ht, cluster_eq D hs]
  have hu : 0 ≤ (t-s)/2 := by linarith
  have he : t/2 = (t-s)/2 + s/2 := by ring
  rw [he, D.shift_add hu (by positivity)]
  exact os_shift_contraction D hu _

/-- The time-zero value here belongs to the given OS datum alone. -/
theorem cluster_from_integers {x : E} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ k : ℕ, connected D x (k+1) ≤ Real.exp (-(k : ℝ) * γ) * connected D x 1) :
    Clusters D γ x := by
  have h₀ : 0 ≤ connected D x 0 := cluster_nonneg D le_rfl x
  refine ⟨connected D x 0 * Real.exp (2*γ), fun t ht ↦ ?_⟩
  rw [abs_of_nonneg (cluster_nonneg D ht x), mul_assoc, ← Real.exp_add]
  change connected D x t ≤ _
  by_cases h₁ : t < 1
  · refine (decreasing D x le_rfl ht).trans ?_
    have he : 1 ≤ Real.exp (2 * γ + -γ * t) :=
      Real.one_le_exp_iff.mpr (by nlinarith)
    exact le_mul_of_one_le_right h₀ he
  · let k := ⌊t - 1⌋₊
    have hk : (k : ℝ) + 1 ≤ t := by
      have hu : (k : ℝ) ≤ t-1 := Nat.floor_le (by linarith)
      linarith
    have hk' : t-1 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ((decreasing D x (by positivity) hk).trans (h k)).trans ?_
    rw [mul_comm (connected D x 0)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (decreasing D x le_rfl zero_le_one) (cluster_nonneg D zero_le_one x) (Real.exp_pos _).le

theorem gap_from_generators {γ : ℝ} (hγ : 0 < γ) {U : Set E} (hspan : Submodule.span ℝ U = ⊤)
    (h : ∀ x ∈ U, ∀ k : ℕ, connected D x (k+1) ≤
      Real.exp (-(k : ℝ) * γ) * connected D x 1) : OSHasMassGap D γ := by
  have hall (x : E) : Clusters D γ x := by
    have hx : x ∈ Submodule.span ℝ U := by rw [hspan]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ Clusters D γ y) ?_ ?_ ?_ ?_ hx
    · exact fun y hy ↦ cluster_from_integers D hγ (h y hy)
    · exact clusters_zero D γ
    · exact fun _ _ _ _ hu hv ↦ clusters_add D hu hv
    · exact fun a _ _ hu ↦ clusters_smul D a hu
  unfold Clusters at hall
  choose K hK using hall
  exact Aperanton.OutsideGap.osHasMassGap_of_cluster D hγ K fun x {t} ht ↦ hK x t ht

/-- A positive connected signal at one strictly positive time exhibits
an excitation which is still nonzero after positive-time propagation. -/
theorem survives {x : E} (h : 0 < connected D x 1) :
    ∃ ψ : OSHilbert D, inner ℝ (osVacuum D) ψ = 0 ∧ osSemigroup D 1 ψ ≠ 0 := by
  refine ⟨osEmbed D (centre D x), ?_, ?_⟩
  · rw [osVacuum, osEmbed_inner, centre_vac]
  · intro hz
    have he : inner ℝ (osEmbed D (centre D x)) (osSemigroup D 1 (osEmbed D (centre D x))) =
        connected D x 1 := by
      rw [osSemigroup_embed D zero_le_one, osEmbed_inner, form_centre_shift D zero_le_one,
        connected, sq]
    rw [hz, inner_zero_right] at he
    exact h.ne he

/-- Rounding is done separately at each cutoff with the original spacing. -/
theorem physical_time {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hz : Tendsto a atTop (𝓝 0))
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i ↦ (⌊s / a i⌋₊ : ℝ) * a i) atTop (𝓝 s) := by
  have h₁ : Tendsto (fun i ↦ s - a i) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds ?_ ?_
  · intro i
    have hu := (div_lt_iff₀ (ha i)).mp (Nat.lt_floor_add_one (s / a i))
    dsimp only
    linarith
  · intro i
    exact (le_div_iff₀ (ha i)).mp (Nat.floor_le (div_nonneg hs (ha i).le))

local notation "G" => SU2Group

section Limit

variable (m : ℕ → ℕ) (β a l : ℕ → ℝ)
  (v : ∀ i, WilsonSlice G (m i) → ℝ)

local notation "σ" i:max => sliceHaar3D G (spatial (m i))
local notation "K" i:max => wilsonLayer su2GaugeCarrier (β i) (spatial (m i))

/-- No estimate on the size of the lifts is included. One means the
positive physical offset, and k counts subsequent whole physical units. -/
def Matches (L : Filter ℕ) (x : E) (f : ∀ i, WilsonSlice G (m i) → ℝ) : Prop :=
  (∀ᶠ i in L, Continuous (f i) ∧ (∫ z, v i z * f i z ∂(σ i)) = 0) ∧
  ∀ k : ℕ, Tendsto (fun i ↦ matrixElement (σ i) (K i) (l i) (f i) (f i)
    ⌊(k : ℝ) / a i⌋₊) L (𝓝 (connected D x (k+1)))

theorem matched_norm {L : Filter ℕ} {x : E} {f : ∀ i, WilsonSlice G (m i) → ℝ}
    (h : Matches D m β a l v L x f) :
    Tendsto (fun i ↦ energy (σ i) (f i)) L (𝓝 (connected D x 1)) := by
  simpa [matrixElement, energy, sq] using h.2 0

theorem integer_bound {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop)
    (ha : ∀ i, 0 < a i) (hz : Tendsto a atTop (𝓝 0))
    {γ : ℝ} (hrow : ∀ᶠ i in L, VacuumEstimate (spatial (m i)) (β i) (l i) (v i) (a i) γ)
    {x : E} {f : ∀ i, WilsonSlice G (m i) → ℝ}
    (h : Matches D m β a l v L x f) (k : ℕ) :
    connected D x (k+1) ≤ Real.exp (-(k : ℝ) * γ) * connected D x 1 := by
  let N (i : ℕ) := ⌊(k : ℝ) / a i⌋₊
  have ht : Tendsto (fun i ↦ (N i : ℝ) * a i) L (𝓝 (k : ℝ)) :=
    (physical_time ha hz (Nat.cast_nonneg k)).mono_left hL
  have he := matched_norm D m β a l v h
  have hb := (((ht.neg.mul_const γ).rexp).mul he)
  refine le_of_tendsto_of_tendsto (h.2 k) hb ?_
  filter_upwards [hrow, h.1] with i hi hf
  have hu := (hi.2.2.2.2.2.2 (f i) hf.1 hf.2 (N i)).2 (f i) hf.1
  let d := -((N i : ℝ) * a i) * γ
  have hh : Real.exp (-2 * ((N i : ℝ) * a i) * γ) * energy (σ i) (f i) * energy (σ i) (f i) =
      (Real.exp d * energy (σ i) (f i)) ^ 2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show d+d = -2 * ((N i : ℝ) * a i) * γ by
      unfold d; ring, sq]
    ring
  rw [hh] at hu
  exact (le_abs_self _).trans ((sq_le_sq.mp hu).trans_eq
    (abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (energy_nonneg _ _))))

/-- The completion and uniqueness are those of the supplied OS datum.
No convergence of any off-diagonal pair of distinct generators is needed here. -/
theorem gap_of_matching {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop)
    (ha : ∀ i, 0 < a i) (hz : Tendsto a atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ)
    (hrow : ∀ᶠ i in L, VacuumEstimate (spatial (m i)) (β i) (l i) (v i) (a i) γ)
    {U : Set E} (hspan : Submodule.span ℝ U = ⊤)
    (h : ∀ x ∈ U, ∃ f, Matches D m β a l v L x f) : OSHasMassGap D γ := by
  apply gap_from_generators D hγ hspan
  intro x hx
  obtain ⟨f,hf⟩ := h x hx
  exact integer_bound D m β a l v hL ha hz hrow hf

theorem survives_of_floor {L : Filter ℕ} [L.NeBot] {x : E}
    {f : ∀ i, WilsonSlice G (m i) → ℝ} (h : Matches D m β a l v L x f)
    {ε : ℝ} (hε : 0 < ε) (hf : ∀ᶠ i in L, ε ≤ energy (σ i) (f i)) :
    ∃ ψ : OSHilbert D, inner ℝ (osVacuum D) ψ = 0 ∧ osSemigroup D 1 ψ ≠ 0 :=
  survives D (hε.trans_le (ge_of_tendsto (matched_norm D m β a l v h) hf))

end Limit

/-- The extra infrared doubling ensures an integral half of the short circle. -/
def halfIndex (M : ℕ) (K : ℕ → ℕ) (i : ℕ) := 2 ^ K i * dyadicConfBase M i - 1

theorem short_period {M : ℕ} (hM : 0 < M) (K : ℕ → ℕ) (i : ℕ) :
    2 * (halfIndex M K i + 1) = 2 ^ (K i + 1) * dyadicConfBase M i := by
  have hp := Nat.mul_pos (Nat.two_pow_pos (K i)) (dyadicConfBase_pos hM i)
  rw [halfIndex, Nat.sub_add_cancel hp, pow_succ', mul_assoc]

theorem full_side {M : ℕ} (hM : 0 < M) (K : ℕ → ℕ) (i : ℕ) (j : Fin 3) :
    spatial (halfIndex M K i) j = twoLoopTorusSide M (fun r ↦ K r + 1) i := by
  change 2 * (2 * (halfIndex M K i + 1)) = _
  rw [short_period hM]
  rfl

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "c₁" => oneLoopBetaSlope4D G L₂
local notation "coupling" => twoLoopBetaSchedule G L₂

/-- The positive waves are chosen before the generating fields. Coldness
is required eventually on the same filter as the matching, at one base.
The estimate is uniform in the number of infrared doublings. -/
theorem two_loop_bridge {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {β₁ : ℝ} {e : ℕ → ℝ} (hβ : 2 * c₁ ≤ β₁) (he : ∀ i, -c₁ ≤ e i)
    (K : ℕ → ℕ) {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop)
    (hcold : ∀ᶠ i in L, swapDefect4D G chi (coupling β₁ e i) (dyadicConfBase M i) ≤ 1 / 80) :
    ∃ (l : ℕ → ℝ) (v : ∀ i, WilsonSlice G (halfIndex M K i) → ℝ),
      (∀ᶠ i in L, VacuumEstimate (spatial (halfIndex M K i)) (coupling β₁ e i) (l i) (v i)
        (twoLoopSpacing ℓ M i) (Real.log (25/2) / ℓ)) ∧
      ∀ U : Set E, Submodule.span ℝ U = ⊤ →
        (∀ x ∈ U, ∃ f, Matches D (halfIndex M K) (coupling β₁ e) (twoLoopSpacing ℓ M)
          l v L x f) → OSHasMassGap D (Real.log (25/2) / ℓ) := by
  have hs := twoLoopSpacing_properties hℓ hM
  have ht := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L₂ hβ he).2.1
  have hh (i : ℕ) : ∃ l v, swapDefect4D G chi (coupling β₁ e i) (dyadicConfBase M i) ≤ 1 / 80 →
      VacuumEstimate (spatial (halfIndex M K i)) (coupling β₁ e i) l v (twoLoopSpacing ℓ M i)
        (Real.log (25/2) / ℓ) := by
    by_cases h : swapDefect4D G chi (coupling β₁ e i) (dyadicConfBase M i) ≤ 1 / 80
    · obtain ⟨l,v,hv⟩ := all_times_of_cold (ht i).le h hℓ (hs.2.1 i)
        (K i + 1) (halfIndex M K i) (short_period hM K i)
      exact ⟨l,v,fun _ ↦ hv⟩
    · exact ⟨1,fun _ ↦ 1,fun hu ↦ (h hu).elim⟩
  choose l v hrow using hh
  have h := hcold.mono fun i hi ↦ hrow i hi
  refine ⟨l,v,h,fun U hu hm ↦ ?_⟩
  exact gap_of_matching D (halfIndex M K) (coupling β₁ e) (twoLoopSpacing ℓ M)
    l v hL hs.1 hs.2.2.2 (div_pos (Real.log_pos (by norm_num)) hℓ) h hu hm

end Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D
