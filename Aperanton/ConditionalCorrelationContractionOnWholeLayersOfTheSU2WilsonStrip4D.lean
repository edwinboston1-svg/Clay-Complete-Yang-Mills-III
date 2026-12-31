/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LayerEnergyOfSpacedWilsonObservations4D

/-!
# Conditional contraction on a whole layer of the SU(2) Wilson strip

Subtract the conditional mean from each test before exchanging two
copies of a temporal gap. The conditional variance then pays the cost
of the exchange. For separated spatial columns the successive projections
are nested. Their variances add to a single variance, uniformly in the
number of columns. Each spatial colour is one such layer. Interactions
between different colours are not estimated here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (Route CutBound front front_sub)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D renaming norm → marginal
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (Ignores pairing pairing_comm renew renewed renew_test square_cost)
open Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D
  (joint_cut joint_eq ignore_less)
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D (straight)
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D (Uniform)
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
  (line_bound excess factor)
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D
  (Reads Bounded cylinder_gap_cut renew_symm)
open Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D (pairing_minus residual_minus residual_comm)
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D renaming residual → layerResidual

namespace Aperanton.WilsonLayerContraction

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep
variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ}
local notation "Z" => Link3D S
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "I" => Ioo 0 N

section Pair

variable {w : History S N → ℝ} (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (r : Route S) {s u v : Finset ℕ}

local notation "P" => renew hw hp r s

private lemma ortho (f g : Y) : pairing w (f - P f) (P g) = 0 := by
  rw [pairing_minus hw, pairing_comm w (P f), renew_test hw hp r s f _ (renewed hw hp r s g),
    pairing_comm w f, sub_self]

private lemma centre (f g : Y) :
    pairing w (f - P f) (g - P g) = pairing w f g - pairing w f (P g) := by
  rw [pairing_comm, pairing_minus hw, pairing_comm w (P g), ortho, sub_zero,
    pairing_comm w g, pairing_minus hw, pairing_comm w (P f), renew_symm hw hp r s g f]

private lemma off {b : Finset ℕ} (hb : b ⊆ s) {f : Y} (hf : Ignores r b f) :
    Ignores r b (f - P f) := by
  intro a z
  exact congrArg₂ HSub.hSub (hf a z) (ignore_less r (renewed hw hp r s f) hb a z)

/-- Centre before crossing the gap. The right side contains no norm bound on either test. -/
theorem centred_cut {ε : ℝ} (hu : u ⊆ s) (hv : v ⊆ s)
    (h : CutBound r s (marginal r u w) v (1 + ε))
    {f g : Y} (hf : Ignores r u f) (hg : Ignores r u g)
    (hf' : Ignores r v f) (hg' : Ignores r (s \ v) g) :
    2 * (1 + ε) * (pairing w f g - pairing w f (P g)) ≤
      ε * ((pairing w f f - pairing w f (P f)) + (pairing w g g - pairing w g (P g))) := by
  have he := joint_cut r hw hp hu hv h (f - P f) (g - P g)
    (off hw hp r hu hf) (off hw hp r hu hg) (off hw hp r hv hf')
    (off hw hp r sdiff_subset hg')
  rw [joint_eq r hw hp, ortho, square_cost hw, centre, centre, centre] at he
  linarith only [he]

end Pair

variable {β : ℝ} {m : ℕ} {q : Modes S m} (ht : 0 ≤ β)
    (hq : gramEig G S R β m q = gramTopEig G S R β m) (x : Config S)

local notation "Q" => cylinder ht hq x N
local notation "hc" => cylinder_cont ht hq x N
local notation "hp" => cylinder_pos ht hq x N
local notation "E" => layerResidual ht hq x
local notation "P" => layer ht hq x

private lemma one_column (e : Z) (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε)
    {n d : ℕ} (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1))
    {i j : ℕ} (hi : i + d ≤ j) (hj : j ≤ N)
    {f g : Y} (hf : Reads e N j f) (hg : Reads e N i g) :
    2 * (1 + ε) * E [e] f g ≤ ε * (E [e] f f + E [e] g g) := by
  have hi' := hi.trans hj
  have hu : Ioo i (i + d) ⊆ I := fun _ h ↦ by
    have := mem_Ioo.mp h
    exact mem_Ioo.mpr (by omega)
  have hv := front_sub I (i + 1)
  refine centred_cut hc hp (straight e) hu hv (cylinder_gap_cut e ht hq x hS
    (le_add_of_nonneg_right hε) h hd hi') (hf _ hu ?_) (hg _ hu left_notMem_Ioo)
    (hf _ hv ?_) (hg _ sdiff_subset ?_)
  · exact fun he ↦ hi.not_gt (mem_Ioo.mp he).2
  · intro he
    have := mem_range.mp (mem_inter.mp he).2
    omega
  · intro he
    exact (mem_sdiff.mp he).2 (mem_inter.mpr ⟨(mem_sdiff.mp he).1,
      mem_range.mpr (Nat.lt_succ_self _)⟩)

private lemma split {e : Z} {L : List Z} (hl : (e :: L).Pairwise Separate) (f g : Y) :
    E (e :: L) f g = E L f g + E [e] (P L f) (P L g) := by
  have hu : Omits L (P (e :: L) g) :=
    fun d hd ↦ layer_omits ht hq x hl g d (List.mem_cons_of_mem _ hd)
  have hv := layer_omits ht hq x (List.pairwise_cons.mp hl).2 g
  have h1 := layer_test ht hq x L f _ hu
  have h2 := layer_test ht hq x L f _ hv
  rw [pairing_comm Q _ f, pairing_comm Q _ (P L f)] at h1
  rw [pairing_comm Q _ f] at h2
  unfold layerResidual
  rw [show P [e] (P L g) = P (e :: L) g from rfl, h1, pairing_comm Q (P L f) (P L g), h2]
  ring

theorem positive_time (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε)
    {n d : ℕ} (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1))
    {i j : ℕ} (hi : i + d ≤ j) (hj : j ≤ N) {L : List Z} (hl : L.Pairwise Separate)
    {f g : Y} (hf : LocalAt L j f) (hg : LocalAt L i g) :
    2 * (1 + ε) * E L f g ≤ ε * (E L f f + E L g g) := by
  induction L with
  | nil => simp [layerResidual, layer_nil]
  | cons e L ih =>
    obtain ⟨he,hl'⟩ := List.pairwise_cons.mp hl
    have hu := ih hl' (fun a ha ↦ hf a (List.mem_cons_of_mem _ ha))
      (fun a ha ↦ hg a (List.mem_cons_of_mem _ ha))
    have hv := one_column ht hq x e hS hε h hd hi hj
      (layer_reads ht hq x he (hf e List.mem_cons_self))
      (layer_reads ht hq x he (hg e List.mem_cons_self))
    rw [split ht hq x hl, split ht hq x hl, split ht hq x hl]
    linarith only [hu, hv]

private lemma unordered (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε)
    {n d : ℕ} (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hs : i + d ≤ j ∨ j + d ≤ i)
    {L : List Z} (hl : L.Pairwise Separate) {f g : Y} (hf : LocalAt L i f) (hg : LocalAt L j g) :
    2 * (1 + ε) * E L f g ≤ ε * (E L f f + E L g g) := by
  rcases hs with hs|hs
  · rw [residual_comm ht hq x hl f g, add_comm (E L f f)]
    exact positive_time ht hq x hS hε h hd hs hj hl hg hf
  · exact positive_time ht hq x hS hε h hd hs hi hl hf hg

private lemma scale {L : List Z} (a : ℝ) (f g : Y) :
    E L (a • f) g = a * E L f g := by
  have he (g : Y) : pairing Q (a • f) g = a * pairing Q f g := by
    unfold pairing
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring)
  rw [layerResidual, layerResidual, he, he, mul_sub]

/-- Each separated layer inherits the same contraction coefficient as one column. -/
theorem layer_contraction (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε)
    {n d : ℕ} (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hs : i + d ≤ j ∨ j + d ≤ i)
    {L : List Z} (hl : L.Pairwise Separate) {f g : Y} (hf : LocalAt L i f) (hg : LocalAt L j g) :
    2 * (1 + ε) * |E L f g| ≤ ε * (E L f f + E L g g) := by
  rcases le_total 0 (E L f g) with ha|ha
  · rw [abs_of_nonneg ha]
    exact unordered ht hq x hS hε h hd hi hj hs hl hf hg
  have hm : LocalAt L i ((-1 : ℝ) • f) :=
    fun e he t hu hv a b ↦ congrArg ((-1 : ℝ) * ·) (hf e he t hu hv a b)
  have hu := unordered ht hq x hS hε h hd hi hj hs hl hm hg
  rw [scale, scale, residual_comm ht hq x hl f ((-1 : ℝ) • f), scale] at hu
  rw [abs_of_nonpos ha]
  linarith only [hu]

/-- The two conditional variances are controlled by the conditional variance of the difference. -/
theorem layer_variance (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε)
    {n d : ℕ} (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hs : i + d ≤ j ∨ j + d ≤ i)
    {L : List Z} (hl : L.Pairwise Separate) {f g : Y} (hf : LocalAt L i f) (hg : LocalAt L j g) :
    E L f f + E L g g ≤ (1 + ε) * E L (f - g) (f - g) := by
  rw [residual_minus, residual_comm ht hq x hl f (f - g),
    residual_comm ht hq x hl g (f - g), residual_minus, residual_minus,
    residual_comm ht hq x hl g f]
  have hu := unordered ht hq x hS hε h hd hi hj hs hl hf hg
  linarith only [hu]

/-- The squared norm of the conditional correlation contracts by the square of
the one-column coefficient. This includes the case of zero conditional variance. -/
theorem layer_correlation_sq (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε)
    {n d : ℕ} (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hs : i + d ≤ j ∨ j + d ≤ i)
    {L : List Z} (hl : L.Pairwise Separate) {f g : Y} (hf : LocalAt L i f) (hg : LocalAt L j g) :
    (1 + ε) ^ 2 * E L f g ^ 2 ≤ ε ^ 2 * E L f f * E L g g := by
  have hpoly (a : ℝ) : 0 ≤ ε * E L f f * (a * a) +
      (-(2 * (1 + ε) * E L f g)) * a + ε * E L g g := by
    have hm : LocalAt L i (a • f) :=
      fun e he t hu hv y z ↦ congrArg (a * ·) (hf e he t hu hv y z)
    have hu := unordered ht hq x hS hε h hd hi hj hs hl hm hg
    rw [scale, scale, residual_comm ht hq x hl f (a • f), scale] at hu
    linarith only [hu]
  have hu := discrim_le_zero hpoly
  unfold discrim at hu
  linarith only [hu]

/-- No restriction on the coupling, number of columns, or sizes of the tests. -/
theorem wilson_contraction (hS : ∀ i, 2 ≤ S i) (n : ℕ)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hs : i + 4 * (n + 1) ≤ j ∨ j + 4 * (n + 1) ≤ i)
    {L : List Z} (hl : L.Pairwise Separate) {f g : Y} (hf : LocalAt L i f) (hg : LocalAt L j g) :
    let ε := excess (factor β) n
    (1 + ε) ^ 2 * E L f g ^ 2 ≤ ε ^ 2 * E L f f * E L g g ∧
      E L f f + E L g g ≤ (1 + ε) * E L (f - g) (f - g) := by
  have hu : Uniform β (1 + excess (factor β) n) n := fun p ↦ line_bound ht p n
  have he : 0 ≤ excess (factor β) n := by unfold excess; positivity
  exact ⟨layer_correlation_sq ht hq x hS he hu rfl hi hj hs hl hf hg,
    layer_variance ht hq x hS he hu rfl hi hj hs hl hf hg⟩

open Aperanton.LayerEnergyOfSpacedWilsonObservations4D
  (average residual_nonneg mean_energy residual_self)

/-- The cost of resampling an average has a multiplicative error.
Neither a boundedness assumption nor a sum over the spatial columns occurs. -/
theorem averaged_variance (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε)
    {n d : ℕ} (h : Uniform β (1 + ε) n) (hd : d = 4 * (n + 1))
    {L : List Z} (hl : L.Pairwise Separate) {k : ℕ} (hk : 0 < k)
    (τ : ℕ → ℕ) (hτ : ∀ i ≤ k, τ i ≤ N)
    (hs : ∀ i < k, ∀ j ≤ k, i ≠ j → τ i + d ≤ τ j ∨ τ j + d ≤ τ i)
    (F : ℕ → Y) (hf : ∀ i ≤ k, LocalAt L (τ i) (F i)) :
    (k : ℝ) ^ 2 * E L (average k F) (average k F) ≤
      (1 + k * ε) * ∑ i ∈ range k, E L (F i - F (i + 1)) (F i - F (i + 1)) := by
  let v (i : ℕ) := E L (F i) (F i)
  have hdg (i : ℕ) (hi : i ∈ range k) :
      v i ≤ (1 + ε) * E L (F i - F (i + 1)) (F i - F (i + 1)) := by
    have hu := mem_range.mp hi
    exact (le_add_of_nonneg_right (residual_nonneg ht hq x hl (F (i + 1)))).trans
      (layer_variance ht hq x hS hε h hd (hτ _ hu.le) (hτ _ hu)
        (hs i hu (i + 1) hu (by omega)) hl (hf _ hu.le) (hf _ hu))
  have hr (i : ℕ) (hi : i ∈ range k) :
      2 * (1 + ε) * (∑ j ∈ range k, E L (F i) (F j)) ≤
        (2 + k * ε) * v i + ε * (∑ j ∈ range k, v j) := by
    have hh (j : ℕ) (hj : j ∈ range k) :
        2 * (1 + ε) * E L (F i) (F j) ≤
          (if j = i then 2 * v i else 0) + (ε * v i + ε * v j) := by
      by_cases he : j = i
      · subst j
        rw [ite_eq_left rfl]
        unfold v
        exact le_of_eq (by ring)
      rw [ite_eq_right he, zero_add, ← mul_add]
      have hu := mem_range.mp hi
      have hv := (mem_range.mp hj).le
      exact unordered ht hq x hS hε h hd (hτ _ hu.le) (hτ _ hv)
        (hs i hu j hv (Ne.symm he)) hl (hf _ hu.le) (hf _ hv)
    have ha := sum_le_sum hh
    rw [← Finset.mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left hi,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum] at ha
    exact ha.trans_eq (by ring)
  have hu := sum_le_sum hr
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, sum_const, card_range,
    nsmul_eq_mul, ← mean_energy ht hq x hl hk F, ← residual_self ht hq x hl] at hu
  have hv := sum_le_sum hdg
  rw [← Finset.mul_sum] at hv
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (1 + ε) by positivity)
  linarith only [hu, mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * (1 + k * ε) by positivity)]

end Aperanton.WilsonLayerContraction
