/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CommonVacuumForAllPeriodsOfAWilsonSlab4D
import Aperanton.PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D
import Aperanton.OneTimeWilsonContractionAndThePhysicalSizeOfColdBoxes4D

/-!
# Return-time limit for reflected Wilson words and a conditional OS gap

Take the long return limit for a fixed row *before* changing the lattice.
The word envelope may grow arbitrarily with the row. The two remaining inputs
are the signed comparison and identification of the limiting Wilson rows with
the designated generators of a Euclidean family. Neither is postulated as an axiom.
-/

open Filter Topology Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WordVarianceCluster4D
open Aperanton.WilsonBetweenBoxes4D Aperanton.CommonWilsonVacuum4D
open Aperanton.SwapDefectEnlargement Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SignedWilsonSchedule4D
open YangMills YangMills.Wilson
open Aperanton.OutsideGap Aperanton.OutsideTimeGap Aperanton.OutsideDatum
open Aperanton.OutsidePairing Aperanton.OutsideNonTrivial Aperanton.W4Bridge
open Aperanton.OutsideAnchor Aperanton.OneTimeWilson

namespace Aperanton.LongWilsonSlab4D

noncomputable section

/-- Two finite periods are compared through a common finite-cutoff vacuum.
The limit below is in return time, with a separate pointwise cutoff limit. -/
theorem pass_periods {N H : ℕ} {q : ℝ} (hq : 0 < q)
    (F : ℕ → ℕ → ℕ → ℝ) (W : ℕ → ℕ → ℝ) (E : ℕ → ℝ)
    (ht : ∀ g b, Tendsto (F g b) atTop (𝓝 (W g b))) (hz : Tendsto E atTop (𝓝 0))
    (hv : ∀ᶠ K : ℕ in atTop, ∃ V, Profile N q V ∧
      ∀ g b : ℕ, H ≤ b + 1 → |F g b K - V g| ≤ E b) :
    ∃ V, Profile N q V ∧ (∀ g, Tendsto (W g) atTop (𝓝 (V g))) ∧
      ∀ g b : ℕ, H ≤ b + 1 → |W g b - V g| ≤ E b := by
  have hh : ∀ᶠ b : ℕ in atTop, H ≤ b + 1 :=
    (eventually_ge_atTop H).mono fun b hb ↦ by omega
  have hd (g b c : ℕ) (hb : H ≤ b + 1) (hc : H ≤ c + 1) :
      |W g b - W g c| ≤ E b + E c := by
    apply le_of_tendsto ((ht g b).sub (ht g c)).abs
    filter_upwards [hv] with K hk
    obtain ⟨V, -, he⟩ := hk
    refine (abs_sub_le _ (V g) _).trans (add_le_add (he g b hb) ?_)
    rw [abs_sub_comm]
    exact he g c hc
  have hc (g : ℕ) : CauchySeq (W g) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hh.and (hz.eventually (gt_mem_nhds (half_pos hε))))
    refine ⟨k, fun b hb c hc ↦ ?_⟩
    rw [Real.dist_eq]
    have hb' : E b < ε / 2 := (hk b hb).2
    have hc' : E c < ε / 2 := (hk c hc).2
    linarith only [hd g b c (hk b hb).1 (hk c hc).1, hb', hc']
  choose V hV using fun g ↦ cauchySeq_tendsto_of_complete (hc g)
  refine ⟨V, ⟨?_, ?_⟩, hV, ?_⟩
  · intro g
    have hl : 0 ≤ V g + 0 := by
      apply ge_of_tendsto ((hV g).add hz)
      filter_upwards [hh] with b hb
      have h : 0 ≤ W g b + E b := by
        apply ge_of_tendsto ((ht g b).add_const (E b))
        filter_upwards [hv] with K hk
        obtain ⟨v, hp, he⟩ := hk
        linarith only [(abs_le.mp (he g b hb)).1, hp.1 g]
      exact h
    simpa using hl
  · intro g h
    let r := q ^ ((h : ℝ) / N)
    have hr : 0 ≤ r := Real.rpow_nonneg hq.le _
    have hl : V (g + h) ≤ r * (V g + 0) + 0 := by
      apply le_of_tendsto_of_tendsto (hV (g + h)) (((hV g).add hz).const_mul r |>.add hz)
      filter_upwards [hh] with b hb
      have hb' : W (g + h) b ≤ r * (W g b + E b) + E b := by
        apply le_of_tendsto_of_tendsto (ht (g + h) b)
          ((((ht g b).add_const (E b)).const_mul r).add_const (E b))
        filter_upwards [hv] with K hk
        obtain ⟨v, hp, he⟩ := hk
        have ha : v g ≤ F g b K + E b := by linarith only [(abs_le.mp (he g b hb)).1]
        have hx : v (g + h) ≤ r * v g := hp.2 g h
        linarith only [hx, mul_le_mul_of_nonneg_left ha hr, (abs_le.mp (he (g + h) b hb)).2]
      exact hb'
    simpa only [add_zero] using hl
  · intro g b hb
    have ht' : |W g b - V g| ≤ E b + 0 := by
      apply le_of_tendsto_of_tendsto ((hV g).const_sub (W g b)).abs (hz.const_add (E b))
      filter_upwards [hh] with c hc'
      exact hd g b c hb hc'
    simpa using ht'

local notation "G₂" => SU2Group
local notation "R₂" => su2FundRep
local instance cubeNZ (H : ℕ) [NeZero H] (a : Fin 3) : NeZero (cubeSlice H a) :=
  ⟨(cubeSlice_pos (NeZero.pos H) a).ne'⟩

/-- For any one slab the return-time limit exists on the actual torus and has
the full decay rate. The error is uniform in the forward length. -/
theorem limit_of_cube {N H : ℕ} [NeZero H] {β q : ℝ} (hβ : 0 ≤ β) (hN : 0 < N)
    (hq : 0 < q) (hq1 : q < 1) (hc : CubeBound β N H q)
    {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail (cubeSlice H) × (Plaquette3D (cubeSlice H) → ℕ))
    (a : ι → ℝ) (w : ℕ) (hw : ∀ i, (sl i).1.length = w) :
    ∃ V, Profile N q V ∧
      (∀ g, Tendsto (covariance G₂ R₂ β (cubeSlice H) sl a w g) atTop (𝓝 (V g))) ∧
      ∀ g b : ℕ, H ≤ b + 1 →
        |covariance G₂ R₂ β (cubeSlice H) sl a w g b - V g| ≤
          7 * (∑ i, |a i| * slabC β 2 (sl i).1 (sl i).2) ^ 2 *
            q ^ (((b + 1 : ℕ) : ℝ) / N) := by
  let C := ∑ i, |a i| * slabC β 2 (sl i).1 (sl i).2
  let E (b : ℕ) := 7 * C ^ 2 * q ^ (((b + 1 : ℕ) : ℝ) / N)
  have hz : Tendsto E atTop (𝓝 0) := by
    have htop : Tendsto (fun b : ℕ ↦ ((b + 1 : ℕ) : ℝ) / N) atTop atTop := by
      apply Tendsto.atTop_div_const (by positivity)
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h := (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp htop
    have ht := h.const_mul (7 * C ^ 2)
    rw [mul_zero] at ht
    exact ht
  refine pass_periods (N := N) (H := H) hq (approx G₂ R₂ β (cubeSlice H) sl a w)
    _ E (approx_tendsto G₂ R₂ (cubeSlice H) sl a w hβ hw) hz ?_
  filter_upwards [hc.spectrum] with K hk
  obtain ⟨htr, i₀, hi₀, he⟩ := hk
  obtain ⟨v, hv, herr⟩ := approx_vacuum G₂ R₂ (cubeSlice H) sl a w hβ hw K hN hq i₀ hi₀ he
  exact ⟨v, hv, fun g b hb ↦ herr g b _ (htr (b + 1) hb)
    (Real.rpow_le_one hq.le hq1.le (by positivity))⟩

/-- An unconditional infinite-time statement, at fixed lattice spacing in the
closed first interval, uniform in the spatial side. -/
theorem first_slab {H : ℕ} [NeZero H] {β : ℝ} (hβ : 0 ≤ β) (hu : β ≤ 32957 / 100000)
    (hH : 512 ≤ H) {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail (cubeSlice H) × (Plaquette3D (cubeSlice H) → ℕ))
    (a : ι → ℝ) (w : ℕ) (hw : ∀ i, (sl i).1.length = w) :
    ∃ V, Profile 512 ((28 / 125) ^ 2) V ∧
      ∀ g, Tendsto (covariance G₂ R₂ β (cubeSlice H) sl a w g) atTop (𝓝 (V g)) := by
  obtain ⟨V, hv, ht, -⟩ := limit_of_cube hβ (by norm_num) (by norm_num) (by norm_num)
    (first_interval hβ hu hH) sl a w hw
  exact ⟨V, hv, ht⟩

/-- One physical row, with a common observable and two forward separations.
Only the return gap is sent to infinity in the inner limit. -/
structure Row (j : ℕ) where
  i : ℕ
  spatial : ℕ
  large : 4 * side j i ≤ spatial + 1
  count : ℕ
  w : ℕ
  sl : Fin count → SlabTail (cubeSlice (spatial + 1)) × (Plaquette3D (cubeSlice (spatial + 1)) → ℕ)
  a : Fin count → ℝ
  width : ∀ k, (sl k).1.length = w
  g : ℕ
  h : ℕ

variable {j : ℕ} {ℓ τ : ℝ}

def torus (r : Row j) (g b : ℕ) : ℝ :=
  covariance G₂ R₂ (target r.i) (cubeSlice (r.spatial + 1)) r.sl r.a r.w g b

def value (r : Row j) (g : ℕ) := limUnder atTop (torus r g)

def separation (ℓ : ℝ) (r : Row j) := (r.h : ℝ) * twoLoopSpacing ℓ (base j) r.i

def gap (ℓ : ℝ) := Real.log (125 / 28) / (2 * ℓ)

theorem gap_pos (hℓ : 0 < ℓ) : 0 < gap ℓ :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- The inner limit is proved here for all g. No growth bound across rows
is needed for this order of limits. -/
theorem torus_limit (h8 : Exchange j) (r : Row j) :
    (∀ g, Tendsto (torus r g) atTop (𝓝 (value r g))) ∧
      Profile (4 * side j r.i) ((28 / 125) ^ 2) (value r) := by
  have hb := step_bounds r.i
  have hβ : 0 ≤ target r.i := by linarith only [hb.1, hb.2.1]
  have hc := schedule_trace h8 r.i (right_mem_Icc.mpr hb.2.1) _ r.large
  obtain ⟨V, hv, ht, -⟩ := limit_of_cube hβ (by positivity) (by norm_num) (by norm_num)
    hc r.sl r.a r.w r.width
  have he : value r = V := funext fun g ↦ (ht g).limUnder_eq
  rw [he]
  exact ⟨ht, hv⟩

theorem row_decay (h8 : Exchange j) (hℓ : 0 < ℓ) (r : Row j) :
    value r (r.g + r.h) ≤ Real.exp (-gap ℓ * separation ℓ r) * value r r.g := by
  have h := (torus_limit h8 r).2.2 r.g r.h
  rw [physical_exponent j r.i r.h hℓ] at h
  exact h

/-- The two numbers must be limits of the SAME sequence of connected
reflected slab correlations. Only one positive physical lag is needed. -/
def Matched (j : ℕ) (ℓ τ x y : ℝ) : Prop :=
  ∃ r : ℕ → Row j, Tendsto (fun k ↦ (r k).i) atTop atTop ∧
    Tendsto (fun k ↦ separation ℓ (r k)) atTop (𝓝 τ) ∧
    Tendsto (fun k ↦ value (r k) (r k).g) atTop (𝓝 x) ∧
    Tendsto (fun k ↦ value (r k) ((r k).g + (r k).h)) atTop (𝓝 y)

theorem limit_contraction (h8 : Exchange j) (hℓ : 0 < ℓ) {x y : ℝ} (hm : Matched j ℓ τ x y) :
    y ≤ Real.exp (-gap ℓ * τ) * x := by
  obtain ⟨r, -, ht, hx, hy⟩ := hm
  exact le_of_tendsto_of_tendsto' hy
    (((Real.continuous_exp.tendsto _).comp (ht.const_mul (-gap ℓ))).mul hx)
    (fun k ↦ row_decay h8 hℓ (r k))

/-- Conditional OS transfer. Existence, Euclidean axioms, nontriviality and
matching to the specified continuum family are separate physical questions. -/
theorem os_gap_of_matching (h8 : Exchange j) (hℓ : 0 < ℓ) (hτ : 0 < τ)
    {S : WilsonOS.Family} (hS : WilsonOS.EuclideanAxioms S)
    (hm : ∀ {n : ℕ} (f : Fin n → Point → ℝ) (hf : Separated f)
      (hp : ∀ i, tsupport (f i) ⊆ {x : Point | 0 < x 3}),
      Matched j ℓ τ (corr (outsideOSData hS) (gen f hf hp) τ)
        (corr (outsideOSData hS) (gen f hf hp) (2 * τ))) :
    OSHasMassGap (outsideOSData hS) (gap ℓ) := by
  have hq : Real.exp (-gap ℓ * τ) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (gap_pos hℓ)) hτ)
  have h := gap_of_generator_contraction hS hτ (Real.exp_pos _) hq
    (fun f hf hp ↦ limit_contraction h8 hℓ (hm f hf hp))
  rw [Real.log_exp, neg_mul, neg_neg, mul_div_cancel_right₀ _ hτ.ne'] at h
  exact h

end

end Aperanton.LongWilsonSlab4D
