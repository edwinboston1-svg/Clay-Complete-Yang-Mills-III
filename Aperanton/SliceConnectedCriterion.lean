/-
  Aperanton/SliceConnectedCriterion.lean -- WHAT A NONZERO CONNECTED CORRELATION OF THE DATUM OF THE
  TIME-SLICE FIELDS IS, READ AT THE LATTICE.

  Lane A5's continuum expectation `SliceFieldDatum4D.ev` is the limit, along the hyperfilter in the
  rung, of the lattice states `evLat m`.  A limit along an ultrafilter commutes with sums and
  products, so the connected correlation of the limit is the limit of the connected correlations
  of the rungs.  This module states that in both directions.

  What is proved, for every gauge carrier, every schedule, every observable `x` and every time `t`.
   1. `tendsto_connLat`: the connected correlations `connLat m` of the lattice states tend, along
      the hyperfilter, to the connected correlation `conn` of the limit datum.
   2. `conn_ne_zero_iff`: `conn ≠ 0` if and only if for some `c > 0` the lattice connected
      correlations satisfy `c ≤ |connLat m|` along the hyperfilter.
   3. `conn_ne_zero_of_eventually`: it suffices that `c ≤ |connLat m|` for every large rung.
   4. `conn_eq_zero_of_tendsto`: if `connLat m` tends to `0` along the whole sequence of the rungs,
      then `conn = 0`.
   5. THE CONTROL, `su2_zero_schedule_no_lower_bound`: along the zero schedule no observable of
      positive time and no positive time admit such a `c`.

  What is NOT proved.  No lower bound of `|connLat m|` is proved for any observable at any
  schedule, so no nonzero connected correlation of any datum is proved here.  Items 2 and 3 say
  what such a proof must deliver at the lattice: ONE family of slice functions, bounded uniformly
  in the rung (a symbol of `SliceFieldDatum4D.SliceSym`), whose connected correlation at the
  physical time `t` stays away from `0` as the spacing tends to `0`.  A bound of the trace of the
  transfer operator is not such a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceFieldState4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.SliceConnectedCriterion

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D

noncomputable section

section General

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The connected correlation of the lattice state of the rung `m`, between the reflected
observable and the observable translated by the time `t`. -/
def connLat (ha : 0 < a_UV) (x : Obs G M) (t : ℝ) (m : ℕ) : ℝ :=
  evLat C β M ha m (reflAlg x * transAlg t x) - (evLat C β M ha m x) ^ 2

/-- The connected correlation of the limit datum. -/
def conn (ha : 0 < a_UV) (x : Obs G M) (t : ℝ) : ℝ :=
  ev C β M ha (reflAlg x * transAlg t x) - (ev C β M ha x) ^ 2

/-- The connected correlations of the rungs tend to the connected correlation of the limit datum
along the hyperfilter. -/
theorem tendsto_connLat (ha : 0 < a_UV) (x : Obs G M) (t : ℝ) :
    Tendsto (connLat C β M ha x t) ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (conn C β M ha x t)) :=
  (tendsto_evLat C β M ha (reflAlg x * transAlg t x)).sub
    ((tendsto_evLat C β M ha x).pow 2)

/-- **THE CRITERION.**  The limit datum has a nonzero connected correlation at `(x, t)` if and
only if the connected correlations of the rungs stay away from `0` along the hyperfilter. -/
theorem conn_ne_zero_iff (ha : 0 < a_UV) (x : Obs G M) (t : ℝ) :
    conn C β M ha x t ≠ 0 ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
          c ≤ |connLat C β M ha x t m| := by
  have habs : Tendsto (fun m ↦ |connLat C β M ha x t m|)
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 |conn C β M ha x t|) :=
    (tendsto_connLat C β M ha x t).abs
  constructor
  · intro h
    have hpos : 0 < |conn C β M ha x t| := abs_pos.mpr h
    refine ⟨|conn C β M ha x t| / 2, half_pos hpos, ?_⟩
    have hev := habs.eventually (lt_mem_nhds (half_lt_self hpos))
    exact hev.mono fun m hm ↦ hm.le
  · rintro ⟨c, hc, hev⟩ h0
    have hle : c ≤ |conn C β M ha x t| := ge_of_tendsto habs hev
    rw [h0, abs_zero] at hle
    linarith

/-- It suffices that the lower bound holds at every large rung. -/
theorem conn_ne_zero_of_eventually (ha : 0 < a_UV) (x : Obs G M) (t : ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ m in atTop, c ≤ |connLat C β M ha x t m|) :
    conn C β M ha x t ≠ 0 :=
  (conn_ne_zero_iff C β M ha x t).mpr ⟨c, hc, hyperfilter_le_atTop h⟩

/-- If the connected correlations of the rungs tend to `0` along the whole sequence of the rungs,
the limit datum has none. -/
theorem conn_eq_zero_of_tendsto (ha : 0 < a_UV) (x : Obs G M) (t : ℝ)
    (h : Tendsto (connLat C β M ha x t) atTop (𝓝 0)) :
    conn C β M ha x t = 0 :=
  tendsto_nhds_unique (tendsto_connLat C β M ha x t) (h.mono_left hyperfilter_le_atTop)

end General

/-- THE CONTROL: along the zero schedule the criterion fails at every observable of positive time
and every positive time. -/
theorem su2_zero_schedule_no_lower_bound (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : Obs SU2Group M} (hx : x ∈ posAlg SU2Group M) {t : ℝ} (ht : 0 < t) :
    ¬ ∃ c : ℝ, 0 < c ∧
        ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
          c ≤ |connLat su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x t m| := by
  intro h
  refine (conn_ne_zero_iff su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x t).mpr h ?_
  have htriv := ev_trivial_of_defect_tendsto_zero su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha
    (by
      simp only [swapDefect4D_beta_zero]
      exact tendsto_const_nhds)
    hx ht
  unfold conn
  rw [htriv]
  ring

end

end Aperanton.SliceConnectedCriterion

#print axioms Aperanton.SliceConnectedCriterion.tendsto_connLat
#print axioms Aperanton.SliceConnectedCriterion.conn_ne_zero_iff
#print axioms Aperanton.SliceConnectedCriterion.conn_ne_zero_of_eventually
#print axioms Aperanton.SliceConnectedCriterion.conn_eq_zero_of_tendsto
#print axioms Aperanton.SliceConnectedCriterion.su2_zero_schedule_no_lower_bound
