/-
  OneLinkDobrushinColdWindow4D: Dobrushin's one-link criterion on the kernel's own measure, and
  the cold window of the swap defect that it reaches (the page
  DOCS/III-LATTICE-BLOCK-DOBRUSHIN-COLD-WINDOW-4D-PREREGISTRATION.md, section 4; lane A2, a fork
  of seat iii-5e, 2026-11-20).

  W = 0.  Dobrushin 1968 and the tilt lemma are classical, and on paper the statement is the
  Crossing page's Theorem S' with its Corollary 1 (69.43, 2026-11-12).  The build is the weld of
  `Aperanton.Measure` (DobrushinMeasure, the October port to a probability measure) to the
  lattice's own objects `linkHaar4D`, `wilsonBoltzmann4D`, `ymExpect4D` and `swapDefect4D`; no
  module of HEAD `d8a36ec6d8` named both (the page's section 1).

  * DW1 `two_mul_exp_sub_one_le`: `0 ≤ δ → 2 (exp δ - 1) ≤ δ (exp δ + 1)`.
  * DW2 `integral_abs_sub_le_of_ratio`, THE TILT LEMMA: two densities of integral one with
    `c e^{-δ} p ≤ q ≤ c e^{δ} p` pointwise have `∫ |p - q| ≤ δ`.
  * DW3 `tv_cond_le_of_ratio`: the same for two one-site conditional laws of a
    `Measure.Weight`: their total variation is at most `δ / 2`.
  * DW4 `wilson_weight`, `wilson_interdep`: on every box Wilson's weight is a `Measure.Weight`,
    and `Measure.Interdep (probHaar G) (wilsonBoltzmann4D s β) (oneLinkC b β)`, where
    `oneLinkC b β e e'` is `b β` times the number of plaquettes that hold both links.
  * DW5 `rowsum_oneLinkC_le`: on a box with every side at least two a row sums to at most
    `18 b β`.
  * DW6 `rangeOne_oneLinkC`: on a box of time extent `2k + 1` the matrix has range one along
    the level `e ↦ Nat.dist (time of e) k`.
  * DW7 `swapInner_update_of_inner`, `swapInner_weight`: the inner swap mean of
    `LocalShiftUnwrapping4D` does not move with a link whose time is neither `0` nor `m`, and
    it is a `Measure.Weight`.
  * DW8 `plaquetteHolonomy4D_firstBlock`: a plaquette at a time below the cut reads the first
    block alone.
  * DW9 `abs_plaquette_shift_le`, THE LOCAL SHIFT: for a plaquette at the time `k` of the torus
    of time extent `2k + 1`, its mean there and its mean on the torus of twice the time extent
    differ by at most `card (Link4D) * 8 b * (18 b β)^(k - 1) / (1 - 18 b β)`
    (`unwrap_covariance` writes the difference as a covariance with the inner swap mean, and
    `Measure.cov_le` bounds the covariance).
  * DW10 `abs_defectSlope_cons_le`: the slope `|2 E_half[plaqSum] - E_full[plaqSum]|`.
  * DW11 `swapDefect4D_le_of_slope_bound`: a bound of the slope on `[0, β]` bounds the defect.
  * DW12 `swapDefect4D_le_oneLink`, THE BOUND: `swapDefect4D G s β (2k + 1) ≤
    oneLinkBound (b β) k`, which is `24576 b β (2k + 1)^8 (18 b β)^(k - 1) / (1 - 18 b β)`.
  * DW13 `oneLinkBound_le_at_24`, `oneLinkBound_le_at_20`; DW14 `exists_oneLinkBound_le`.
  * DW15 `su2_cold_window_48`, `su2_cold_window_40`, `su2_cold_window_lt_36`,
    `su2_lastCold_ge_48`: SU(2) with its fundamental character has a defect at most `1/80` at
    every `0 ≤ β ≤ 1/48` and every side `N ≥ 13728`; at every `0 ≤ β ≤ 1/40` and every side
    `N ≥ 43552`; and, for any `β₁ < 1/36`, at every `0 ≤ β ≤ β₁` from a side on.
  * DW16 `e8_cold_window`: the E8 group with its carrier, `0 ≤ β ≤ 1/5952`, `N ≥ 13728`.

  WHAT IT IS.  A bounded window: the criterion stops at `18 b β = 1`, which is `β = 1/36` for
  SU(2).  A bounded window is not (UNB).  The argument is blind to the group: DW1 to DW14 hold
  for every compact group, the circle among them; the cold boxes DW15 and DW16 are stated for
  the two simply connected targets only.  It shortens no open statement of the record's 5.1.
  (UNB) is not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.DobrushinMeasure
import Aperanton.LocalShiftUnwrapping4D
import Aperanton.DefectSlopeLocalShift4D
import Aperanton.LastColdCoupling
import Aperanton.SimpleLieSharpRateAndE8Group4D

set_option linter.style.header false

open MeasureTheory

namespace Aperanton.OneLinkDobrushinColdWindow4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.DefectSlopeLocalShift4D Aperanton.SwapDefectEnlargement
open Aperanton.SimpleLieSharpRateAndE8Group4D

/-! ## Part 1. The tilt lemma -/

/-- **DW1.** The scalar form of `tanh (δ / 2) ≤ δ / 2`. -/
theorem two_mul_exp_sub_one_le {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * (Real.exp δ - 1) ≤ δ * (Real.exp δ + 1) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y * (Real.exp y + 1) - 2 * (Real.exp y - 1))
      (1 * (Real.exp x + 1) + x * Real.exp x - 2 * Real.exp x) x := fun x ↦
    ((hasDerivAt_id' x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
      (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)
  have hmono : MonotoneOn (fun y : ℝ ↦ y * (Real.exp y + 1) - 2 * (Real.exp y - 1))
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x _
    rw [(hderiv x).deriv]
    have h1 := Real.add_one_le_exp (-x)
    have hpos := Real.exp_pos x
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right (by linarith) hpos.le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    nlinarith [hmul]
  have h0 : (0 : ℝ) * (Real.exp 0 + 1) - 2 * (Real.exp 0 - 1) ≤
      δ * (Real.exp δ + 1) - 2 * (Real.exp δ - 1) :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hδ) hδ
  rw [Real.exp_zero] at h0
  linarith

/-- **DW2, THE TILT LEMMA.** Two probability densities whose ratio stays between `c e^{-δ}` and
`c e^{δ}` differ by at most `δ` in `L¹`. -/
theorem integral_abs_sub_le_of_ratio {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) {p q : G → ℝ} (hpi : Integrable p μ) (hqi : Integrable q μ)
    (hp1 : ∫ g, p g ∂μ = 1) (hq1 : ∫ g, q g ∂μ = 1) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hlo : ∀ g, c * Real.exp (-δ) * p g ≤ q g)
    (hhi : ∀ g, q g ≤ c * Real.exp δ * p g) :
    ∫ g, |p g - q g| ∂μ ≤ δ := by
  have hE : 1 < Real.exp δ := by
    have := Real.add_one_lt_exp hδ.ne'
    linarith
  have hE0 : 0 < Real.exp δ := Real.exp_pos δ
  have hEinv : Real.exp (-δ) * Real.exp δ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hA1 : 1 ≤ c * Real.exp δ := by
    have h := integral_mono hqi (hpi.const_mul (c * Real.exp δ)) hhi
    rw [integral_const_mul, hp1, hq1, mul_one] at h
    exact h
  have hB1 : c * Real.exp (-δ) ≤ 1 := by
    have h := integral_mono (hpi.const_mul (c * Real.exp (-δ))) hqi hlo
    rw [integral_const_mul, hp1, hq1, mul_one] at h
    exact h
  have hpt : ∀ g, (c * Real.exp δ - c * Real.exp (-δ)) * |p g - q g| ≤
      (c * Real.exp δ + c * Real.exp (-δ) - 2 * (c * Real.exp δ) * (c * Real.exp (-δ))) * p g +
        (c * Real.exp δ + c * Real.exp (-δ) - 2) * q g := by
    intro g
    have h1 := hlo g
    have h2 := hhi g
    rcases abs_cases (p g - q g) with ⟨habs, _⟩ | ⟨habs, _⟩
    · rw [habs]
      have hnn := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hA1)
      nlinarith [hnn]
    · rw [habs]
      have hnn := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hB1)
      nlinarith [hnn]
  have hL : Integrable (fun g ↦ (c * Real.exp δ - c * Real.exp (-δ)) * |p g - q g|) μ :=
    (hpi.sub hqi).abs.const_mul _
  have hF : Integrable (fun g ↦
      (c * Real.exp δ + c * Real.exp (-δ) - 2 * (c * Real.exp δ) * (c * Real.exp (-δ))) * p g +
        (c * Real.exp δ + c * Real.exp (-δ) - 2) * q g) μ :=
    (hpi.const_mul _).add (hqi.const_mul _)
  have h := integral_mono hL hF hpt
  rw [integral_const_mul, integral_add (hpi.const_mul _) (hqi.const_mul _), integral_const_mul,
    integral_const_mul, hp1, hq1] at h
  have hI0 : 0 ≤ ∫ g, |p g - q g| ∂μ := integral_nonneg fun g ↦ abs_nonneg _
  generalize (∫ g, |p g - q g| ∂μ) = I at h hI0 ⊢
  generalize hEdef : Real.exp δ = E at *
  generalize hE'def : Real.exp (-δ) = E' at *
  have hmulE := mul_le_mul_of_nonneg_right h hE0.le
  have hLid : (c * E - c * E') * I * E = (c * E ^ 2 - c * (E' * E)) * I := by ring
  have hRid : ((c * E + c * E' - 2 * (c * E) * (c * E')) * 1 + (c * E + c * E' - 2) * 1) * E =
      2 * c * E ^ 2 + 2 * c * (E' * E) - 2 * c ^ 2 * (E' * E) * E - 2 * E := by ring
  rw [hLid, hRid, hEinv] at hmulE
  have hsq := mul_nonneg hE0.le (sq_nonneg (c - 1))
  have hstep : c * (E - 1) * ((E + 1) * I) ≤ c * (E - 1) * (2 * (E - 1)) := by nlinarith [hsq]
  have hpos : 0 < c * (E - 1) := mul_pos hc (by linarith)
  have h2 : (E + 1) * I ≤ 2 * (E - 1) := le_of_mul_le_mul_left hstep hpos
  have h3 : 2 * (E - 1) ≤ δ * (E + 1) := by
    rw [← hEdef]
    exact two_mul_exp_sub_one_le hδ.le
  have h4 : (E + 1) * I ≤ (E + 1) * δ := by linarith
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- **DW3.** A ratio of weights between `c e^{-δ}` and `c e^{δ}` along a site moves the
conditional law of the site by at most `δ / 2` in total variation. -/
theorem tv_cond_le_of_ratio {S : Type*} [Finite S] [DecidableEq S] {G : Type*}
    [MeasurableSpace G] {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M) (s : S) (ω ω' : S → G)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hlo : ∀ g, c * Real.exp (-δ) * W (Function.update ω s g) ≤ W (Function.update ω' s g))
    (hhi : ∀ g, W (Function.update ω' s g) ≤ c * Real.exp δ * W (Function.update ω s g)) :
    Measure.tv μ (Measure.cond μ W s ω) (Measure.cond μ W s ω') ≤ δ / 2 := by
  have : Fintype S := Fintype.ofFinite S
  have hZ := Measure.zsite_pos (μ := μ) hW s ω
  have hZ' := Measure.zsite_pos (μ := μ) hW s ω'
  have hZne := hZ.ne'
  have hZne' := hZ'.ne'
  have key : ∀ ε : ℝ, 0 < ε →
      ∫ g, |Measure.cond μ W s ω g - Measure.cond μ W s ω' g| ∂μ ≤ δ + ε := by
    intro ε hε
    refine integral_abs_sub_le_of_ratio μ (Measure.cond_integrable hW s ω)
      (Measure.cond_integrable hW s ω') (Measure.cond_integral hW s ω)
      (Measure.cond_integral hW s ω')
      (c := c * Measure.zsite μ W s ω / Measure.zsite μ W s ω')
      (div_pos (mul_pos hc hZ) hZ') (by linarith) ?_ ?_
    · intro g
      have h1 : c * Real.exp (-(δ + ε)) * W (Function.update ω s g) ≤
          W (Function.update ω' s g) := by
        refine le_trans ?_ (hlo g)
        refine mul_le_mul_of_nonneg_right ?_ (hW.pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
      unfold Measure.cond
      rw [le_div_iff₀ hZ']
      have hid : c * Measure.zsite μ W s ω / Measure.zsite μ W s ω' * Real.exp (-(δ + ε)) *
          (W (Function.update ω s g) / Measure.zsite μ W s ω) * Measure.zsite μ W s ω' =
          c * Real.exp (-(δ + ε)) * W (Function.update ω s g) := by
        field_simp
      rw [hid]
      exact h1
    · intro g
      have h1 : W (Function.update ω' s g) ≤
          c * Real.exp (δ + ε) * W (Function.update ω s g) := by
        refine le_trans (hhi g) ?_
        refine mul_le_mul_of_nonneg_right ?_ (hW.pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
      unfold Measure.cond
      rw [div_le_iff₀ hZ']
      have hid : c * Measure.zsite μ W s ω / Measure.zsite μ W s ω' * Real.exp (δ + ε) *
          (W (Function.update ω s g) / Measure.zsite μ W s ω) * Measure.zsite μ W s ω' =
          c * Real.exp (δ + ε) * W (Function.update ω s g) := by
        field_simp
      rw [hid]
      exact h1
  have hle : ∫ g, |Measure.cond μ W s ω g - Measure.cond μ W s ω' g| ∂μ ≤ δ :=
    le_of_forall_pos_le_add key
  unfold Measure.tv
  linarith

/-! ## Part 2. The one-link row of Wilson's weight -/

section Holonomy

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- A plaquette does not feel a link outside its boundary. -/
lemma plaquetteHolonomy4D_update_of_not_mem (U : Link4D N → G) {e : Link4D N}
    {p : Plaquette4D N} (h : e ∉ plaqBoundary p) (g : G) :
    plaquetteHolonomy4D (Function.update U e g) p = plaquetteHolonomy4D U p := by
  unfold plaqBoundary at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [plaquetteHolonomy4D]
  rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4)]

end Holonomy

section Row

variable {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The number of plaquettes that hold both links. -/
def commonPlaq (e e' : Link4D N) : ℕ :=
  (Finset.univ.filter fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p).card

/-- The one-link matrix: `b β` times the number of common plaquettes, `0` on the diagonal. -/
def oneLinkC (b β : ℝ) (e e' : Link4D N) : ℝ :=
  if e = e' then 0 else b * β * (commonPlaq e e' : ℝ)

lemma oneLinkC_nonneg {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (e e' : Link4D N) :
    0 ≤ oneLinkC b β e e' := by
  unfold oneLinkC
  split_ifs
  · exact le_rfl
  · positivity

/-- The sum over the other links of the number of common plaquettes is at most `18`. -/
lemma sum_commonPlaq_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) :
    ∑ e' : Link4D N, (if e = e' then 0 else commonPlaq e e') ≤ 18 := by
  have h1 : ∀ e' : Link4D N, (if e = e' then 0 else commonPlaq e e') =
      ∑ p : Plaquette4D N,
        if e ∈ plaqBoundary p ∧ e' ∈ (plaqBoundary p).erase e then 1 else 0 := by
    intro e'
    by_cases h : e = e'
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      unfold commonPlaq
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ ↦ if_congr ?_ rfl rfl
      exact and_congr_right fun _ ↦
        ⟨fun h2 ↦ Finset.mem_erase.mpr ⟨Ne.symm h, h2⟩, fun h2 ↦ (Finset.mem_erase.mp h2).2⟩
  rw [Finset.sum_congr rfl fun e' _ ↦ h1 e', Finset.sum_comm]
  have h2 : ∀ p : Plaquette4D N,
      (∑ e' : Link4D N,
        if e ∈ plaqBoundary p ∧ e' ∈ (plaqBoundary p).erase e then 1 else 0) ≤
      if p ∈ linkStaplePlaquettes N e then 3 else 0 := by
    intro p
    by_cases hp : e ∈ plaqBoundary p
    · have hmem : p ∈ linkStaplePlaquettes N e := (mem_linkStaplePlaquettes_iff e p).mpr hp
      have hsum : (∑ e' : Link4D N,
          if e ∈ plaqBoundary p ∧ e' ∈ (plaqBoundary p).erase e then 1 else 0) =
          ((plaqBoundary p).erase e).card := by
        simp only [hp, true_and]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      have h4 : (plaqBoundary p).card ≤ 4 := by
        unfold plaqBoundary
        exact Finset.card_le_four
      have h3 : (if p ∈ linkStaplePlaquettes N e then 3 else 0) = 3 := by
        simp only [hmem, ↓reduceIte]
      rw [hsum, Finset.card_erase_of_mem hp, h3]
      omega
    · have hsum : (∑ e' : Link4D N,
          if e ∈ plaqBoundary p ∧ e' ∈ (plaqBoundary p).erase e then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by simp only [hp, false_and, ↓reduceIte]
      rw [hsum]
      exact Nat.zero_le _
  have hS : (∑ p : Plaquette4D N, if p ∈ linkStaplePlaquettes N e then 3 else 0) =
      (linkStaplePlaquettes N e).card * 3 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  refine le_trans (Finset.sum_le_sum fun p _ ↦ h2 p) (le_of_eq ?_)
  rw [hS, card_linkStaplePlaquettes hN e]

/-- **DW5.** The row of the one-link matrix is at most `18 b β`. -/
theorem rowsum_oneLinkC_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (e : Link4D N) : ∑ e' : Link4D N, oneLinkC b β e e' ≤ 18 * b * β := by
  have h1 : ∀ e' : Link4D N, oneLinkC b β e e' =
      b * β * (((if e = e' then 0 else commonPlaq e e' : ℕ)) : ℝ) := by
    intro e'
    unfold oneLinkC
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun e' _ ↦ h1 e', ← Finset.mul_sum, ← Nat.cast_sum]
  have h2 : ((∑ e' : Link4D N, (if e = e' then 0 else commonPlaq e e') : ℕ) : ℝ) ≤ 18 := by
    exact_mod_cast sum_commonPlaq_le hN e
  have h3 : 0 ≤ b * β := mul_nonneg hb hβ
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- The oscillation vector of a plaquette function. -/
def plaqOsc (b : ℝ) (p : Plaquette4D N) (e : Link4D N) : ℝ :=
  if e ∈ plaqBoundary p then 2 * b else 0

lemma sum_plaqOsc_le {b : ℝ} (hb : 0 ≤ b) (p : Plaquette4D N) :
    ∑ e : Link4D N, plaqOsc b p e ≤ 8 * b := by
  unfold plaqOsc
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h4 : ((plaqBoundary p).card : ℝ) ≤ 4 := by
    have h : (plaqBoundary p).card ≤ 4 := by
      unfold plaqBoundary
      exact Finset.card_le_four
    exact_mod_cast h
  nlinarith

omit [∀ μ, NeZero (N μ)] in
/-- The oscillation of a plaquette function: `2 b` on its four links. -/
lemma plaq_oscBound {s : G → ℝ} {b : ℝ} (hb : ∀ g, |s g| ≤ b) (p : Plaquette4D N) :
    Measure.OscBound (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) (plaqOsc b p) := by
  intro e ω g g'
  change |s (plaquetteHolonomy4D (Function.update ω e g) p) -
    s (plaquetteHolonomy4D (Function.update ω e g') p)| ≤ plaqOsc b p e
  unfold plaqOsc
  by_cases he : e ∈ plaqBoundary p
  · simp only [he, ↓reduceIte]
    have h1 := hb (plaquetteHolonomy4D (Function.update ω e g) p)
    have h2 := hb (plaquetteHolonomy4D (Function.update ω e g') p)
    have h3 := abs_sub (s (plaquetteHolonomy4D (Function.update ω e g) p))
      (s (plaquetteHolonomy4D (Function.update ω e g') p))
    linarith
  · rw [plaquetteHolonomy4D_update_of_not_mem _ he,
      plaquetteHolonomy4D_update_of_not_mem _ he]
    simp only [he, ↓reduceIte, sub_self, abs_zero, le_refl]

/-- The change of the action under a change of the link `e'`, seen along the link `e`: a
constant plus at most `2 b` for each common plaquette. -/
lemma abs_plaqSum_update_sub_le {s : G → ℝ} {b : ℝ} (hb : ∀ g, |s g| ≤ b) {e e' : Link4D N}
    (hne : e ≠ e') (ω : Link4D N → G) (h g : G) :
    |plaqSum s (Function.update (Function.update ω e' h) e g) -
        plaqSum s (Function.update ω e g) -
      ∑ p : Plaquette4D N, (if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
        s (plaquetteHolonomy4D (Function.update ω e' h) p) - s (plaquetteHolonomy4D ω p)
        else 0)| ≤ 2 * b * (commonPlaq e e' : ℝ) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  unfold plaqSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ p : Plaquette4D N,
      |s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p) -
          s (plaquetteHolonomy4D (Function.update ω e g) p) -
        (if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
          s (plaquetteHolonomy4D (Function.update ω e' h) p) - s (plaquetteHolonomy4D ω p)
          else 0)| ≤
      if e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p then 2 * b else 0 := by
    intro p
    by_cases he' : e' ∈ plaqBoundary p
    · by_cases he : e ∈ plaqBoundary p
      · simp only [he, he', not_true_eq_false, and_false, and_self, ↓reduceIte, sub_zero]
        have h1 := hb (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p)
        have h2 := hb (plaquetteHolonomy4D (Function.update ω e g) p)
        have h3 := abs_sub
          (s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p))
          (s (plaquetteHolonomy4D (Function.update ω e g) p))
        linarith
      · rw [plaquetteHolonomy4D_update_of_not_mem _ he,
          plaquetteHolonomy4D_update_of_not_mem _ he]
        simp only [he, he', not_false_eq_true, and_self, false_and, ↓reduceIte, sub_self,
          abs_zero, le_refl]
    · rw [Function.update_comm hne.symm, plaquetteHolonomy4D_update_of_not_mem _ he']
      simp only [he', false_and, and_false, ↓reduceIte, sub_self, abs_zero, le_refl]
  refine le_trans (Finset.sum_le_sum fun p _ ↦ hterm p) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold commonPlaq
  exact le_of_eq (mul_comm _ _)

end Row

section Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **DW4, the weight.** Wilson's weight of a bounded plaquette function is a weight. -/
theorem wilson_weight {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (β : ℝ) :
    Measure.Weight (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ)
      (Real.exp (-(|β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b))))
      (Real.exp (|β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b))) where
  meas := (continuous_wilsonBoltzmann4D G hs β).measurable
  mpos := Real.exp_pos _
  lo := fun U ↦ by
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    refine Real.exp_le_exp.mpr ?_
    have h := abs_plaqSum_le hb U
    have h2 : |β * plaqSum s U| ≤ |β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    linarith [neg_abs_le (β * plaqSum s U)]
  hi := fun U ↦ by
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    refine Real.exp_le_exp.mpr ?_
    have h := abs_plaqSum_le hb U
    have h2 : |β * plaqSum s U| ≤ |β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    linarith [le_abs_self (β * plaqSum s U)]

/-- **DW4, the row.** The one-link interdependence of Wilson's weight. -/
theorem wilson_interdep {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) {β : ℝ}
    (hβ : 0 ≤ β) :
    Measure.Interdep (probHaar G) (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ)
      (oneLinkC b β) := by
  intro e e' hne ω h
  have hW := wilson_weight (N := N) hs hb β
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ p : Plaquette4D N,
      (if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
        s (plaquetteHolonomy4D (Function.update ω e' h) p) - s (plaquetteHolonomy4D ω p)
        else 0) := ⟨_, rfl⟩
  have hkey : ∀ g : G, |plaqSum s (Function.update (Function.update ω e' h) e g) -
      plaqSum s (Function.update ω e g) - T| ≤ 2 * b * (commonPlaq e e' : ℝ) := by
    intro g
    rw [hT]
    exact abs_plaqSum_update_sub_le hb hne ω h g
  have hδ : 0 ≤ 2 * b * β * (commonPlaq e e' : ℝ) := by positivity
  have hlo : ∀ g, Real.exp (β * T) * Real.exp (-(2 * b * β * (commonPlaq e e' : ℝ))) *
      wilsonBoltzmann4D s β (Function.update ω e g) ≤
      wilsonBoltzmann4D s β (Function.update (Function.update ω e' h) e g) := by
    intro g
    have hk := abs_le.mp (hkey g)
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left hk.1 hβ]
  have hhi : ∀ g, wilsonBoltzmann4D s β (Function.update (Function.update ω e' h) e g) ≤
      Real.exp (β * T) * Real.exp (2 * b * β * (commonPlaq e e' : ℝ)) *
        wilsonBoltzmann4D s β (Function.update ω e g) := by
    intro g
    have hk := abs_le.mp (hkey g)
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left hk.2 hβ]
  have hfin := tv_cond_le_of_ratio (μ := probHaar G) hW e ω (Function.update ω e' h)
    (Real.exp_pos (β * T)) hδ hlo hhi
  unfold oneLinkC
  simp only [hne, ↓reduceIte]
  linarith

omit [CompactSpace G] [T2Space G] in
/-- A plaquette function is an observable. -/
lemma plaq_obs {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (p : Plaquette4D N) :
    Measure.Obs (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) b :=
  ⟨(hs.comp (continuous_plaquetteHolonomy4D G p)).measurable, fun _ ↦ hb _⟩

end Wilson
/-! ## Part 3. Times, levels and the range of the one-link matrix -/

section Time

/-- The time of a shifted site is the time of the site or one more. -/
lemma shiftSite4D_apply_zero {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ 0 = x 0 ∨ shiftSite4D x μ 0 = x 0 + 1 := by
  unfold shiftSite4D
  by_cases h : μ = 0
  · subst h
    exact Or.inr (Function.update_self _ _ _)
  · exact Or.inl (Function.update_of_ne (Ne.symm h) _ _)

/-- The time of a link of a plaquette is the time of its site or one more. -/
lemma time_of_mem_plaqBoundary {N : Fin 4 → ℕ} {e : Link4D N} {p : Plaquette4D N}
    (h : e ∈ plaqBoundary p) : e.1 0 = p.1 0 ∨ e.1 0 = p.1 0 + 1 := by
  unfold plaqBoundary at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact shiftSite4D_apply_zero p.1 p.2.1.1
  · exact shiftSite4D_apply_zero p.1 p.2.1.2
  · exact Or.inl rfl

/-- One step on a circle of length at least two: the value goes up by one, or wraps to `0`. -/
lemma val_add_one_cases {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ZMod n) :
    (t + 1).val = t.val + 1 ∨ ((t + 1).val = 0 ∧ t.val + 1 = n) := by
  have hlt := ZMod.val_lt t
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  rcases Nat.lt_or_ge (t.val + 1) n with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have h' : t.val + 1 = n := by omega
    exact Or.inr ⟨by rw [h', Nat.mod_self], h'⟩

/-- The time of a link, as a number. -/
def linkTime {N : Fin 4 → ℕ} (e : Link4D N) : ℕ := (e.1 0).val

/-- The level of a link: the distance of its time from `k`. -/
def lev {N : Fin 4 → ℕ} (k : ℕ) (e : Link4D N) : ℕ := Nat.dist (linkTime e) k

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Two links of one plaquette, on a box of time extent `2 k + 1`, have levels that differ by
at most one. -/
lemma lev_le_of_common {k : ℕ} (hN0 : N 0 = 2 * k + 1) (hk : 1 ≤ k) {e e' : Link4D N}
    {p : Plaquette4D N} (he : e ∈ plaqBoundary p) (he' : e' ∈ plaqBoundary p) :
    lev k e' ≤ lev k e + 1 := by
  have h1 := time_of_mem_plaqBoundary he
  have h2 := time_of_mem_plaqBoundary he'
  have hc := val_add_one_cases (n := N 0) (by omega) (p.1 0)
  unfold lev linkTime Nat.dist
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
    rcases hc with hc | ⟨hc, hc'⟩ <;> omega

/-- **DW6.** On a box of time extent `2 k + 1` the one-link matrix has range one along the
level. -/
theorem rangeOne_oneLinkC {k : ℕ} (hN0 : N 0 = 2 * k + 1) (hk : 1 ≤ k) (b β : ℝ) :
    RangeOne (oneLinkC (N := N) b β) (lev k) := by
  intro e e' hlev
  unfold oneLinkC
  split_ifs with h
  · rfl
  · have hzero : commonPlaq e e' = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have := lev_le_of_common hN0 hk hp.1 hp.2
      omega
    rw [hzero]
    simp

end Time
/-! ## Part 4. The inner swap mean reads the cut layer only -/

section SwapInner

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- The swap weight does not move when a link of the first configuration whose time is
neither `0` nor `m` is changed. -/
lemma swapWeight_update_of_inner (s : G → ℝ) (β : ℝ) (U U' : Link4D (cons4 (m + 1) Ms) → G)
    {e : Link4D (cons4 (m + 1) Ms)} (h0 : linkTime e ≠ 0) (hm : linkTime e ≠ m) (x : G) :
    swapWeight s β Ms m (Function.update U e x) U' = swapWeight s β Ms m U U' := by
  have hC : bC ((selfEquiv G Ms m).symm (Function.update U e x)) =
      bC ((selfEquiv G Ms m).symm U) := by
    funext y
    change (selfEquiv G Ms m).symm (Function.update U e x) (Sum.inr (Sum.inr y)) =
      (selfEquiv G Ms m).symm U (Sum.inr (Sum.inr y))
    rw [selfEquiv_symm_apply, selfEquiv_symm_apply, selfLinkEquiv_cut]
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hm (timeOf_val m (Fin.last m))
  have hS : ∀ j : Fin (m + 1), linkTime e ≠ j.val →
      bS ((selfEquiv G Ms m).symm (Function.update U e x)) j =
        bS ((selfEquiv G Ms m).symm U) j := by
    intro j hj
    funext e3
    change (selfEquiv G Ms m).symm (Function.update U e x) (Sum.inl (j, e3)) =
      (selfEquiv G Ms m).symm U (Sum.inl (j, e3))
    rw [selfEquiv_symm_apply, selfEquiv_symm_apply, selfLinkEquiv_slice]
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact hj (timeOf_val m j)
  unfold swapWeight swapW kRaw kSelf
  rw [hC, hS 0 h0, hS (Fin.last m) hm]

omit [T2Space G] [SecondCountableTopology G] in
/-- **DW7, the locality.** The inner swap mean does not move when a link whose time is neither
`0` nor `m` is changed. -/
theorem swapInner_update_of_inner (s : G → ℝ) (β : ℝ) (U : Link4D (cons4 (m + 1) Ms) → G)
    {e : Link4D (cons4 (m + 1) Ms)} (h0 : linkTime e ≠ 0) (hm : linkTime e ≠ m) (x : G) :
    swapInner s β Ms m (Function.update U e x) = swapInner s β Ms m U := by
  unfold swapInner
  have h : (fun U' ↦ swapWeight s β Ms m (Function.update U e x) U') =
      fun U' ↦ swapWeight s β Ms m U U' :=
    funext fun U' ↦ swapWeight_update_of_inner s β U U' h0 hm x
  rw [h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- The swap weight is positive. -/
lemma swapWeight_pos (s : G → ℝ) (β : ℝ) (U U' : Link4D (cons4 (m + 1) Ms) → G) :
    0 < swapWeight s β Ms m U U' := by
  unfold swapWeight swapW
  refine div_pos ?_ (mul_pos (kSelf_wilsonP_pos s β _) (kSelf_wilsonP_pos s β _))
  unfold kRaw tempW
  exact mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- The swap weight is continuous in the pair of configurations. -/
lemma continuous_swapWeight {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) × (Link4D (cons4 (m + 1) Ms) → G) ↦
      swapWeight s β Ms m p.1 p.2) := by
  have hw : ∀ p, Continuous (wilsonP s β p) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hF : Continuous (fun q : Block G Ms m × Block G Ms m ↦
      swapW (wilsonP s β) q.1 q.2) := by
    unfold swapW
    exact (continuous_kRaw hw).div
      (((continuous_kSelf hw).comp continuous_fst).mul
        ((continuous_kSelf hw).comp continuous_snd))
      fun q ↦ (mul_pos (kSelf_wilsonP_pos s β _) (kSelf_wilsonP_pos s β _)).ne'
  have hf1 : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦ (selfEquiv G Ms m).symm p.1) :=
    (continuous_selfEquiv_symm G Ms m).comp continuous_fst
  have hf2 : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦ (selfEquiv G Ms m).symm p.2) :=
    (continuous_selfEquiv_symm G Ms m).comp continuous_snd
  have h1 : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦
      ((selfEquiv G Ms m).symm p.1, (selfEquiv G Ms m).symm p.2)) := hf1.prodMk hf2
  have hcomp : Continuous ((fun q : Block G Ms m × Block G Ms m ↦
      swapW (wilsonP s β) q.1 q.2) ∘
      (fun p : (Link4D (cons4 (m + 1) Ms) → G) × (Link4D (cons4 (m + 1) Ms) → G) ↦
        ((selfEquiv G Ms m).symm p.1, (selfEquiv G Ms m).symm p.2))) := hF.comp h1
  exact hcomp

omit [T2Space G] in
/-- The inner swap mean is measurable. -/
lemma measurable_swapInner {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Measurable (swapInner s β Ms m) := by
  have hF : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦
      wilsonBoltzmann4D s β p.2 * swapWeight s β Ms m p.1 p.2) :=
    ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul
      (continuous_swapWeight hs β)
  have hsm : StronglyMeasurable (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦
      wilsonBoltzmann4D s β p.2 * swapWeight s β Ms m p.1 p.2) := hF.stronglyMeasurable
  have hint : StronglyMeasurable (fun U : Link4D (cons4 (m + 1) Ms) → G ↦
      ∫ U', wilsonBoltzmann4D s β U' * swapWeight s β Ms m U U'
        ∂(linkHaar4D G (cons4 (m + 1) Ms))) := hsm.integral_prod_right'
  exact hint.measurable.div_const _

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- A section of the swap weight, in the second configuration, is continuous. -/
lemma continuous_swapWeight_right {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (U : Link4D (cons4 (m + 1) Ms) → G) :
    Continuous (fun U' : Link4D (cons4 (m + 1) Ms) → G ↦ swapWeight s β Ms m U U') := by
  have hcont := continuous_swapWeight (Ms := Ms) (m := m) hs β
  have hpair : Continuous (fun U' : Link4D (cons4 (m + 1) Ms) → G ↦ (U, U')) :=
    Continuous.prodMk continuous_const continuous_id
  have hcomp : Continuous ((fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦ swapWeight s β Ms m p.1 p.2) ∘
      (fun U' : Link4D (cons4 (m + 1) Ms) → G ↦ (U, U'))) := hcont.comp hpair
  exact hcomp

/-- A lower bound of the swap weight in the second configuration is a lower bound of the inner
swap mean. -/
lemma le_swapInner {s : G → ℝ} (hs : Continuous s) (β : ℝ) {c : ℝ}
    (U : Link4D (cons4 (m + 1) Ms) → G)
    (hlo : ∀ U' : Link4D (cons4 (m + 1) Ms) → G, c ≤ swapWeight s β Ms m U U') :
    c ≤ swapInner s β Ms m U := by
  have hc0 : ymExpect4D G s β (cons4 (m + 1) Ms)
      (fun _ : Link4D (cons4 (m + 1) Ms) → G ↦ c) = c :=
    ymExpect4D_const G hs β (cons4 (m + 1) Ms) c
  have hm0 : ymExpect4D G s β (cons4 (m + 1) Ms)
      (fun _ : Link4D (cons4 (m + 1) Ms) → G ↦ c) ≤
      ymExpect4D G s β (cons4 (m + 1) Ms)
        (fun U' : Link4D (cons4 (m + 1) Ms) → G ↦ swapWeight s β Ms m U U') :=
    ymExpect4D_mono G hs β (cons4 (m + 1) Ms) continuous_const
      (continuous_swapWeight_right hs β U) hlo
  unfold swapInner
  linarith

/-- An upper bound of the swap weight in the second configuration is an upper bound of the
inner swap mean. -/
lemma swapInner_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) {c : ℝ}
    (U : Link4D (cons4 (m + 1) Ms) → G)
    (hhi : ∀ U' : Link4D (cons4 (m + 1) Ms) → G, swapWeight s β Ms m U U' ≤ c) :
    swapInner s β Ms m U ≤ c := by
  have hc0 : ymExpect4D G s β (cons4 (m + 1) Ms)
      (fun _ : Link4D (cons4 (m + 1) Ms) → G ↦ c) = c :=
    ymExpect4D_const G hs β (cons4 (m + 1) Ms) c
  have hm0 : ymExpect4D G s β (cons4 (m + 1) Ms)
        (fun U' : Link4D (cons4 (m + 1) Ms) → G ↦ swapWeight s β Ms m U U') ≤
      ymExpect4D G s β (cons4 (m + 1) Ms)
        (fun _ : Link4D (cons4 (m + 1) Ms) → G ↦ c) :=
    ymExpect4D_mono G hs β (cons4 (m + 1) Ms) (continuous_swapWeight_right hs β U)
      continuous_const hhi
  unfold swapInner
  linarith

omit [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- The swap weight attains a least value. -/
lemma exists_swapWeight_min {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    ∃ p₀ : (Link4D (cons4 (m + 1) Ms) → G) × (Link4D (cons4 (m + 1) Ms) → G),
      ∀ U U' : Link4D (cons4 (m + 1) Ms) → G,
        swapWeight s β Ms m p₀.1 p₀.2 ≤ swapWeight s β Ms m U U' := by
  have hcont := continuous_swapWeight (Ms := Ms) (m := m) hs β
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨p₀, fun U U' ↦ isMinOn_iff.mp hp₀ (U, U') (Set.mem_univ _)⟩

omit [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- The swap weight attains a greatest value. -/
lemma exists_swapWeight_max {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    ∃ p₁ : (Link4D (cons4 (m + 1) Ms) → G) × (Link4D (cons4 (m + 1) Ms) → G),
      ∀ U U' : Link4D (cons4 (m + 1) Ms) → G,
        swapWeight s β Ms m U U' ≤ swapWeight s β Ms m p₁.1 p₁.2 := by
  have hcont := continuous_swapWeight (Ms := Ms) (m := m) hs β
  obtain ⟨p₁, -, hp₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  exact ⟨p₁, fun U U' ↦ isMaxOn_iff.mp hp₁ (U, U') (Set.mem_univ _)⟩

/-- The inner swap mean lies between two positive constants. -/
lemma exists_swapInner_bounds {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    ∃ mg Mg : ℝ, 0 < mg ∧ ∀ U : Link4D (cons4 (m + 1) Ms) → G,
      mg ≤ swapInner s β Ms m U ∧ swapInner s β Ms m U ≤ Mg := by
  obtain ⟨p₀, hp₀⟩ := exists_swapWeight_min (Ms := Ms) (m := m) hs β
  obtain ⟨p₁, hp₁⟩ := exists_swapWeight_max (Ms := Ms) (m := m) hs β
  exact ⟨swapWeight s β Ms m p₀.1 p₀.2, swapWeight s β Ms m p₁.1 p₁.2,
    swapWeight_pos s β _ _, fun U ↦
      ⟨le_swapInner hs β U fun U' ↦ hp₀ U U', swapInner_le hs β U fun U' ↦ hp₁ U U'⟩⟩

/-- **DW7, the weight.** The inner swap mean is a weight: measurable, and between two positive
constants. -/
theorem swapInner_weight {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    ∃ mg Mg : ℝ, Measure.Weight (swapInner s β Ms m) mg Mg := by
  obtain ⟨mg, Mg, hmg, hbd⟩ := exists_swapInner_bounds (Ms := Ms) (m := m) hs β
  exact ⟨mg, Mg, measurable_swapInner hs β, hmg, fun U ↦ (hbd U).1, fun U ↦ (hbd U).2⟩

end SwapInner

/-! ## Part 5. A plaquette away from the cut is a function of the first block -/

section FirstBlock

variable {G : Type*} {Ms : Fin 3 → ℕ}

/-- A plaquette at a site of time `t` reads the slices `t` and `t + 1` and the time-like links
above the slice `t`. -/
lemma plaquetteHolonomy4D_eq_of_slices [Group G] {L L' : ℕ} (U : Link4D (cons4 L Ms) → G)
    (V : Link4D (cons4 L' Ms) → G) (t : ZMod L) (t' : ZMod L')
    (hS : sliceAt t U = sliceAt t' V) (hS' : sliceAt (t + 1) U = sliceAt (t' + 1) V)
    (hT : timeAt t U = timeAt t' V) (y : Site3D Ms)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    plaquetteHolonomy4D U (consSite4D t y, pq) = plaquetteHolonomy4D V (consSite4D t' y, pq) := by
  obtain ⟨⟨μ, ν⟩, hμν⟩ := pq
  have hν : ν ≠ 0 := fun h ↦ by
    subst h
    exact absurd hμν (Fin.not_lt_zero _)
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.mpr hν
  simp only [plaquetteHolonomy4D]
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨a, rfl⟩
  · rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ, shiftSite4D_cons_zero,
      shiftSite4D_cons_succ]
    have e1 : U (consSite4D t y, 0) = V (consSite4D t' y, 0) := congrFun hT y
    have e2 : U (consSite4D (t + 1) y, Fin.succ c) = V (consSite4D (t' + 1) y, Fin.succ c) :=
      congrFun hS' (y, c)
    have e3 : U (consSite4D t (shiftSite3D y c), 0) = V (consSite4D t' (shiftSite3D y c), 0) :=
      congrFun hT (shiftSite3D y c)
    have e4 : U (consSite4D t y, Fin.succ c) = V (consSite4D t' y, Fin.succ c) :=
      congrFun hS (y, c)
    rw [e1, e2, e3, e4]
  · rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ, shiftSite4D_cons_succ,
      shiftSite4D_cons_succ]
    have e1 : U (consSite4D t y, Fin.succ a) = V (consSite4D t' y, Fin.succ a) :=
      congrFun hS (y, a)
    have e2 : U (consSite4D t (shiftSite3D y a), Fin.succ c) =
        V (consSite4D t' (shiftSite3D y a), Fin.succ c) := congrFun hS (shiftSite3D y a, c)
    have e3 : U (consSite4D t (shiftSite3D y c), Fin.succ a) =
        V (consSite4D t' (shiftSite3D y c), Fin.succ a) := congrFun hS (shiftSite3D y c, a)
    have e4 : U (consSite4D t y, Fin.succ c) = V (consSite4D t' y, Fin.succ c) :=
      congrFun hS (y, c)
    rw [e1, e2, e3, e4]

variable {m : ℕ}

/-- The slices of the first block are the lower slices of the configuration. -/
lemma sliceAt_firstBlock [MeasurableSpace G] (V : Link4D (cons4 (2 * (m + 1)) Ms) → G)
    (j : Fin (m + 1)) :
    sliceAt (timeOf m j) (firstBlock G Ms m V) = sliceAt (timeLo m j) V := by
  unfold firstBlock
  rw [sliceAt_selfEquiv]
  have h := sliceAt_blockEquiv_lo G Ms m ((blockEquiv G Ms m).symm V).1
    ((blockEquiv G Ms m).symm V).2 j
  rw [Prod.mk.eta, MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

/-- The time-like links of the first block between two of its slices are those of the
configuration. -/
lemma timeAt_firstBlock [MeasurableSpace G] (V : Link4D (cons4 (2 * (m + 1)) Ms) → G)
    (j : Fin m) :
    timeAt (timeOf m j.castSucc) (firstBlock G Ms m V) = timeAt (timeLo m j.castSucc) V := by
  unfold firstBlock
  rw [timeAt_selfEquiv_inner]
  have h := timeAt_blockEquiv_lo_inner G Ms m ((blockEquiv G Ms m).symm V).1
    ((blockEquiv G Ms m).symm V).2 j
  rw [Prod.mk.eta, MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

/-- **DW8.** The holonomy of a plaquette at a site of time `j < m` in the first block is the
holonomy of the plaquette at the corresponding site in the configuration. -/
theorem plaquetteHolonomy4D_firstBlock [Group G] [MeasurableSpace G]
    (V : Link4D (cons4 (2 * (m + 1)) Ms) → G) (j : Fin m)
    (y : Site3D Ms) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    plaquetteHolonomy4D (firstBlock G Ms m V) (consSite4D (timeOf m j.castSucc) y, pq) =
      plaquetteHolonomy4D V (consSite4D (timeLo m j.castSucc) y, pq) := by
  refine plaquetteHolonomy4D_eq_of_slices _ _ _ _ (sliceAt_firstBlock V j.castSucc) ?_
    (timeAt_firstBlock V j) y pq
  rw [timeOf_castSucc_add_one, timeLo_castSucc_add_one]
  exact sliceAt_firstBlock V j.succ

end FirstBlock

/-! ## Part 6. The local shift, the slope and the bound -/

section Bound

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- Real arithmetic: from the unwrapping identity and a covariance bound to a bound of the
difference of two means. -/
private lemma abs_le_of_mul_cov {x y z B B' S : ℝ} (hS : 0 < S)
    (hUW : (x - y) * S = x * S - z) (hcov : |z - x * S| ≤ S * B') (hB : B' ≤ B) :
    |x - y| ≤ B := by
  have e1 : |x - y| * S = |(x - y) * S| := by rw [abs_mul, abs_of_pos hS]
  have h2 : |x - y| * S ≤ B * S := by
    rw [e1, hUW, abs_sub_comm]
    refine le_trans hcov ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB hS.le
  exact le_of_mul_le_mul_right h2 hS

/-- **DW9, THE LOCAL SHIFT.** On the torus of time extent `2 k + 1` and on the torus of twice
that time extent, the means of a plaquette at a site of time `k` differ by at most the number
of links times `8 b (18 b β)^(k - 1) / (1 - 18 b β)`. -/
theorem abs_plaquette_shift_le {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) (hMs : ∀ a, 2 ≤ Ms a)
    (hα : 18 * b * β < 1) (p : Plaquette4D (cons4 (2 * k + 1) Ms))
    (hp : (p.1 0).val = k) :
    |ymExpect4D G s β (cons4 (2 * k + 1) Ms) (fun U ↦ s (plaquetteHolonomy4D U p)) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms)
          (fun V ↦ s (plaquetteHolonomy4D (firstBlock G Ms (2 * k) V) p))| ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hα0 : 0 ≤ 18 * b * β := by positivity
  have h1α : 0 < 1 - 18 * b * β := by linarith
  have hW := wilson_weight (N := cons4 (2 * k + 1) Ms) hs hb β
  obtain ⟨mg, Mg, hg⟩ := swapInner_weight (Ms := Ms) (m := 2 * k) hs β
  have hN : ∀ μ : Fin 4, 2 ≤ cons4 (2 * k + 1) Ms μ := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · change 2 ≤ 2 * k + 1
      omega
    · exact hMs a
  have hd : ∀ t : Link4D (cons4 (2 * k + 1) Ms), 1 < lev k t → plaqOsc b p t = 0 := by
    intro t ht
    unfold plaqOsc
    have hnot : t ∉ plaqBoundary p := by
      intro hmem
      have h1 := time_of_mem_plaqBoundary hmem
      have hn0 : cons4 (2 * k + 1) Ms 0 = 2 * k + 1 := rfl
      have hc := val_add_one_cases (n := cons4 (2 * k + 1) Ms 0) (by omega) (p.1 0)
      unfold lev linkTime Nat.dist at ht
      rcases h1 with h1 | h1 <;> rw [h1] at ht <;> rcases hc with hc | ⟨hc, hc'⟩ <;> omega
    simp only [hnot, ↓reduceIte]
  have hfree : ∀ e : Link4D (cons4 (2 * k + 1) Ms), ¬(linkTime e = 0 ∨ linkTime e = 2 * k) →
      ∀ ω x, swapInner s β Ms (2 * k) (Function.update ω e x) = swapInner s β Ms (2 * k) ω :=
    fun e he ω x ↦
      swapInner_update_of_inner s β ω (fun h ↦ he (Or.inl h)) (fun h ↦ he (Or.inr h)) x
  have hreads : ∀ t : Link4D (cons4 (2 * k + 1) Ms), lev k t < 1 + (k - 1) →
      ¬(linkTime t = 0 ∨ linkTime t = 2 * k) := by
    intro t ht h
    unfold lev Nat.dist at ht
    rcases h with h | h <;> rw [h] at ht <;> omega
  have hcov := Measure.cov_le (μ := probHaar G) hW (oneLinkC b β)
    (fun e e' ↦ oneLinkC_nonneg hb0 hβ e e') (wilson_interdep hs hb hβ) (18 * b * β) hα0 hα
    (fun e ↦ rowsum_oneLinkC_le hN hb0 hβ e) (lev k) (rangeOne_oneLinkC rfl hk b β)
    (plaq_obs hs hb p) (plaqOsc b p) (plaq_oscBound hb p) 1 (k - 1) hd hg
    (fun e ↦ linkTime e = 0 ∨ linkTime e = 2 * k) hfree hreads
  have hcov' : |ymExpect4D G s β (cons4 (2 * k + 1) Ms)
        (fun U ↦ s (plaquetteHolonomy4D U p) * swapInner s β Ms (2 * k) U) -
      ymExpect4D G s β (cons4 (2 * k + 1) Ms) (fun U ↦ s (plaquetteHolonomy4D U p)) *
        swapMean s β Ms (2 * k)| ≤
      swapMean s β Ms (2 * k) *
        ((∑ t : Link4D (cons4 (2 * k + 1) Ms),
            if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) *
          (∑ t, plaqOsc b p t) * (18 * b * β) ^ (k - 1) / (1 - 18 * b * β)) := hcov
  have hUW := unwrap_covariance hs β Ms (2 * k) (φ := fun U ↦ s (plaquetteHolonomy4D U p))
    (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hpos := swapMean_pos hs β Ms (2 * k)
  have hSr : (∑ t : Link4D (cons4 (2 * k + 1) Ms),
      if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) := by
    have hle : (∑ t : Link4D (cons4 (2 * k + 1) Ms),
        if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) ≤
        ∑ _t : Link4D (cons4 (2 * k + 1) Ms), (1 : ℝ) :=
      Finset.sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
    have heq : (∑ _t : Link4D (cons4 (2 * k + 1) Ms), (1 : ℝ)) =
        (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) := by simp
    linarith
  have hSo := sum_plaqOsc_le hb0 p
  have hSo0 : 0 ≤ ∑ t, plaqOsc b p t :=
    Finset.sum_nonneg fun t _ ↦ by
      unfold plaqOsc
      split_ifs
      · positivity
      · exact le_rfl
  have hB : (∑ t : Link4D (cons4 (2 * k + 1) Ms),
        if linkTime t = 0 ∨ linkTime t = 2 * k then (1 : ℝ) else 0) *
      (∑ t, plaqOsc b p t) * (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) := by
    rw [div_le_div_iff_of_pos_right h1α]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 _)
    exact mul_le_mul hSr hSo hSo0 (Nat.cast_nonneg _)
  exact abs_le_of_mul_cov hpos hUW hcov' hB

/-- The number of sites of a time-first box. -/
lemma card_site4D_cons4 (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (cons4 L Ms)) = L * ∏ a : Fin 3, Ms a := by
  rw [card_site4D, Fin.prod_univ_succ]
  simp only [cons4_zero, cons4_succ]

/-- **DW10, THE SLOPE.** The derivative of the defect of the two tori of time extents `2 k + 1`
and `2 (2 k + 1)`. -/
theorem abs_defectSlope_cons_le {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) (hMs : ∀ a, 2 ≤ Ms a)
    (hα : 18 * b * β < 1) :
    |2 * ymExpect4D G s β (cons4 (2 * k + 1) Ms) (plaqSum s) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms) (plaqSum s)| ≤
      2 * (Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) : ℝ) * 6 *
        ((Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
          (18 * b * β) ^ (k - 1) / (1 - 18 * b * β)) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * k), j.val = k := ⟨⟨k, by omega⟩, rfl⟩
  have h1 := ymExpect4D_plaqSum_eq_card_mul (G := G) hs β
    (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms))
  have h2 := ymExpect4D_plaqSum_eq_card_mul (G := G) hs β
    (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms))
  have hcardN : Fintype.card (Site4D (cons4 (2 * (2 * k + 1)) Ms)) =
      2 * Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) := by
    rw [card_site4D_cons4, card_site4D_cons4]
    ring
  have hcard : (Fintype.card (Site4D (cons4 (2 * (2 * k + 1)) Ms)) : ℝ) =
      2 * (Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) : ℝ) := by
    exact_mod_cast hcardN
  have hterm : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      |ymExpect4D G s β (cons4 (2 * k + 1) Ms)
          (fun U ↦ s (plaquetteHolonomy4D U
            (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms)
          (fun V ↦ s (plaquetteHolonomy4D V
            (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms), pq)))| ≤
      (Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) := by
    intro pq
    have hfb : (fun V : Link4D (cons4 (2 * (2 * k + 1)) Ms) → G ↦
        s (plaquetteHolonomy4D V
          (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms), pq))) =
        fun V ↦ s (plaquetteHolonomy4D (firstBlock G Ms (2 * k) V)
          (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms), pq)) :=
      funext fun V ↦ by rw [plaquetteHolonomy4D_firstBlock]
    rw [hfb]
    refine abs_plaquette_shift_le hs hb hβ hk hMs hα _ ?_
    change (timeOf (2 * k) j.castSucc).val = k
    rw [timeOf_val, Fin.val_castSucc, hj]
  rw [h1, h2, hcard]
  have hsum : |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      (ymExpect4D G s β (cons4 (2 * k + 1) Ms)
          (fun U ↦ s (plaquetteHolonomy4D U
            (consSite4D (timeOf (2 * k) j.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D G s β (cons4 (2 * (2 * k + 1)) Ms)
          (fun V ↦ s (plaquetteHolonomy4D V
            (consSite4D (timeLo (2 * k) j.castSucc) (0 : Site3D Ms), pq))))| ≤
      6 * ((Fintype.card (Link4D (cons4 (2 * k + 1) Ms)) : ℝ) * (8 * b) *
        (18 * b * β) ^ (k - 1) / (1 - 18 * b * β)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun pq _ ↦ hterm pq) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_orientedPlanes4D]
    norm_num
  rw [Finset.sum_sub_distrib] at hsum
  have heq : ∀ c A B : ℝ, 2 * (c * A) - 2 * c * B = 2 * c * (A - B) := fun c A B ↦ by ring
  have h2c : (0 : ℝ) ≤ 2 * (Fintype.card (Site4D (cons4 (2 * k + 1) Ms)) : ℝ) := by positivity
  rw [heq, abs_mul, abs_of_nonneg h2c]
  nlinarith [mul_le_mul_of_nonneg_left hsum h2c]

/-- **DW11.** A bound of the slope on `[0, β]` bounds the swap defect: a conditional row, on
`ymExpect4D`. -/
theorem swapDefect4D_le_of_slope_bound {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) {C : ℝ}
    (hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D G s t (cons4 (m + 1) (spaceSides m)) (plaqSum s) -
        ymExpect4D G s t (cons4 (2 * (m + 1)) (spaceSides m)) (plaqSum s)| ≤ C) :
    swapDefect4D G s β (m + 1) ≤ β * C := by
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ 2 * Real.log (wilsonPartition4D G s u (cons4 (m + 1) (spaceSides m))) -
        Real.log (wilsonPartition4D G s u (cons4 (2 * (m + 1)) (spaceSides m))))
      (2 * ymExpect4D G s t (cons4 (m + 1) (spaceSides m)) (plaqSum s) -
        ymExpect4D G s t (cons4 (2 * (m + 1)) (spaceSides m)) (plaqSum s)) t := fun t ↦
    ((hasDerivAt_log_wilsonPartition4D hs t _).const_mul 2).sub
      (hasDerivAt_log_wilsonPartition4D hs t _)
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ ↦ (hderiv t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact hslope t ⟨ht.1, ht.2.le⟩) β ⟨hβ, le_rfl⟩
  simp only [wilsonPartition4D_beta_zero, Real.log_one, mul_zero, sub_zero,
    Real.norm_eq_abs] at hbound
  have hD := swapDefect4D_of_nonneg G s hβ (Nat.succ_pos m)
  have hh : wilsonPartition4D G s β (boxHalf4D (m + 1)) =
      wilsonPartition4D G s β (cons4 (m + 1) (spaceSides m)) :=
    wilsonPartition4D_congr_sides G (boxHalf4D_eq_cons4 (m + 1))
  have hf : wilsonPartition4D G s β (boxFull4D (m + 1)) =
      wilsonPartition4D G s β (cons4 (2 * (m + 1)) (spaceSides m)) :=
    wilsonPartition4D_congr_sides G (boxFull4D_eq_cons4 (m + 1))
  rw [hD, hh, hf]
  have habs := le_abs_self
    (2 * Real.log (wilsonPartition4D G s β (cons4 (m + 1) (spaceSides m))) -
      Real.log (wilsonPartition4D G s β (cons4 (2 * (m + 1)) (spaceSides m))))
  nlinarith [habs, hbound]

end Bound
/-! ## Part 7. The bound and its arithmetic -/

/-- The right side of the bound, as a function of `r = b β` and of `k`:
`24576 r (2 k + 1)^8 (18 r)^(k - 1) / (1 - 18 r)`. -/
noncomputable def oneLinkBound (r : ℝ) (k : ℕ) : ℝ :=
  24576 * r * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r) ^ (k - 1) / (1 - 18 * r)

section Defect

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **DW12, THE BOUND.** For a compact group, a continuous `s` with `|s| ≤ b`, `k ≥ 1`,
`0 ≤ β` and `18 b β < 1`: the swap defect of the side `2 k + 1` is at most
`24576 b β (2 k + 1)^8 (18 b β)^(k - 1) / (1 - 18 b β)`. A bounded window is not (UNB). -/
theorem swapDefect4D_le_oneLink {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) (hα : 18 * b * β < 1) :
    swapDefect4D G s β (2 * k + 1) ≤ oneLinkBound (b * β) k := by
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have h1α : 0 < 1 - 18 * b * β := by linarith
  have hα0 : 0 ≤ 18 * b * β := by positivity
  have hcSN : Fintype.card (Site4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) =
      8 * (2 * k + 1) ^ 4 := by
    rw [card_site4D_cons4]
    simp only [spaceSides, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hcLN : Fintype.card (Link4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) =
      32 * (2 * k + 1) ^ 4 := by
    rw [card_link4D, ← card_site4D, hcSN]
    ring
  have hcS : (Fintype.card (Site4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) : ℝ) =
      8 * ((2 * k + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hcSN]
    push_cast
    ring
  have hcL : (Fintype.card (Link4D (cons4 (2 * k + 1) (spaceSides (2 * k)))) : ℝ) =
      32 * ((2 * k + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hcLN]
    push_cast
    ring
  have hL : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D G s t (cons4 (2 * k + 1) (spaceSides (2 * k))) (plaqSum s) -
        ymExpect4D G s t (cons4 (2 * (2 * k + 1)) (spaceSides (2 * k))) (plaqSum s)| ≤
      24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
        ((18 * b * β) ^ (k - 1) / (1 - 18 * b * β)) := by
    intro t ht
    have htα : 18 * b * t ≤ 18 * b * β :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have ht0 : 0 ≤ 18 * b * t := mul_nonneg (by positivity) ht.1
    have ht1 : 18 * b * t < 1 := lt_of_le_of_lt htα hα
    have h1t : 0 < 1 - 18 * b * t := by linarith
    have hMs : ∀ a : Fin 3, 2 ≤ spaceSides (2 * k) a := fun a ↦ by
      change 2 ≤ 2 * (2 * k + 1)
      omega
    refine le_trans (abs_defectSlope_cons_le hs hb ht.1 hk hMs ht1) ?_
    rw [hcS, hcL]
    have hpow : (18 * b * t) ^ (k - 1) ≤ (18 * b * β) ^ (k - 1) :=
      pow_le_pow_left₀ ht0 htα _
    have hq : 0 ≤ (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) :=
      div_nonneg (pow_nonneg hα0 _) h1α.le
    have hdiv : (18 * b * t) ^ (k - 1) / (1 - 18 * b * t) ≤
        (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) := by
      rw [div_le_iff₀ h1t]
      calc (18 * b * t) ^ (k - 1) ≤ (18 * b * β) ^ (k - 1) := hpow
        _ = (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) * (1 - 18 * b * β) :=
            (div_mul_cancel₀ _ h1α.ne').symm
        _ ≤ (18 * b * β) ^ (k - 1) / (1 - 18 * b * β) * (1 - 18 * b * t) :=
            mul_le_mul_of_nonneg_left (by linarith) hq
    calc 2 * (8 * ((2 * k + 1 : ℕ) : ℝ) ^ 4) * 6 *
          (32 * ((2 * k + 1 : ℕ) : ℝ) ^ 4 * (8 * b) * (18 * b * t) ^ (k - 1) /
            (1 - 18 * b * t))
        = 24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
            ((18 * b * t) ^ (k - 1) / (1 - 18 * b * t)) := by ring
      _ ≤ 24576 * b * ((2 * k + 1 : ℕ) : ℝ) ^ 8 *
            ((18 * b * β) ^ (k - 1) / (1 - 18 * b * β)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
  have h := swapDefect4D_le_of_slope_bound hs hβ (2 * k) hslope
  refine le_trans h (le_of_eq ?_)
  unfold oneLinkBound
  ring

end Defect

/-- The bound does not decrease in `r`. -/
lemma oneLinkBound_mono {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (hr' : 18 * r' < 1) (k : ℕ) :
    oneLinkBound r k ≤ oneLinkBound r' k := by
  unfold oneLinkBound
  have hr'0 : 0 ≤ r' := le_trans hr hrr
  have h1 : 0 < 1 - 18 * r' := by linarith
  have h2 : 0 < 1 - 18 * r := by linarith
  have hL : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 8 := by positivity
  have hp : (18 * r) ^ (k - 1) ≤ (18 * r') ^ (k - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hA : 24576 * r * ((2 * k + 1 : ℕ) : ℝ) ^ 8 ≤ 24576 * r' * ((2 * k + 1 : ℕ) : ℝ) ^ 8 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrr (by norm_num)) hL
  have hnum : 24576 * r * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r) ^ (k - 1) ≤
      24576 * r' * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r') ^ (k - 1) :=
    mul_le_mul hA hp (pow_nonneg (by positivity) _) (by positivity)
  have hq : 0 ≤ 24576 * r' * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r') ^ (k - 1) / (1 - 18 * r') :=
    div_nonneg (by positivity) h1.le
  rw [div_le_iff₀ h2]
  calc 24576 * r * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r) ^ (k - 1)
      ≤ 24576 * r' * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r') ^ (k - 1) := hnum
    _ = 24576 * r' * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r') ^ (k - 1) / (1 - 18 * r') *
          (1 - 18 * r') := (div_mul_cancel₀ _ h1.ne').symm
    _ ≤ 24576 * r' * ((2 * k + 1 : ℕ) : ℝ) ^ 8 * (18 * r') ^ (k - 1) / (1 - 18 * r') *
          (1 - 18 * r) := mul_le_mul_of_nonneg_left (by linarith) hq

/-- **DW13.** At `b β = 1/24` and `k = 214` (the side `429`) the bound is at most `1/80`. -/
theorem oneLinkBound_le_at_24 : oneLinkBound (1 / 24) 214 ≤ 1 / 80 := by
  unfold oneLinkBound
  norm_num

/-- **DW13.** At `b β = 1/20` and `k = 680` (the side `1361`) the bound is at most `1/80`. -/
theorem oneLinkBound_le_at_20 : oneLinkBound (1 / 20) 680 ≤ 1 / 80 := by
  have hpow : (18 * (1 / 20 : ℝ)) ^ (680 - 1) = (((9 : ℝ) / 10) ^ 97) ^ 7 := by
    rw [← pow_mul]
    norm_num
  unfold oneLinkBound
  rw [hpow]
  norm_num

/-- **DW14.** For every `r ≥ 0` with `18 r < 1` the bound is at most `1/80` at some `k ≥ 1`. -/
theorem exists_oneLinkBound_le {r : ℝ} (hr : 0 ≤ r) (hr' : 18 * r < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ oneLinkBound r k ≤ 1 / 80 := by
  have h1 : 0 < 1 - 18 * r := by linarith
  have ha0 : 0 ≤ 18 * r := by positivity
  have ha : |18 * r| < 1 := by
    rw [abs_of_nonneg ha0]
    exact hr'
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 ha
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 24576 * r * 6561 / (1 - 18 * r) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (by positivity) h1.le
  have hK1 : 0 < K + 1 := by linarith
  have hε : (0 : ℝ) < 1 / (80 * (K + 1)) := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 8 * (18 * r) ^ n ≤ 1 / (80 * (K + 1)) :=
    ht.eventually (eventually_le_nhds hε)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn, hn3⟩ : ∃ n : ℕ, n₀ ≤ n ∧ 3 ≤ n := ⟨max n₀ 3, le_max_left _ _, le_max_right _ _⟩
  have hx := hn₀ n hn
  refine ⟨n + 1, by omega, ?_⟩
  unfold oneLinkBound
  have hLN : (2 * (n + 1) + 1 : ℕ) ≤ 3 * n := by omega
  have hL : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hLN
  have hL8 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 8 ≤ 6561 * (n : ℝ) ^ 8 := by
    calc ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 8 ≤ (3 * (n : ℝ)) ^ 8 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hL 8
      _ = 6561 * (n : ℝ) ^ 8 := by ring
  have han : 0 ≤ (18 * r) ^ n := pow_nonneg ha0 _
  have hKeq : 24576 * r * 6561 = K * (1 - 18 * r) := by
    rw [hK, div_mul_cancel₀ _ h1.ne']
  have hstep1 : 24576 * r * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 8 * (18 * r) ^ n ≤
      24576 * r * 6561 * ((n : ℝ) ^ 8 * (18 * r) ^ n) := by
    have h3 := mul_le_mul_of_nonneg_right hL8 han
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 24576 * r)
    nlinarith [h4]
  have hstep2 : 24576 * r * 6561 * ((n : ℝ) ^ 8 * (18 * r) ^ n) ≤
      K * (1 - 18 * r) * (1 / (80 * (K + 1))) := by
    rw [hKeq]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg hK0 h1.le)
  have hstep3 : K * (1 - 18 * r) * (1 / (80 * (K + 1))) ≤ 1 / 80 * (1 - 18 * r) := by
    have h80 : (0 : ℝ) < 80 * (K + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ h80]
    nlinarith [mul_nonneg hK0 h1.le, h1.le]
  rw [Nat.add_sub_cancel, div_le_iff₀ h1]
  linarith

/-! ## Part 8. The two targets -/

section Targets

/-- The plaquette character of SU(2) is at most `2` in absolute value. -/
lemma su2_abs_charPlaq_le (g : SU2Group) : |charPlaq SU2Group su2FundRep g| ≤ 2 := by
  have h := abs_charPlaq_le_dim SU2Group su2FundRep g
  exact_mod_cast h

/-- The plaquette character of the E8 group is at most `248` in absolute value. -/
lemma e8_abs_wilsonPlaq_le (g : E8CompactGroup) : |e8GaugeCarrier.wilsonPlaq g| ≤ 248 := by
  have h := abs_charPlaq_le_dim E8CompactGroup e8GaugeCarrier.rep g
  exact_mod_cast h

/-- SU(2) with its fundamental character: the side `429` is cold at every `0 ≤ β ≤ 1/48`. -/
theorem su2_cold_at_429 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 48) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β 429 ≤ 1 / 80 := by
  have h : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β 429 ≤
      oneLinkBound (2 * β) 214 :=
    swapDefect4D_le_oneLink su2GaugeCarrier.continuous_wilsonPlaq su2_abs_charPlaq_le hβ
      (k := 214) (by norm_num) (by linarith)
  have hm := oneLinkBound_mono (r := 2 * β) (r' := 1 / 24) (by linarith) (by linarith)
    (by norm_num) 214
  exact le_trans h (le_trans hm oneLinkBound_le_at_24)

/-- SU(2) with its fundamental character: the side `1361` is cold at every `0 ≤ β ≤ 1/40`. -/
theorem su2_cold_at_1361 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 40) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β 1361 ≤ 1 / 80 := by
  have h : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β 1361 ≤
      oneLinkBound (2 * β) 680 :=
    swapDefect4D_le_oneLink su2GaugeCarrier.continuous_wilsonPlaq su2_abs_charPlaq_le hβ
      (k := 680) (by norm_num) (by linarith)
  have hm := oneLinkBound_mono (r := 2 * β) (r' := 1 / 20) (by linarith) (by linarith)
    (by norm_num) 680
  exact le_trans h (le_trans hm oneLinkBound_le_at_20)

/-- **DW15.** SU(2) with its fundamental character: every coupling `0 ≤ β ≤ 1/48` is cold at
every side `N ≥ 13728`. A bounded window is not (UNB). -/
theorem su2_cold_window_48 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 48) {N : ℕ}
    (hN : 13728 ≤ N) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  have h429 := su2_cold_at_429 hβ hβ'
  have hfar := carrier_far su2GaugeCarrier β (N := 429) (by norm_num) h429 (M := N) (by omega)
  exact hfar.1.trans h429

/-- **DW15.** SU(2) with its fundamental character: every coupling `0 ≤ β ≤ 1/40` is cold at
every side `N ≥ 43552`. A bounded window is not (UNB). -/
theorem su2_cold_window_40 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 40) {N : ℕ}
    (hN : 43552 ≤ N) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  have h1361 := su2_cold_at_1361 hβ hβ'
  have hfar := carrier_far su2GaugeCarrier β (N := 1361) (by norm_num) h1361 (M := N)
    (by omega)
  exact hfar.1.trans h1361

/-- **DW15.** SU(2) with its fundamental character: for every `β₁ < 1/36` there is a side
from which every coupling `0 ≤ β ≤ β₁` is cold. A bounded window is not (UNB). -/
theorem su2_cold_window_lt_36 {β₁ : ℝ} (hβ₁ : β₁ < 1 / 36) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ β₁ →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  rcases lt_or_ge β₁ 0 with hneg | hpos
  · exact ⟨0, fun N _ β hβ hβ' ↦ absurd (lt_of_le_of_lt (le_trans hβ hβ') hneg) (lt_irrefl _)⟩
  · obtain ⟨k, hk, hbd⟩ := exists_oneLinkBound_le (r := 2 * β₁) (by linarith) (by linarith)
    refine ⟨32 * (2 * k + 1), fun N hN β hβ hβ' ↦ ?_⟩
    have hside : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (2 * k + 1) ≤
        1 / 80 := by
      have h : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (2 * k + 1) ≤
          oneLinkBound (2 * β) k :=
        swapDefect4D_le_oneLink su2GaugeCarrier.continuous_wilsonPlaq su2_abs_charPlaq_le hβ
          hk (by linarith)
      have hm := oneLinkBound_mono (r := 2 * β) (r' := 2 * β₁) (by linarith) (by linarith)
        (by linarith) k
      exact le_trans h (le_trans hm hbd)
    have hfar := carrier_far su2GaugeCarrier β (N := 2 * k + 1) (by omega) hside (M := N) hN
    exact hfar.1.trans hside

/-- **DW15, in the last cold coupling.** `1/48 ≤ lastCold N` at every side `N ≥ 13728`. -/
theorem su2_lastCold_ge_48 {N : ℕ} (hN : 13728 ≤ N) :
    (1 / 48 : ℝ) ≤ LastColdCoupling.lastCold N :=
  LastColdCoupling.le_lastCold (by omega) (su2_cold_window_48 (by norm_num) le_rfl hN)

/-- The E8 group with its carrier: the side `429` is cold at every `0 ≤ β ≤ 1/5952`. -/
theorem e8_cold_at_429 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 5952) :
    swapDefect4D E8CompactGroup e8GaugeCarrier.wilsonPlaq β 429 ≤ 1 / 80 := by
  have h : swapDefect4D E8CompactGroup e8GaugeCarrier.wilsonPlaq β 429 ≤
      oneLinkBound (248 * β) 214 :=
    swapDefect4D_le_oneLink e8GaugeCarrier.continuous_wilsonPlaq e8_abs_wilsonPlaq_le hβ
      (k := 214) (by norm_num) (by linarith)
  have hm := oneLinkBound_mono (r := 248 * β) (r' := 1 / 24) (by linarith) (by linarith)
    (by norm_num) 214
  exact le_trans h (le_trans hm oneLinkBound_le_at_24)

/-- **DW16.** The E8 group with its carrier of dimension `248`: every coupling
`0 ≤ β ≤ 1/5952` is cold at every side `N ≥ 13728`. A bounded window is not (UNB). -/
theorem e8_cold_window {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 5952) {N : ℕ} (hN : 13728 ≤ N) :
    swapDefect4D E8CompactGroup e8GaugeCarrier.wilsonPlaq β N ≤ 1 / 80 := by
  have h429 := e8_cold_at_429 hβ hβ'
  have hfar := carrier_far e8GaugeCarrier β (N := 429) (by norm_num) h429 (M := N) (by omega)
  exact hfar.1.trans h429

end Targets

end Aperanton.OneLinkDobrushinColdWindow4D

#print axioms Aperanton.OneLinkDobrushinColdWindow4D.integral_abs_sub_le_of_ratio
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.tv_cond_le_of_ratio
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.wilson_weight
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.wilson_interdep
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.rowsum_oneLinkC_le
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.rangeOne_oneLinkC
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.swapInner_update_of_inner
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.swapInner_weight
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.plaquetteHolonomy4D_firstBlock
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.abs_plaquette_shift_le
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.abs_defectSlope_cons_le
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.swapDefect4D_le_of_slope_bound
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.swapDefect4D_le_oneLink
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.exists_oneLinkBound_le
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.su2_cold_window_48
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.su2_cold_window_40
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.su2_cold_window_lt_36
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.su2_lastCold_ge_48
#print axioms Aperanton.OneLinkDobrushinColdWindow4D.e8_cold_window
