/-
  Aperanton/SchurOneLinkRow4D.lean -- THE ONE-LINK ROW OF EVERY GAUGE CARRIER FROM THE L² NORM OF
  ITS CHARACTER, AND THE COLD WINDOW `18 β exp (6 d β) < 1`.

  Serves: step 3 of the operator's plan of 2026-11-20 21:1x, its second rung (staked on
  `DOCS/III-EXOTHEN-II-THE-ALPOGE-CLAIMS-OF-2026-11-20-READ-AGAINST-THE-FOUR-ROADS.md`, section
  26, before this module landed).  The kernel's tilt lemma gives every carrier the row `d β` for
  each common plaquette, `d` the SUPREMUM of the character, and the window `β < 1 / (18 d)`.
  A change of another link moves the one-link conditional law by a tilt whose size is measured
  here in L² of Haar measure, where the character of an irreducible representation has norm ONE
  (Schur), and not in the supremum norm, where it has norm `d`.

    T   (Part 1) `tilt_l1_le_of_l2`: on a probability space, for two bounded measurable exponents
        `F0`, `F1` with `|F0|, |F1| ≤ B` and `∫ (F1 - F0)² ≤ Q²`, the laws `∝ exp F0` and
        `∝ exp F1` differ by at most `exp B · Q` in `L¹`.  From the tilt bound by the variance
        (`Su2OneLinkSharpRow4D.tilt_l1_le_of_variance`): along the segment the exponent stays in
        `[-B, B]`, so the tilted second moment is at most `exp (2B)` times the plain one.
    ROW (Part 2) `wilson_interdep_of_l2`: for a continuous class function `s`, invariant under the
        inverse, with `|s| ≤ b` and `∫ s² ≤ σ²` under Haar measure, on a box with every side at
        least two and at `0 ≤ t ≤ β₁`:
        `Measure.Interdep (probHaar G) (wilsonBoltzmann4D s t) (oneLinkC (σ * exp (6 b β₁)) t)`.
    CW  (Part 3) `cold_side_of_l2` (a cold side on the whole interval, by the row gateway);
        `carrier_cold_window_schur`: for every gauge carrier of dimension `d` and every `β₁ ≥ 0`
        with `18 exp (6 d β₁) β₁ < 1`, a side from which every coupling of `[0, β₁]` has
        `swapDefect4D ≤ 1/80`; `carrier_cold_window_lt`: the same for every
        `β₁ < 1 / (18 + 6 d)`; `e8_cold_window_schur`: E8 with its 248-dimensional character on
        `[0, 1/496]` (the kernel's window by the tilt lemma ends at `1/4464`).

  W = 0 for the method (Dobrushin 1968; the comparison of a tilted law with its base law by the
  bounds of the density; Schur's orthogonality); the build is the earning.

  WHAT THIS IS NOT (LAW 51).  For SU(2) the window of this module, `18 β exp (12 β) < 1`, ends
  near `0.0356` and is NARROWER than `1/18` of `Su2OneLinkSharpRow4D`, which uses the explicit
  one-link law of SU(2).  Every window here is a strong-coupling window, bounded for each group.
  A bounded window is not (UNB).  No `sorry`, no added axiom, no `native_decide`.
-/
import Aperanton.Su2OneLinkSharpRow4D
import Aperanton.SecondMomentColdBand4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SchurOneLinkRow4D

noncomputable section

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SwapDefectEnlargement
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.OneLinkRowColdWindow4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SimpleLieSharpRateAndE8Group4D

/-! ## Part 1. Two laws with bounded exponents: the distance by the L² norm of the difference -/

section Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integrable_of_abs_le {F : Ω → ℝ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ x, |F x| ≤ C) : Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

/-- **T, THE DISTANCE OF TWO LAWS BY THE L² NORM OF THE DIFFERENCE OF THEIR EXPONENTS.** On a
probability space, for measurable `F0`, `F1` with `|F0|, |F1| ≤ B` and `∫ (F1 - F0)² ≤ Q²`: the
laws `∝ exp F0` and `∝ exp F1` differ by at most `exp B · Q` in `L¹`. -/
theorem tilt_l1_le_of_l2 {F0 F1 : Ω → ℝ} (hF0 : Measurable F0) (hF1 : Measurable F1) {B : ℝ}
    (hF0b : ∀ x, |F0 x| ≤ B) (hF1b : ∀ x, |F1 x| ≤ B) {Q : ℝ} (hQ : 0 ≤ Q)
    (hl2 : ∫ x, (F1 x - F0 x) ^ 2 ∂μ ≤ Q ^ 2) :
    ∫ x, |Real.exp (F0 x) / (∫ y, Real.exp (F0 y) ∂μ) -
        Real.exp (F1 x) / (∫ y, Real.exp (F1 y) ∂μ)| ∂μ ≤ Real.exp B * Q := by
  have hh : Measurable fun x ↦ F1 x - F0 x := hF1.sub hF0
  have hhb : ∀ x, |F1 x - F0 x| ≤ 2 * B := fun x ↦ by
    have h0 := abs_le.mp (hF0b x)
    have h1 := abs_le.mp (hF1b x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hK0 := Real.exp_pos B
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hM : 0 < Real.exp B * Q + ε := by
    have h5 : 0 ≤ Real.exp B * Q := mul_nonneg hK0.le hQ
    linarith
  have hvar : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫ y, Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ) *
          (∫ y, (F1 y - F0 y) ^ 2 * Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ) -
        (∫ y, (F1 y - F0 y) * Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ) ^ 2 ≤
      (Real.exp B * Q + ε) ^ 2 * (∫ y, Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ) ^ 2 := by
    intro τ hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    -- along the segment the exponent stays in `[-B, B]`
    have hexpo : ∀ y, |F0 y + τ * (F1 y - F0 y)| ≤ B := fun y ↦ by
      have h0 := abs_le.mp (hF0b y)
      have h1 := abs_le.mp (hF1b y)
      have a0 := mul_le_mul_of_nonneg_left h0.1 (sub_nonneg.mpr hτ1)
      have a1 := mul_le_mul_of_nonneg_left h1.1 hτ0
      have c0 := mul_le_mul_of_nonneg_left h0.2 (sub_nonneg.mpr hτ1)
      have c1 := mul_le_mul_of_nonneg_left h1.2 hτ0
      exact abs_le.mpr ⟨by nlinarith [a0, a1], by nlinarith [c0, c1]⟩
    have hK : ∀ y, Real.exp (F0 y + τ * (F1 y - F0 y)) ≤ Real.exp B := fun y ↦
      Real.exp_le_exp.mpr (abs_le.mp (hexpo y)).2
    have hK' : ∀ y, Real.exp (-B) ≤ Real.exp (F0 y + τ * (F1 y - F0 y)) := fun y ↦
      Real.exp_le_exp.mpr (abs_le.mp (hexpo y)).1
    have hmE : Measurable fun y ↦ Real.exp (F0 y + τ * (F1 y - F0 y)) :=
      (hF0.add (hh.const_mul τ)).exp
    have hmQ : Measurable fun y ↦ (F1 y - F0 y) ^ 2 := hh.pow_const 2
    have iE : Integrable (fun y ↦ Real.exp (F0 y + τ * (F1 y - F0 y))) μ :=
      integrable_of_abs_le hmE (C := Real.exp B) fun y ↦ by
        have key : |Real.exp (F0 y + τ * (F1 y - F0 y))| ≤ Real.exp B := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact hK y
        exact key
    have iQ : Integrable (fun y ↦ (F1 y - F0 y) ^ 2) μ :=
      integrable_of_abs_le hmQ (C := (2 * B) ^ 2) fun y ↦ by
        have key : |(F1 y - F0 y) ^ 2| ≤ (2 * B) ^ 2 := by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hhb y) 2
        exact key
    have iS : Integrable
        (fun y ↦ (F1 y - F0 y) ^ 2 * Real.exp (F0 y + τ * (F1 y - F0 y))) μ :=
      integrable_of_abs_le (hmQ.mul hmE) (C := (2 * B) ^ 2 * Real.exp B) fun y ↦ by
        have key : |(F1 y - F0 y) ^ 2 * Real.exp (F0 y + τ * (F1 y - F0 y))| ≤
            (2 * B) ^ 2 * Real.exp B := by
          rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hhb y) 2) (hK y)
            (Real.exp_pos _).le (sq_nonneg _)
        exact key
    -- the normalisation is at least `exp (-B)`
    have hZlo : Real.exp (-B) ≤ ∫ y, Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ := by
      have h1 := integral_mono (integrable_const (μ := μ) (Real.exp (-B))) iE hK'
      simp only [integral_const, probReal_univ, one_smul] at h1
      exact h1
    -- the tilted second moment is at most `exp B` times the plain one
    have hS : ∫ y, (F1 y - F0 y) ^ 2 * Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ ≤
        Real.exp B * Q ^ 2 := by
      have h1 : ∫ y, (F1 y - F0 y) ^ 2 * Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ ≤
          ∫ y, (F1 y - F0 y) ^ 2 * Real.exp B ∂μ :=
        integral_mono iS (iQ.mul_const _) fun y ↦
          mul_le_mul_of_nonneg_left (hK y) (sq_nonneg (F1 y - F0 y))
      rw [integral_mul_const] at h1
      have h2 := mul_le_mul_of_nonneg_right hl2 hK0.le
      linarith
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ := ⟨_, rfl⟩
    obtain ⟨S, hSd⟩ : ∃ S : ℝ,
        S = ∫ y, (F1 y - F0 y) ^ 2 * Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ := ⟨_, rfl⟩
    obtain ⟨Z1, hZ1⟩ : ∃ Z1 : ℝ,
        Z1 = ∫ y, (F1 y - F0 y) * Real.exp (F0 y + τ * (F1 y - F0 y)) ∂μ := ⟨_, rfl⟩
    rw [← hZ] at hZlo
    rw [← hSd] at hS
    rw [← hZ, ← hSd, ← hZ1]
    have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZlo
    have hKZ : 1 ≤ Real.exp B * Z := by
      have h1 := mul_le_mul_of_nonneg_left hZlo hK0.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      exact h1
    have hQ2 : 0 ≤ Q ^ 2 := sq_nonneg Q
    have h1 : Z * S ≤ Z * (Real.exp B * Q ^ 2) := mul_le_mul_of_nonneg_left hS hZpos.le
    have h2 : Z * (Real.exp B * Q ^ 2) ≤ Z * (Real.exp B * Q ^ 2) * (Real.exp B * Z) := by
      have h3 : 0 ≤ Z * (Real.exp B * Q ^ 2) :=
        mul_nonneg hZpos.le (mul_nonneg hK0.le hQ2)
      have h4 := mul_le_mul_of_nonneg_left hKZ h3
      rw [mul_one] at h4
      exact h4
    have h5 : 0 ≤ Real.exp B * Q := mul_nonneg hK0.le hQ
    have h6 : (Real.exp B * Q) ^ 2 ≤ (Real.exp B * Q + ε) ^ 2 := by
      nlinarith [mul_nonneg h5 hε.le, sq_nonneg ε]
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg Z)
    nlinarith [h1, h2, h7, sq_nonneg Z1]
  have key := tilt_l1_le_of_variance (μ := μ) hF0 hh hF0b hhb hM hvar
  have e1 : ∀ x, F0 x + (F1 x - F0 x) = F1 x := fun x ↦ by ring
  simp only [e1] at key
  exact key

end Tilt

/-! ## Part 2. The one-link row of Wilson's weight from the L² norm of the plaquette function -/

section Row

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- A Haar integral of a continuous function is invariant under a left translation. -/
lemma integral_mul_left_eq {F : G → ℝ} (hF : Continuous F) (a : G) :
    ∫ g, F (a * g) ∂(probHaar G) = ∫ g, F g ∂(probHaar G) := by
  have hφ : Continuous fun g : G ↦ a * g := continuous_const_mul a
  have h := MeasureTheory.integral_map hφ.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ := Measure.map (fun g : G ↦ a * g) (probHaar G)))
  rw [probHaar_mul_left G a] at h
  exact h.symm

/-- On a box with every side at least two, a link lies in exactly six plaquettes. -/
lemma card_filter_plaqBoundary (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) :
    (Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p)).card = 6 := by
  have h : Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p) =
      linkStaplePlaquettes N e := by
    ext p
    rw [Finset.mem_filter, mem_linkStaplePlaquettes_iff]
    exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨Finset.mem_univ p, hp⟩⟩
  rw [h, card_linkStaplePlaquettes hN e]

/-- The staple energy is at most six times the bound of the plaquette function. -/
lemma abs_stapleEnergy_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (ω : Link4D N → G) (e : Link4D N) (g : G) :
    |stapleEnergy s ω e g| ≤ 6 * b := by
  unfold stapleEnergy
  have h1 : |∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
        s (plaquetteHolonomy4D (Function.update ω e g) p)| ≤
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
        |s (plaquetteHolonomy4D (Function.update ω e g) p)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
        |s (plaquetteHolonomy4D (Function.update ω e g) p)| ≤
      ∑ _p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p), b :=
    Finset.sum_le_sum fun p _ ↦ hb _
  have h3 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [Finset.sum_const, card_filter_plaqBoundary hN e, nsmul_eq_mul, h3] at h2
  exact le_trans h1 h2

/-- The staple energy is a continuous function of the value of the link. -/
lemma continuous_stapleEnergy (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    (ω : Link4D N → G) (e : Link4D N) : Continuous fun g : G ↦ stapleEnergy s ω e g := by
  obtain ⟨v, hv⟩ := exists_stapleEnergy_eq hN hconj hinv ω e
  have hfun : (fun g : G ↦ stapleEnergy s ω e g) = fun g ↦
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
        s (v p * g) := funext hv
  rw [hfun]
  exact continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_const_mul (v p))

/-- **The Haar second moment of the change of the staple energy** when another link changes:
at most `(2 σ · commonPlaq)²`, with `σ²` a bound of the Haar second moment of the plaquette
function. -/
lemma integral_diff_sq_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {σ : ℝ} (hl2 : ∫ g, s g ^ 2 ∂(probHaar G) ≤ σ ^ 2)
    {e e' : Link4D N} (hne : e ≠ e') (ω : Link4D N → G) (h : G) :
    ∫ g, (stapleEnergy s (Function.update ω e' h) e g - stapleEnergy s ω e g) ^ 2
        ∂(probHaar G) ≤ (2 * σ * (commonPlaq e e' : ℝ)) ^ 2 := by
  obtain ⟨v, v', hd⟩ := exists_stapleEnergy_diff hN hconj hinv hne ω h
  have hn0 : (0 : ℝ) ≤ (commonPlaq e e' : ℝ) := Nat.cast_nonneg _
  have hcard : ((Finset.univ.filter
      (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p)).card : ℝ) =
      (commonPlaq e e' : ℝ) := rfl
  -- pointwise: Cauchy–Schwarz over the common plaquettes
  have hpt : ∀ g : G,
      (stapleEnergy s (Function.update ω e' h) e g - stapleEnergy s ω e g) ^ 2 ≤
      (commonPlaq e e' : ℝ) * ∑ p ∈ Finset.univ.filter
        (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
        (2 * s (v' p * g) ^ 2 + 2 * s (v p * g) ^ 2) := fun g ↦ by
    rw [hd g, add_sub_cancel_left]
    have h1 : (∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
          (s (v' p * g) - s (v p * g))) ^ 2 ≤
        ((Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p)).card : ℝ) *
        ∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
          (s (v' p * g) - s (v p * g)) ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 : ∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
          (s (v' p * g) - s (v p * g)) ^ 2 ≤
        ∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
          (2 * s (v' p * g) ^ 2 + 2 * s (v p * g) ^ 2) :=
      Finset.sum_le_sum fun p _ ↦ by
        nlinarith [sq_nonneg (s (v' p * g) + s (v p * g))]
    rw [hcard] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hn0)
  -- the Haar second moment of a translate
  have hcs : ∀ w : G, Continuous fun g : G ↦ s (w * g) ^ 2 := fun w ↦
    (hs.comp (continuous_const_mul w)).pow 2
  have htr : ∀ w : G, ∫ g, s (w * g) ^ 2 ∂(probHaar G) ≤ σ ^ 2 := fun w ↦ by
    have h1 : ∫ g, s (w * g) ^ 2 ∂(probHaar G) = ∫ g, s g ^ 2 ∂(probHaar G) :=
      integral_mul_left_eq (F := fun g : G ↦ s g ^ 2) (hs.pow 2) w
    rw [h1]
    exact hl2
  have hterm : ∀ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
      ∫ g, (2 * s (v' p * g) ^ 2 + 2 * s (v p * g) ^ 2) ∂(probHaar G) ≤ 4 * σ ^ 2 :=
    fun p _ ↦ by
      have i1 : Integrable (fun g : G ↦ 2 * s (v' p * g) ^ 2) (probHaar G) :=
        continuous_integrable_probHaar (continuous_const.mul (hcs (v' p)))
      have i2 : Integrable (fun g : G ↦ 2 * s (v p * g) ^ 2) (probHaar G) :=
        continuous_integrable_probHaar (continuous_const.mul (hcs (v p)))
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
      have h1 := htr (v' p)
      have h2 := htr (v p)
      linarith
  have iT : ∀ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
      Integrable (fun g : G ↦ 2 * s (v' p * g) ^ 2 + 2 * s (v p * g) ^ 2) (probHaar G) :=
    fun p _ ↦ continuous_integrable_probHaar
      ((continuous_const.mul (hcs (v' p))).add (continuous_const.mul (hcs (v p))))
  have hint : Integrable (fun g : G ↦
      (stapleEnergy s (Function.update ω e' h) e g - stapleEnergy s ω e g) ^ 2)
      (probHaar G) :=
    continuous_integrable_probHaar
      (((continuous_stapleEnergy hN hs hconj hinv (Function.update ω e' h) e).sub
        (continuous_stapleEnergy hN hs hconj hinv ω e)).pow 2)
  have hintR : Integrable (fun g : G ↦ (commonPlaq e e' : ℝ) * ∑ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
      (2 * s (v' p * g) ^ 2 + 2 * s (v p * g) ^ 2)) (probHaar G) :=
    (integrable_finsetSum _ iT).const_mul _
  have hmono := integral_mono hint hintR hpt
  have hR : ∫ g, (commonPlaq e e' : ℝ) * ∑ p ∈ Finset.univ.filter
        (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
        (2 * s (v' p * g) ^ 2 + 2 * s (v p * g) ^ 2) ∂(probHaar G) ≤
      (commonPlaq e e' : ℝ) * ∑ _p ∈ Finset.univ.filter
        (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p), (4 * σ ^ 2) := by
    rw [integral_const_mul, integral_finsetSum _ iT]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hn0
  have hfin : (commonPlaq e e' : ℝ) * ∑ _p ∈ Finset.univ.filter
        (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p), (4 * σ ^ 2) =
      (2 * σ * (commonPlaq e e' : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  exact (hmono.trans hR).trans hfin.le

/-- **ROW, THE ONE-LINK ROW FROM THE L² NORM.** For a continuous class function `s` invariant
under the inverse, with `|s| ≤ b` and Haar second moment at most `σ²`: on a box with every side
at least two, at every coupling `0 ≤ t ≤ β₁`, a change of another link moves the one-link
conditional law of Wilson's weight by at most `σ exp (6 b β₁) t` for each common plaquette, in
total variation. The tilt lemma gives `b t`. -/
theorem wilson_interdep_of_l2 (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b) {σ : ℝ} (hσ : 0 ≤ σ)
    (hl2 : ∫ g, s g ^ 2 ∂(probHaar G) ≤ σ ^ 2) {t β₁ : ℝ} (ht : 0 ≤ t) (htβ : t ≤ β₁) :
    Measure.Interdep (probHaar G) (wilsonBoltzmann4D s t : (Link4D N → G) → ℝ)
      (oneLinkC (σ * Real.exp (6 * b * β₁)) t) := by
  intro e e' hne ω h
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 1)
  have hn0 : (0 : ℝ) ≤ (commonPlaq e e' : ℝ) := Nat.cast_nonneg _
  have hF0c := continuous_stapleEnergy hN hs hconj hinv ω e
  have hF1c := continuous_stapleEnergy hN hs hconj hinv (Function.update ω e' h) e
  have hm0 : Measurable fun g : G ↦ t * stapleEnergy s ω e g :=
    (continuous_const.mul hF0c).measurable
  have hm1 : Measurable fun g : G ↦ t * stapleEnergy s (Function.update ω e' h) e g :=
    (continuous_const.mul hF1c).measurable
  have hb0' : ∀ g : G, |t * stapleEnergy s ω e g| ≤ 6 * b * t := fun g ↦ by
    rw [abs_mul, abs_of_nonneg ht]
    have h1 := mul_le_mul_of_nonneg_left (abs_stapleEnergy_le hN hb ω e g) ht
    linarith
  have hb1' : ∀ g : G, |t * stapleEnergy s (Function.update ω e' h) e g| ≤ 6 * b * t :=
    fun g ↦ by
      rw [abs_mul, abs_of_nonneg ht]
      have h1 := mul_le_mul_of_nonneg_left
        (abs_stapleEnergy_le hN hb (Function.update ω e' h) e g) ht
      linarith
  have hQ : 0 ≤ t * (2 * σ * (commonPlaq e e' : ℝ)) :=
    mul_nonneg ht (mul_nonneg (mul_nonneg (by norm_num) hσ) hn0)
  have hl2' : ∫ g, (t * stapleEnergy s (Function.update ω e' h) e g -
        t * stapleEnergy s ω e g) ^ 2 ∂(probHaar G) ≤
      (t * (2 * σ * (commonPlaq e e' : ℝ))) ^ 2 := by
    have h1 := integral_diff_sq_le hN hs hconj hinv hl2 hne ω h
    have hfun : (fun g : G ↦ (t * stapleEnergy s (Function.update ω e' h) e g -
          t * stapleEnergy s ω e g) ^ 2) =
        fun g ↦ t ^ 2 * (stapleEnergy s (Function.update ω e' h) e g -
          stapleEnergy s ω e g) ^ 2 := by
      funext g
      ring
    rw [hfun, integral_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  have hl1 := tilt_l1_le_of_l2 (μ := probHaar G) hm0 hm1 hb0' hb1' hQ hl2'
  have hc0 : ∀ g : G, Measure.cond (probHaar G)
      (wilsonBoltzmann4D s t : (Link4D N → G) → ℝ) e ω g =
      Real.exp (t * stapleEnergy s ω e g) /
        ∫ g', Real.exp (t * stapleEnergy s ω e g') ∂(probHaar G) :=
    fun g ↦ cond_eq s t ω e g
  have hc1 : ∀ g : G, Measure.cond (probHaar G)
      (wilsonBoltzmann4D s t : (Link4D N → G) → ℝ) e (Function.update ω e' h) g =
      Real.exp (t * stapleEnergy s (Function.update ω e' h) e g) /
        ∫ g', Real.exp (t * stapleEnergy s (Function.update ω e' h) e g') ∂(probHaar G) :=
    fun g ↦ cond_eq s t (Function.update ω e' h) e g
  have hexp : Real.exp (6 * b * t) ≤ Real.exp (6 * b * β₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htβ (mul_nonneg (by norm_num) hb0))
  have h2 := mul_le_mul_of_nonneg_right hexp hQ
  unfold Measure.tv
  simp_rw [hc0, hc1]
  unfold oneLinkC
  simp only [hne, ↓reduceIte]
  linarith

end Row

/-! ## Part 3. The cold window of every gauge carrier -/

section Window

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **CW1, A COLD SIDE FROM THE L² NORM.** For a continuous class function `s` invariant under
the inverse, with `|s| ≤ b` and Haar second moment at most `σ²`, and `β₁ ≥ 0` with
`18 σ exp (6 b β₁) β₁ < 1`: one side is cold at every coupling of `[0, β₁]`. -/
theorem cold_side_of_l2 {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b) {σ : ℝ} (hσ : 0 ≤ σ)
    (hl2 : ∫ g, s g ^ 2 ∂(probHaar G) ≤ σ ^ 2) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁)
    (hα : 18 * (σ * Real.exp (6 * b * β₁)) * β₁ < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ β : ℝ, 0 ≤ β → β ≤ β₁ → swapDefect4D G s β (2 * k + 1) ≤ 1 / 80 :=
  exists_cold_side_of_row hs hb (c := σ * Real.exp (6 * b * β₁))
    (mul_nonneg hσ (Real.exp_pos _).le) hβ₁
    (fun k hk _ ht ↦ wilson_interdep_of_l2 (two_le_box k hk) hs hconj hinv hb hσ hl2
      ht.1 ht.2) hα

/-- **CW2, THE COLD WINDOW OF A GAUGE CARRIER.** For every gauge carrier of dimension `d` (a
compact group with an irreducible unitary representation of dimension `d ≥ 2`, Wilson's weight
with the real part of its character) and every `β₁ ≥ 0` with `18 exp (6 d β₁) β₁ < 1`: there is
a side from which every coupling `0 ≤ β ≤ β₁` is cold. A bounded window is not (UNB). -/
theorem carrier_cold_window_schur {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hα : 18 * Real.exp (6 * (d : ℝ) * β₁) * β₁ < 1) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ β₁ →
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := by
  have hbd : ∀ g : G, |C.wilsonPlaq g| ≤ (d : ℝ) := fun g ↦ abs_charPlaq_le_dim G C.rep g
  have hl2 : ∫ g, C.wilsonPlaq g ^ 2 ∂(probHaar G) ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow]
    exact SecondMomentColdBand4D.carrier_wilsonPlaq_sq_integral_le_one C
  have hα' : 18 * (1 * Real.exp (6 * (d : ℝ) * β₁)) * β₁ < 1 := by
    rw [one_mul]
    exact hα
  obtain ⟨k, hk, hcold⟩ := cold_side_of_l2 C.continuous_wilsonPlaq C.wilsonPlaq_conj
    C.wilsonPlaq_inv hbd zero_le_one hl2 hβ₁ hα'
  refine ⟨32 * (2 * k + 1), fun N hN β hβ hβ' ↦ ?_⟩
  have hside := hcold β hβ hβ'
  have hfar := carrier_far C β (N := 2 * k + 1) (by omega) hside (M := N) hN
  exact hfar.1.trans hside

/-- **CW3, A RATIONAL WINDOW.** For every gauge carrier of dimension `d` and every
`β₁ < 1 / (18 + 6 d)`: there is a side from which every coupling `0 ≤ β ≤ β₁` is cold. The
kernel's window by the tilt lemma is `β₁ < 1 / (18 d)`. -/
theorem carrier_cold_window_lt {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ}
    (hβ₁ : β₁ < 1 / (18 + 6 * (d : ℝ))) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ β₁ →
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := by
  rcases lt_or_ge β₁ 0 with hneg | hpos
  · exact ⟨0, fun N _ β hβ hβ' ↦ absurd (lt_of_le_of_lt (le_trans hβ hβ') hneg) (lt_irrefl _)⟩
  · refine carrier_cold_window_schur C hpos ?_
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hden : (0 : ℝ) < 18 + 6 * (d : ℝ) := by linarith
    have h1 : β₁ * (18 + 6 * (d : ℝ)) < 1 := (lt_div_iff₀ hden).mp hβ₁
    have hx0 : 0 ≤ 6 * (d : ℝ) * β₁ := mul_nonneg (mul_nonneg (by norm_num) hd0) hpos
    have hx1 : 6 * (d : ℝ) * β₁ < 1 := by nlinarith [h1, hpos]
    have hexp := Real.exp_bound_div_one_sub_of_interval hx0 hx1
    have h1x : 0 < 1 - 6 * (d : ℝ) * β₁ := by linarith
    have h2 : Real.exp (6 * (d : ℝ) * β₁) * (1 - 6 * (d : ℝ) * β₁) ≤ 1 :=
      (le_div_iff₀ h1x).mp hexp
    have h3 : Real.exp (6 * (d : ℝ) * β₁) * (18 * β₁) <
        Real.exp (6 * (d : ℝ) * β₁) * (1 - 6 * (d : ℝ) * β₁) :=
      mul_lt_mul_of_pos_left (by nlinarith [h1]) (Real.exp_pos _)
    nlinarith [h2, h3]

/-- **CW4, E8.** The compact group E8 with its 248-dimensional character: there is a side from
which every coupling `0 ≤ β ≤ 1/496` is cold. The kernel's window by the tilt lemma ends at
`1/4464`. -/
theorem e8_cold_window_schur : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 496 →
    swapDefect4D E8CompactGroup e8GaugeCarrier.wilsonPlaq β N ≤ 1 / 80 := by
  have he : Real.exp 3 < 21 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h4 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have h5 : (2.7182818286 : ℝ) ^ 3 < 21 := by norm_num
    rw [h2]
    linarith
  have hx : (6 * ((248 : ℕ) : ℝ) * (1 / 496) : ℝ) = 3 := by norm_num
  refine carrier_cold_window_schur e8GaugeCarrier (by norm_num) ?_
  rw [hx]
  linarith

end Window

#print axioms tilt_l1_le_of_l2
#print axioms wilson_interdep_of_l2
#print axioms cold_side_of_l2
#print axioms carrier_cold_window_schur
#print axioms carrier_cold_window_lt
#print axioms e8_cold_window_schur

end

end Aperanton.SchurOneLinkRow4D
