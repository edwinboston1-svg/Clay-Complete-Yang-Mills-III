import Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D
import Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D
import Aperanton.ColdSetStructure4D

/-!
# Rare pairs at the stopped Wilson attenuation threshold

Here h = 2(m+1), n = 2h and the spatial side is 4h. The two periods are h
and 2h. Both start points are drawn independently from the h-circle.
A preceding quarter-box bound pays for a short interval around that coupling.
The sufficient probability on the full interval remains a hypothesis.
-/

noncomputable section

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (half_side)

namespace Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D

section Tails

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- Bounds in both directions. Equality at the threshold belongs to the event. -/
theorem tail_sandwich {c : X → ℝ} (hc : Continuous c) (hr : ∀ x, 0 ≤ c x ∧ c x ≤ 1)
    {r : ℝ} (hp : 0 ≤ r) :
    ν.real {x | r ≤ c x} * r ^ 2 ≤ (∫ x, c x ^ 2 ∂ν) ∧
      (∫ x, c x ^ 2 ∂ν) ≤ ν.real {x | r ≤ c x} + r ^ 2 := by
  let E := {x | r ≤ c x}
  have he : MeasurableSet E := measurableSet_le measurable_const hc.measurable
  have hi := integrable_of_continuous_compact ν (hc.pow 2)
  have hi' (b : ℝ) : Integrable (E.indicator (fun _ ↦ b)) ν :=
    (integrable_const b).indicator he
  constructor
  · calc
      _ = ∫ x, E.indicator (fun _ ↦ r ^ 2) x ∂ν := by
        rw [integral_indicator_const _ he, smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono (hi' (r ^ 2)) hi
        intro x
        by_cases h : x ∈ E
        · rw [Set.indicator_of_mem h]
          exact pow_le_pow_left₀ hp (show r ≤ c x from h) 2
        · rw [Set.indicator_of_notMem h]
          exact sq_nonneg _
  · calc
      _ ≤ ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x + r ^ 2 ∂ν := by
        refine integral_mono hi ((hi' 1).add (integrable_const (r ^ 2))) ?_
        intro x
        change c x ^ 2 ≤ E.indicator (fun _ ↦ (1 : ℝ)) x + r ^ 2
        by_cases h : x ∈ E
        · rw [Set.indicator_of_mem h]
          have hx := hr x
          nlinarith [hx.1, hx.2, sq_nonneg r]
        · rw [Set.indicator_of_notMem h, zero_add]
          exact pow_le_pow_left₀ (hr x).1 (le_of_not_ge (show ¬r ≤ c x from h)) 2
      _ = _ := by
        rw [integral_add (hi' 1) (integrable_const _), integral_indicator_const _ he,
          smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul]

end Tails

/-- Actual probability, on any spatial side, at an exponential threshold. -/
def chance (t : ℝ) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (m : ℕ) (u : ℝ) : ℝ :=
  (wilsonStarts su2GaugeCarrier t M m).real
    {p | Real.exp (-u) ≤ wilsonAffinity su2GaugeCarrier t M m p}

theorem chance_bounds (t : ℝ) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (m : ℕ) (u : ℝ) :
    chance t M m u * Real.exp (-(2 * u)) ≤
      Real.exp (-exactAxis0Defect SU2Group su2FundRep t (2 * (m + 1)) M) ∧
    Real.exp (-exactAxis0Defect SU2Group su2FundRep t (2 * (m + 1)) M) ≤
      chance t M m u + Real.exp (-(2 * u)) := by
  let _ := wilsonStarts_probability su2GaugeCarrier t M m
  have h := tail_sandwich (wilsonStarts su2GaugeCarrier t M m)
    (wilsonAffinity_continuous su2GaugeCarrier t M m)
    (wilsonAffinity_range su2GaugeCarrier t M m) (Real.exp_pos (-u)).le
  rw [wilson_integral_affinity_sq,
    show Real.exp (-u) ^ 2 = Real.exp (-(2 * u)) by
      rw [sq, ← Real.exp_add]; congr 1; ring] at h
  exact h

/-- A rare set of independent starts suffices. Neither pair is a vacuum sample. -/
theorem defect_le_of_chance {t : ℝ} {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {m : ℕ} {u v : ℝ} (hp : Real.exp (-v) ≤ chance t M m u) :
    exactAxis0Defect SU2Group su2FundRep t (2 * (m + 1)) M ≤ 2 * u + v := by
  have h := (mul_le_mul_of_nonneg_right hp (Real.exp_pos (-(2 * u))).le).trans
    (chance_bounds t M m u).1
  rw [← Real.exp_add, Real.exp_le_exp] at h
  linarith

/-- A margin of one in the log suffices for the reverse implication. -/
theorem chance_of_margin {t : ℝ} {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {m : ℕ} {u v : ℝ} (hu : v ≤ 2 * u)
    (hd : exactAxis0Defect SU2Group su2FundRep t (2 * (m + 1)) M ≤ v - 1) :
    Real.exp (-v) ≤ chance t M m u := by
  have h := (chance_bounds t M m u).2
  have h₁ := Real.exp_le_exp.mpr (show -(2 * u) ≤ -v by linarith)
  have h₂ := Real.exp_le_exp.mpr (show -v + 1 ≤
    -exactAxis0Defect SU2Group su2FundRep t (2 * (m + 1)) M by linarith)
  rw [Real.exp_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (-v)).le
  linarith

/-- Short period of the auxiliary comparison, equal to n/2. -/
abbrev period (m : ℕ) := 2 * (m + 1)

/-- The same spatial side 2n used for the stopped time transfer. -/
abbrev wide (m : ℕ) : Fin 3 → ℕ := fun _ ↦ 2 * (2 * period m)

def scale (m : ℕ) : ℝ := 2 * (period m : ℝ)

def reading (t : ℝ) (m : ℕ) : ℝ :=
  exactAxis0Defect SU2Group su2FundRep t (period m) (wide m)

def pairChance (t : ℝ) (m : ℕ) : ℝ :=
  chance t (wide m) m (0.03 * scale m)

theorem high_excluded (t : ℝ) (m : ℕ)
    (hp : Real.exp (-(0.0465 * scale m)) ≤ pairChance t m) :
    reading t m ≤ 0.1065 * scale m := by
  have h : reading t m ≤ 2 * (0.03 * scale m) + 0.0465 * scale m :=
    defect_le_of_chance (m := m) (M := wide m) (u := 0.03 * scale m)
      (v := 0.0465 * scale m) (t := t) hp
  linarith

/-- The strict witness of (28) gives a sharper failure probability in (29). -/
theorem chance_at_high (t : ℝ) (m : ℕ) (hh : 0.10652 * scale m < reading t m) :
    pairChance t m < Real.exp (-(0.04652 * scale m)) := by
  by_contra! hp
  have h : reading t m ≤ 2 * (0.03 * scale m) + 0.04652 * scale m :=
    defect_le_of_chance (m := m) (M := wide m) (u := 0.03 * scale m)
      (v := 0.04652 * scale m) (t := t) hp
  linarith

theorem quarter_at_high {t : ℝ} (ht : 0 ≤ t) (m : ℕ)
    (hh : 0.10652 * scale m < reading t m) :
    scale m / 254 < swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) t (period m) := by
  have h : reading t m ≤
      27 * swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) t (period m) :=
    half_side SU2Group su2FundRep ht (period m)
  have hn : 0 ≤ scale m := by unfold scale; positivity
  linarith

/-- Two actual pressure comparisons, at either ordering of the two couplings.
The long period is subtracted before the absolute error is taken. -/
theorem reading_shift (a t : ℝ) (m : ℕ) :
    reading t m ≤ reading a m + 192 * scale m ^ 4 * |t - a| := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hb := abs_charPlaq_le_dim SU2Group su2FundRep
  have hh := (abs_le.mp (Aperanton.Psychrotes.abs_log_wilsonPartition4D_sub_le
    hs hb a t (cons4 (period m) (wide m)))).2
  have hf := (abs_le.mp (Aperanton.Psychrotes.abs_log_wilsonPartition4D_sub_le
    hs hb a t (cons4 (2 * period m) (wide m)))).1
  have hv (L : ℕ) : (∏ i : Fin 4, (cons4 L (wide m) i : ℝ)) =
      L * (2 * (2 * (period m : ℝ))) ^ 3 := by
    rw [Fin.prod_univ_four]
    change (L : ℝ) * ((2 * (2 * period m) : ℕ) : ℝ) *
      ((2 * (2 * period m) : ℕ) : ℝ) * ((2 * (2 * period m) : ℕ) : ℝ) = _
    push_cast
    ring
  rw [hv] at hh hf
  unfold reading exactAxis0Defect scale
  simp only [period, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hh hf ⊢
  linarith only [hh, hf]

/-- A genuine positive interval of validity of the specified rare-pair bound.
Only the initial quarter comparison is assumed, at a, never at t. -/
theorem rare_pairs_near_initial {a t : ℝ} (ha : 0 ≤ a) (m : ℕ)
    (hn : 2097152 ≤ scale m)
    (hinit : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) a (period m) ≤ 0.28)
    (hd : scale m ^ 3 * |t - a| ≤ 0.000242) :
    Real.exp (-(0.0465 * scale m)) ≤ pairChance t m := by
  have h₀ : reading a m ≤
      27 * swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) a (period m) :=
    half_side SU2Group su2FundRep ha (period m)
  have h₁ := reading_shift a t m
  have h₂ := mul_le_mul_of_nonneg_left hd (show 0 ≤ scale m by linarith)
  refine chance_of_margin (m := m) (M := wide m) (u := 0.03 * scale m)
    (v := 0.0465 * scale m) (t := t) (by linarith) ?_
  change reading t m ≤ 0.0465 * scale m - 1
  linarith only [hn, hinit, h₀, h₁, h₂]

/-- The same test over any stopped path of this width, including the stop itself. -/
theorem throughout_short_stop {a d : ℝ} (ha : 0 ≤ a) (m : ℕ)
    (hn : 2097152 ≤ scale m)
    (hinit : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) a (period m) ≤ 0.28)
    (hd : scale m ^ 3 * (d - a) ≤ 0.000242) :
    ∀ t ∈ Set.Icc a d, Real.exp (-(0.0465 * scale m)) ≤ pairChance t m ∧
      reading t m ≤ 0.1065 * scale m := by
  intro t ht
  have hw : scale m ^ 3 * |t - a| ≤ 0.000242 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
      (pow_nonneg (show 0 ≤ scale m by linarith) 3)).trans hd
  have h := rare_pairs_near_initial (t := t) ha m hn hinit hw
  exact ⟨h, high_excluded t m h⟩

end Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D
