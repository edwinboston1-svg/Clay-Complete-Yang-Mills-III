import Aperanton.CovariantGradientGapOnTypicalSU2WilsonFields4D
import Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
import Aperanton.CubicColdBoxCriterion4D
import Aperanton.BalabanSeamCancellation4D

/-!
# How many transfer modes can carry the Wilson comparison?

The time direction of the comparison has length 2 m. On the same
spatial slice, the defect at time m is the Rényi entropy of order
one half of the thermal spectral probabilities at time 2 m.

To control this entropy, start with the Wilson comparison of side m.
At each transverse doubling use the mixed box identity and exchange
the two equal axes. Antitonicity in time costs a factor of at most
three per direction. There is no coldness requirement at either size.

An upper bound a on that entropy selects at most 190 exp(a) excited
modes. If the retained trace exceeds 95/94 they carry more than 1/188
in total. Each has L(1 − r) < a + 2 log 190. The same estimate controls
the transition energy of every wave packet in the selected subspace.
Here r denotes an eigenvalue divided by the largest eigenvalue.
-/

noncomputable section

open Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.HalfTimeEntropyAllCouplings4D
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.BalabanSeamCancellation4D (exactAxis0Defect_antitone)
open SwapDefectSpine (Box bump boxDefect boxDefect_perm box4 SymBox lemma_2_mixed_upper)

namespace Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D

section Boxes

theorem transverse_step {g : Box 4 → ℝ} (hs : SymBox g)
    (hp : ∀ i b, 0 ≤ boxDefect g i b)
    (ht : ∀ b, boxDefect g 3 (bump b 3 1) ≤ boxDefect g 3 b)
    (s : Box 4) {i : Fin 4} (hi : i ≠ 3) (he : s i = s 3 + 1) :
    boxDefect g 3 (bump s i 1) ≤ 3 * boxDefect g 3 s := by
  have hx : bump s 3 1 ∘ Equiv.swap i 3 = bump s 3 1 := by
    funext k
    by_cases hk : k = i
    · subst k; simp [bump, hi, he]
    by_cases hk' : k = 3
    · subst k; simp [bump, hi, he]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk hk']
  have ha := boxDefect_perm hs (Equiv.swap i 3) i (bump s 3 1)
  rw [hx, Equiv.swap_apply_left] at ha
  linarith only [lemma_2_mixed_upper g s hi (hp i s), ha, ht s]

theorem three_directions {g : Box 4 → ℝ} (hs : SymBox g)
    (hp : ∀ i b, 0 ≤ boxDefect g i b)
    (ht : ∀ b, boxDefect g 3 (bump b 3 1) ≤ boxDefect g 3 b) :
    boxDefect g 3 (box4 2 2 2 0) ≤ 27 * boxDefect g 3 (box4 1 1 1 0) := by
  have ha := transverse_step hs hp ht (box4 1 1 1 0) (i := 0) (by decide) rfl
  have hb := transverse_step hs hp ht (box4 2 1 1 0) (i := 1) (by decide) rfl
  have hc := transverse_step hs hp ht (box4 2 2 1 0) (i := 2) (by decide) rfl
  rw [show bump (box4 1 1 1 0) 0 1 = box4 2 1 1 0 by
    ext i; fin_cases i <;> simp [bump, box4]] at ha
  rw [show bump (box4 2 1 1 0) 1 1 = box4 2 2 1 0 by
    ext i; fin_cases i <;> simp [bump, box4]] at hb
  rw [show bump (box4 2 2 1 0) 2 1 = box4 2 2 2 0 by
    ext i; fin_cases i <;> simp [bump, box4]] at hc
  linarith only [ha, hb, hc]

variable (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]

theorem time_antitone {d : ℕ} (R : ContUnitaryRep H d) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) [NeZero m] (b : Box 4) :
    boxDefect (logZBox H R t m) 3 (bump b 3 1) ≤ boxDefect (logZBox H R t m) 3 b := by
  rw [boxDefect_logZBox_eq_exactAxis0Defect, boxDefect_logZBox_eq_exactAxis0Defect]
  have hm : transverseOf m (bump b 3 1) 3 = transverseOf m b 3 := by
    ext i
    fin_cases i <;> simp [transverseOf, sideOf, bump, Equiv.swap_apply_def]
  have hl : sideOf m b 3 ≤ sideOf m (bump b 3 1) 3 := by
    simp only [sideOf, bump, Function.update_self]
    gcongr
    norm_num
  rw [exactAxis0Defect_congr H R t rfl hm]
  exact exactAxis0Defect_antitone H R ht _ _ (NeZero.pos _) hl _

theorem half_side {d : ℕ} (R : ContUnitaryRep H d) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) [NeZero m] :
    exactAxis0Defect H R t m (fun _ ↦ 2 * (2 * m)) ≤
      27 * swapDefect4D H (charPlaq H R) t m := by
  have h := three_directions (logZBox_symBox H R t m) (boxDefect_logZBox_nonneg H R ht m)
    (time_antitone H R ht m)
  have hl : sideOf m (box4 2 2 2 0) 3 = m := by simp [sideOf, box4]
  have hs : transverseOf m (box4 2 2 2 0) 3 = (fun _ ↦ 2 * (2 * m)) := by
    ext i
    fin_cases i <;> simp [transverseOf, sideOf, box4, Equiv.swap_apply_def] <;> omega
  rw [boxDefect_logZBox_eq_exactAxis0Defect, exactAxis0Defect_congr H R t hl hs,
    ← swapDefect4D_eq_boxDefect_logZBox H R ht m] at h
  exact h

end Boxes

section Filter

variable {ι : Type*} (w : ι → ℝ)

def mass (s : Finset ι) := ∑ i ∈ s, w i ^ 2

def amplitude (s : Finset ι) := ∑ i ∈ s, w i

theorem unit_le {s : Finset ι} {b : ι} (hb : b ∈ s) (hw : w b = 1) :
    1 ≤ mass w s := by
  have h := Finset.single_le_sum (f := fun i ↦ w i ^ 2) (fun i _ ↦ sq_nonneg _) hb
  rw [hw, one_pow] at h
  exact h

theorem amplitude_pos (hn : ∀ i, 0 ≤ w i) {s : Finset ι} {b : ι} (hb : b ∈ s)
    (hw : w b = 1) : 0 < amplitude w s :=
  (show 0 < w b by rw [hw]; norm_num).trans_le
    (Finset.single_le_sum (f := w) (fun i _ ↦ hn i) hb)

/-- Removing a lower tail cannot increase the squared sum of square
roots of the normalized weights. -/
theorem cut_ratio [Fintype ι] (hn : ∀ i, 0 ≤ w i) (s : Finset ι)
    (ho : ∀ i ∈ s, ∀ k ∉ s, w k ≤ w i) :
    amplitude w s * mass w univ ≤ amplitude w univ * mass w s := by
  classical
  have ham : amplitude w s + amplitude w sᶜ = amplitude w univ :=
    Finset.sum_add_sum_compl _ _
  have hms : mass w s + mass w sᶜ = mass w univ := Finset.sum_add_sum_compl _ _
  have hu : amplitude w s * mass w sᶜ ≤ amplitude w sᶜ * mass w s := by
    rw [mul_comm (amplitude w sᶜ), amplitude, mass, amplitude, mass,
      Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have h := mul_le_mul_of_nonneg_left (ho i hi k (Finset.mem_compl.mp hk))
      (mul_nonneg (hn i) (hn k))
    linarith only [h]
  rw [← ham, ← hms]
  linarith only [hu]

theorem cut_entropy [Fintype ι] (hn : ∀ i, 0 ≤ w i) (s : Finset ι)
    (ho : ∀ i ∈ s, ∀ k ∉ s, w k ≤ w i) {a : ℝ}
    (h : amplitude w univ ^ 2 ≤ a * mass w univ) (hp : 0 < mass w univ) :
    amplitude w s ^ 2 ≤ a * mass w s := by
  have hs : 0 ≤ amplitude w s := Finset.sum_nonneg fun i _ ↦ hn i
  have hm : 0 ≤ mass w s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu : 0 ≤ amplitude w univ := Finset.sum_nonneg fun i _ ↦ hn i
  have ha : amplitude w s ≤ amplitude w univ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ ↦ hn i)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = amplitude w s * (amplitude w s * mass w univ) := by ring
    _ ≤ amplitude w univ * (amplitude w univ * mass w s) :=
      mul_le_mul ha (cut_ratio w hn s ho) (mul_nonneg hs hp.le) hu
    _ = amplitude w univ ^ 2 * mass w s := by ring
    _ ≤ a * mass w univ * mass w s := mul_le_mul_of_nonneg_right h hm
    _ = _ := by ring

def limit (s : Finset ι) (ε : ℝ) := ε * mass w s / amplitude w s

def selected (s : Finset ι) (ε : ℝ) := s.filter fun i ↦ limit w s ε < w i

theorem budget {s : Finset ι} {ε : ℝ} (hp : 0 < amplitude w s) :
    limit w s ε * amplitude w s = ε * mass w s :=
  div_mul_cancel₀ _ hp.ne'

theorem discarded (hn : ∀ i, 0 ≤ w i) {s : Finset ι} {ε : ℝ}
    (he : 0 ≤ ε) (hp : 0 < amplitude w s) :
    mass w s ≤ mass w (selected w s ε) + ε * mass w s := by
  have h : mass w (s.filter fun i ↦ ¬ limit w s ε < w i) ≤ ε * mass w s := by
    rw [← budget w hp]
    let p := fun i ↦ limit w s ε < w i
    have hu : 0 ≤ limit w s ε :=
      div_nonneg (mul_nonneg he (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hp.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (show (s.filter fun i ↦ ¬ p i) ⊆ s from
        Finset.filter_subset _ _) (fun i _ _ ↦ hn i)) hu)
    rw [mass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (Finset.mem_filter.mp hi).2) (hn i)
  have he : mass w (selected w s ε) + mass w (s.filter fun i ↦ ¬ limit w s ε < w i) =
      mass w s := Finset.sum_filter_add_sum_filter_not _ _ _
  linarith only [he, h]

theorem count (hn : ∀ i, 0 ≤ w i) {s : Finset ι} {ε a : ℝ} (he : 0 < ε)
    (hb : 0 < amplitude w s) (hm : 0 < mass w s)
    (ha : amplitude w s ^ 2 ≤ a * mass w s) :
    ((selected w s ε).card : ℝ) ≤ a / ε := by
  have hc : ((selected w s ε).card : ℝ) * limit w s ε ≤ amplitude w s := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun i hi ↦
      (show limit w s ε < w i from (Finset.mem_filter.mp hi).2).le).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ hn i))
  have ht := mul_le_mul_of_nonneg_right hc hb.le
  rw [mul_assoc, budget w hb] at ht
  apply (le_div_iff₀ he).mpr
  apply le_of_mul_le_mul_right _ hm
  linarith only [ht, ha]

theorem weight {s : Finset ι} {ε a : ℝ} (he : 0 < ε)
    (hb : 0 < amplitude w s) (hm : 0 < mass w s)
    (ha : amplitude w s ^ 2 ≤ a * mass w s)
    {i : ι} (hi : i ∈ selected w s ε) :
    ε ^ 2 * mass w s < a * w i ^ 2 := by
  have ht := (div_lt_iff₀ hb).mp (show limit w s ε < w i from (Finset.mem_filter.mp hi).2)
  have hu := pow_lt_pow_left₀ ht (mul_pos he hm).le (by decide : 2 ≠ 0)
  apply lt_of_mul_lt_mul_right _ hm.le
  linarith only [hu, mul_le_mul_of_nonneg_left ha (sq_nonneg (w i))]

theorem hot_subset [DecidableEq ι] (hn : ∀ i, 0 ≤ w i) {s : Finset ι} {b : ι}
    (hb : b ∈ s) (hw : w b = 1) (hh : 1 + 1 / 94 < mass w s) :
    mass w s / 190 < mass w ((selected w s (1 / 190)).erase b) ∧
      1 / 188 < mass w ((selected w s (1 / 190)).erase b) := by
  have he := discarded w hn (show (0 : ℝ) ≤ 1 / 190 by norm_num) (amplitude_pos w hn hb hw)
  have hu : mass w (selected w s (1 / 190)) ≤
      mass w ((selected w s (1 / 190)).erase b) + 1 := by
    by_cases h : b ∈ selected w s (1 / 190)
    · have hh := Finset.sum_erase_add _ (fun i ↦ w i ^ 2) h
      rw [hw, one_pow] at hh
      exact hh.symm.le
    rw [Finset.erase_eq_of_notMem h]
    linarith
  constructor <;> linarith only [he, hu, hh]

end Filter

section Thermal

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

abbrev space (L : ℕ) : Fin 3 → ℕ := fun _ ↦ 2 * L
abbrev label (L j : ℕ) := Modes (space L) (4 * j)

variable (L j : ℕ) [NeZero L] (t : ℝ)

local notation "E" => gramEig G (space L) R t (4 * j)
local notation "Λ" => gramTopEig G (space L) R t (4 * j)

def ratio (i : label L j) := E i / Λ
def wave (i : label L j) := ratio L j t i ^ (L / 2)
def bandModes := univ.filter fun i ↦ ¬ ratio L j t i ≤ Real.exp (-512 * (L : ℝ) ^ 2)
def thermal := mass (wave L j t) (bandModes L j t)

theorem ratio_range (ht : 0 ≤ t) (i : label L j) :
    ratio L j t i ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := gramTopEig_pos G R ht (space L) (4 * j)
  exact ⟨div_nonneg (gramEig_nonneg G _ R t _ i) hp.le,
    (div_le_one hp).mpr (gramEig_le_top G _ R t _ i)⟩

theorem wave_nn (ht : 0 ≤ t) (i : label L j) : 0 ≤ wave L j t i :=
  pow_nonneg (ratio_range L j t ht i).1 _

theorem in_order (ht : 0 ≤ t) (i : label L j) (hi : i ∈ bandModes L j t)
    (k : label L j) (hk : k ∉ bandModes L j t) : wave L j t k ≤ wave L j t i := by
  simp only [bandModes, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hk
  exact pow_le_pow_left₀ (ratio_range L j t ht k).1 (hk.trans (lt_of_not_ge hi).le) _

theorem top (ht : 0 ≤ t) {b : label L j} (hb : E b = Λ) :
    b ∈ bandModes L j t ∧ wave L j t b = 1 := by
  have hr : ratio L j t b = 1 := by
    rw [ratio, hb, div_self (gramTopEig_pos G R ht (space L) (4 * j)).ne']
  have hl : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hx : Real.exp (-512 * (L : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hr]; exact hx.not_ge⟩, by
    rw [wave, hr, one_pow]⟩

theorem wave_sq (hl : 2 * (L / 2) = L) (i : label L j) :
    wave L j t i ^ 2 = ratio L j t i ^ L := by
  rw [wave, ← pow_mul, Nat.mul_comm, hl]

theorem total_mass (hl : 2 * (L / 2) = L) :
    mass (wave L j t) univ = normTrace G (space L) R t (4 * j) L := by
  rw [mass, normTrace_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ wave_sq L j t hl i

theorem total_amplitude :
    amplitude (wave L j t) univ = normTrace G (space L) R t (4 * j) (L / 2) := by
  rw [normTrace_eq_sum]
  rfl

theorem thermal_eq (M : ℕ) [NeZero M] (hl : 2 * (L / 2) = L) (he : L = 2 ^ j * M) :
    thermal L j t = lowTrace M j t := by
  subst L
  exact Finset.sum_congr rfl fun i _ ↦ wave_sq _ j t hl i

theorem half_renyi (ht : 0 ≤ t) (hl : 2 * (L / 2) = L) [NeZero (L / 2)] :
    amplitude (wave L j t) univ ^ 2 =
      Real.exp (polyAxis0Defect G R t (4 * j) (L / 2) (space L)) * mass (wave L j t) univ := by
  have hu (n : ℕ) : 0 < normTrace G (space L) R t (4 * j) n :=
    zero_lt_one.trans_le (sub_nonneg.mp (normTrace_facts G R ht (space L) (4 * j) n).1)
  rw [total_mass L j t hl, total_amplitude,
    polyAxis0Defect_eq_normTrace G R ht _ (NeZero.pos _) _, hl, Real.exp_sub,
    two_mul, Real.exp_add, Real.exp_log (hu _), Real.exp_log (hu _),
    div_mul_cancel₀ _ (hu _).ne', sq]

def cap := 27 * A t (L / 2) + 96 * ((L / 2 : ℕ) : ℝ) * (L : ℝ) ^ 3 * localError j

theorem entropy (hj : 120 ≤ j) (ht : t ∈ band j) (hl : 2 * (L / 2) = L)
    [NeZero (L / 2)] :
    amplitude (wave L j t) (bandModes L j t) ^ 2 ≤ Real.exp (cap L j t) * thermal L j t := by
  have ht' := (band_bound hj ht).1.le
  have hp : 0 < mass (wave L j t) univ := by
    rw [total_mass L j t hl]
    exact zero_lt_one.trans_le
      (sub_nonneg.mp (normTrace_facts G R ht' (space L) (4 * j) L).1)
  refine cut_entropy _ (wave_nn L j t ht') _ (in_order L j t ht') ?_ hp
  rw [half_renyi L j t ht' hl]
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply Real.exp_le_exp.mpr
  have hh : exactAxis0Defect G R t (L / 2) (space L) ≤ 27 * A t (L / 2) := by
    have h := half_side G R ht' (L / 2)
    have hs : (fun _ : Fin 3 ↦ 2 * (2 * (L / 2))) = space L := by
      ext; simp [space, hl]
    rw [exactAxis0Defect_congr G R t rfl hs] at h
    exact h
  unfold cap
  unfold space at hh ⊢
  linarith only [hh, (abs_le.mp (axis_cut hj ht (L / 2) L)).1]

end Thermal

section Excitations

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable (L j : ℕ) [NeZero L] (t : ℝ)

local notation "E" => gramEig G (space L) R t (4 * j)
local notation "Λ" => gramTopEig G (space L) R t (4 * j)

def cluster (b : label L j) : Finset (label L j) := by
  classical
  exact (selected (wave L j t) (bandModes L j t) (1 / 190)).erase b

theorem cluster_card (hj : 120 ≤ j) (ht : t ∈ band j) (hl : 2 * (L / 2) = L)
    [NeZero (L / 2)] {b : label L j} (hb : E b = Λ) :
    ((cluster L j t b).card : ℝ) ≤ 190 * Real.exp (cap L j t) := by
  classical
  have hn := wave_nn L j t (band_bound hj ht).1.le
  obtain ⟨htop, hw⟩ := top L j t (band_bound hj ht).1.le hb
  have hm := zero_lt_one.trans_le (unit_le _ htop hw)
  have hc := count _ hn (show (0 : ℝ) < 1 / 190 by norm_num) (amplitude_pos _ hn htop hw)
    hm (entropy L j t hj ht hl)
  unfold cluster
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) ?_
  linarith only [hc]

theorem cluster_mode (hj : 120 ≤ j) (ht : t ∈ band j) (hl : 2 * (L / 2) = L)
    [NeZero (L / 2)] {b : label L j} (hb : E b = Λ)
    {i : label L j} (hi : i ∈ cluster L j t b) :
    i ≠ b ∧ i ∈ bandModes L j t ∧ 0 < ratio L j t i ∧ ratio L j t i < 1 ∧
    thermal L j t / 190 ^ 2 < Real.exp (cap L j t) * ratio L j t i ^ L ∧
    L * (1 - ratio L j t i) < cap L j t + 2 * Real.log 190 := by
  classical
  have ht' := (band_bound hj ht).1.le
  have hn := wave_nn L j t ht'
  obtain ⟨htop, hw⟩ := top L j t ht' hb
  have hm := unit_le _ htop hw
  obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hi
  have hi' := (Finset.mem_filter.mp hs).1
  have hp := (Real.exp_pos _).trans (lt_of_not_ge (Finset.mem_filter.mp hi').2)
  have hu := (excited_bound (space L) t (4 * j) ht' hb i hne).trans_lt
    (edgeFactor_range (space L) t ht').2
  have hc := weight _ (show (0 : ℝ) < 1 / 190 by norm_num)
    (amplitude_pos _ hn htop hw) (zero_lt_one.trans_le hm) (entropy L j t hj ht hl) hs
  rw [wave_sq L j t hl] at hc
  refine ⟨hne, hi', hp, hu, ?_, ?_⟩
  · unfold thermal
    linarith only [hc]
  have ht₁ : 1 / (190 : ℝ) ^ 2 < Real.exp (cap L j t) * ratio L j t i ^ L := by
    linarith only [hc, hm]
  have hlog := Real.log_lt_log (by norm_num) ht₁
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' (pow_pos hp _).ne', Real.log_exp, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
    (Nat.cast_nonneg (α := ℝ) L)]

theorem cluster_hot (ht : 0 ≤ t) {b : label L j} (hb : E b = Λ)
    (h : 1 + 1 / 94 < thermal L j t) :
    thermal L j t / 190 < mass (wave L j t) (cluster L j t b) ∧
    1 / 188 < mass (wave L j t) (cluster L j t b) := by
  classical
  obtain ⟨hi, hw⟩ := top L j t ht hb
  exact hot_subset _ (wave_nn L j t ht) hi hw h

theorem cold_of_cluster (ht : 0 ≤ t) {b : label L j} (hb : E b = Λ)
    (h : mass (wave L j t) (cluster L j t b) ≤ 1 / 188) :
    thermal L j t ≤ 1 + 1 / 94 :=
  le_of_not_gt fun hh ↦ (cluster_hot L j t ht hb hh).2.not_ge h

end Excitations

section Dynamics

open MeasureTheory
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (packet packet_cost packet_norm cost envelope interval_factor variationRate)

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable (L j : ℕ) [NeZero L] (t : ℝ)

local notation "E" => gramEig G (space L) R t (4 * j)
local notation "Λ" => gramTopEig G (space L) R t (4 * j)
local notation "μ" => sliceHaar3D G (space L)
local notation "v" => vacuum (space L) t (4 * j)
local notation "F" => packet (space L) t (4 * j)

def scale := cap L j t + 2 * Real.log 190

theorem motion (hj : 120 ≤ j) (ht : t ∈ band j) (hl : 2 * (L / 2) = L)
    [NeZero (L / 2)] {b : label L j} (hb : E b = Λ)
    (a : label L j → ℝ) (ha : ∀ i, i ∉ cluster L j t b → a i = 0) :
    L * (∫ x, v b x ^ 2 * cost (space L) t (4 * j) b (F b a) x ∂μ) ≤
      2 * scale L j t * ∫ x, v b x ^ 2 * F b a x ^ 2 ∂μ := by
  have ht' := (band_bound hj ht).1.le
  rw [packet_cost _ _ _ ht' hb, packet_norm _ _ _ ht' hb]
  change (L : ℝ) * (2 * ∑ i, a i ^ 2 * E i * (1 - ratio L j t i)) ≤
    2 * scale L j t * ∑ i, a i ^ 2 * E i
  rw [mul_left_comm, mul_assoc (2 : ℝ), Finset.mul_sum (a := (L : ℝ)),
    Finset.mul_sum (a := scale L j t)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ cluster L j t b
  · have h := (cluster_mode L j t hj ht hl hb hi).2.2.2.2.2
    have he := mul_nonneg (sq_nonneg (a i)) (gramEig_nonneg G _ R t _ i)
    rw [mul_left_comm, mul_comm (scale L j t)]
    exact mul_le_mul_of_nonneg_left h.le he
  simp [ha i hi]

theorem local_variation (hj : 120 ≤ j) (ht : t ∈ band j) (hl : 2 * (L / 2) = L)
    [NeZero (L / 2)] (hl' : 2 ^ j ≤ L) {b : label L j} (hb : E b = Λ)
    (a : label L j → ℝ) (ha : ∀ i, i ∉ cluster L j t b → a i = 0) :
    (∫ x, v b x ^ 2 * envelope (space L) t (4 * j) b (F b a) x ∂μ) ≤
      variationRate j * scale L j t * ∫ x, v b x ^ 2 * F b a x ^ 2 ∂μ := by
  have he := motion L j t hj ht hl hb a ha
  have hp := interval_factor hj ht hl'
  have hl₀ : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hsc : 0 ≤ scale L j t := by
    have h₀ := (band_bound hj ht).1.le
    have hn : 0 ≤ swapDefect4D G su2GaugeCarrier.wilsonPlaq t (L / 2) := by
      rw [show su2GaugeCarrier.wilsonPlaq = charPlaq G R from rfl,
        swapDefect4D_eq_boxDefect_logZBox G R h₀]
      exact boxDefect_logZBox_nonneg G R h₀ _ _ _
    unfold scale cap localError
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hnn : 0 ≤ ∫ x, v b x ^ 2 * F b a x ^ 2 ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  simp_rw [envelope, mul_left_comm (v b _ ^ 2) (2 * Real.exp (4 * t))]
  rw [integral_const_mul]
  apply le_of_mul_le_mul_left _ hl₀
  linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (4 * t)).le,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hsc hnn)]

end Dynamics

section Intervals

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable (M : ℕ) [NeZero M]

theorem witness {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (hhot : 1 + 1 / 94 < lowTrace M j t) :
    let L := 2 ^ j * M
    ∃ b : label L j, gramEig G (space L) R t (4 * j) b = gramTopEig G (space L) R t (4 * j) ∧
      ((cluster L j t b).card : ℝ) ≤ 190 * Real.exp (cap L j t) ∧
      1 / 188 < mass (wave L j t) (cluster L j t b) ∧
      lowTrace M j t / 190 < mass (wave L j t) (cluster L j t b) ∧
      ∃ i ∈ cluster L j t b, i ≠ b ∧ i ∈ bandModes L j t ∧
        0 < ratio L j t i ∧ ratio L j t i < 1 ∧
        L * (1 - ratio L j t i) < scale L j t := by
  classical
  intro L
  have hl : 2 * (L / 2) = L := by
    apply Nat.mul_div_cancel'
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (show j ≠ 0 by omega)) M
  have hl' : 0 < L := NeZero.pos L
  let _ : NeZero (L / 2) := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_gramEig_eq_top G (space L) R t (4 * j)
  have h := thermal_eq L j t M hl rfl
  rw [← h] at hhot ⊢
  obtain ⟨h₁, h₂⟩ := cluster_hot L j t (band_bound hj ht).1.le hb hhot
  refine ⟨b, hb, cluster_card L j t hj ht hl hb, h₂, h₁, ?_⟩
  have hne : (cluster L j t b).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at h₂
    norm_num [mass] at h₂
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hne, hband, hp, hu, -, hf⟩ := cluster_mode L j t hj ht hl hb hi
  exact ⟨i, hi, hne, hband, hp, hu, hf⟩

omit [NeZero M] in
theorem physical_cap {j : ℕ} (hj : 120 ≤ j) (t : ℝ) :
    cap (2 ^ j * M) j t =
      27 * swapDefect4D G su2GaugeCarrier.wilsonPlaq t (2 ^ j * M / 2) +
        matrixError M j / 2 := by
  have hl : 2 * (2 ^ j * M / 2) = 2 ^ j * M := by
    apply Nat.mul_div_cancel'
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (show j ≠ 0 by omega)) M
  have hs : 2 * (↑(2 ^ j * M / 2 : ℕ) : ℝ) = (2 : ℝ) ^ j * M := by exact_mod_cast hl
  unfold cap matrixError localError
  congr 1
  rw [show (↑(2 ^ j * M / 2 : ℕ) : ℝ) = 2 ^ j * M / 2 by linarith only [hs]]
  push_cast
  have e : Real.exp (j * (4 * Real.log 2)) = ((2 : ℝ) ^ j) ^ 4 := by
    rw [show (j : ℝ) * (4 * Real.log 2) = 4 * (j * Real.log 2) by ring,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.exp_sub, e]
  field_simp
  ring

theorem low_of_separation {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (hsep : let L := 2 ^ j * M
            ∀ i ∈ bandModes L j t, ratio L j t i < 1 →
              scale L j t ≤ L * (1 - ratio L j t i)) :
    lowTrace M j t ≤ 1 + 1 / 94 := by
  by_contra! h
  obtain ⟨_, _, _, _, _, i, _, _, hi, _, hu, hf⟩ := witness M hj ht h
  exact hf.not_ge (hsep i hi hu)

end Intervals

end Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D
