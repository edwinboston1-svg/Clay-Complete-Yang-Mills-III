import Aperanton.ACompletedSquareForTheWilsonPredictionWindow4D

import Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D

/-!
# The signed curvature of an actual Wilson prediction window

Use only finite differences of the same centered predictor. A mixed spatial
second difference is subtracted before estimating the total. Its full price
can be absorbed by the window itself for any second profile with no more
reflected energy. A strict uniform saving on the remaining signed sum is open.

The last section treats the actual rectangular Wilson law. A polynomial
multiplier cancels the term linear in the deficit at a separated source.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
open Aperanton.WilsonSquareSignal

namespace Aperanton.WilsonSquareWindow

set_option synthInstance.maxSize 512

section Clock

def budget (E : ℕ → ℝ) (d : ℕ) :=
  ∑ j ∈ Finset.range d, E (d+j)

def charge (D : ℕ → ℝ) (d : ℕ) :=
  ∑ j ∈ Finset.range d, ((j : ℝ)+1) * D (d+j)

def curvature (E : ℕ → ℝ) (n : ℕ) := E n - 2*E (n+1) + E (n+2)

def remainder (E : ℕ → ℝ) (d : ℕ) :=
  E (d+d) + (d : ℝ) * (E (d+d) - E (d+d+1))

theorem charge_eq (E : ℕ → ℝ) (d : ℕ) :
    charge (curvature E) d = E d - remainder E d := by
  have h (k : ℕ) : (∑ j ∈ Finset.range k, ((j : ℝ)+1)*curvature E (d+j)) =
      E d - (E (d+k) + (k : ℝ) * (E (d+k) - E (d+k+1))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, curvature]
      simp only [← Nat.add_assoc]
      ring
  exact h d

theorem weighted_innovations (E : ℕ → ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range d, ((d : ℝ) - 1 - j) * (E (d+j) - E (d+j+1))) =
      (d : ℝ)*E d - budget E d := by
  have h (k : ℕ) : (∑ j ∈ Finset.range k, ((d : ℝ) - 1 - j) * (E (d+j) - E (d+j+1))) =
      (d : ℝ)*E d - (∑ j ∈ Finset.range k, E (d+j)) - ((d : ℝ)-k)*E (d+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_succ, ← Nat.add_assoc]
      ring
  simpa only [budget, sub_self, zero_mul, sub_zero] using h d

private theorem late_le (E : ℕ → ℝ) (hn : ∀ j, 0 ≤ E j) (hm : Antitone E)
    (hd : Antitone (fun i ↦ E i - E (i + 1))) (d : ℕ) :
    (d : ℝ) * remainder E d ≤ 2 * budget E d := by
  have h (j : ℕ) (hj : j ≤ d) :
      E (d+d) + ((d : ℝ)-j)*(E (d+d)-E (d+d+1)) ≤ E (d+j) := by
    induction hj using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      have hx : E (d+d)-E (d+d+1) ≤ E (d+j)-E (d+j+1) :=
        hd (show d+j ≤ d+d by omega)
      rw [Nat.cast_succ, ← Nat.add_assoc] at ih
      linarith only [ih,hx]
  have hpair (j : ℕ) (hj : j < d) :
      remainder E d ≤ E (d+j) + E (d+(d-1-j)) := by
    have he : ((d-1-j : ℕ) : ℝ) = (d : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hh := h (d-1-j) (by omega)
    rw [he] at hh
    unfold remainder
    linarith only [h j hj.le, hh, hm (show d+d ≤ d+d+1 by omega),
      hn (d+d)]
  have hh := Finset.sum_le_sum (s := Finset.range d)
    (fun j hj ↦ hpair j (Finset.mem_range.mp hj))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun j ↦ E (d+j))] at hh
  exact hh.trans_eq (by unfold budget; ring)

def mixed (E D : ℕ → ℝ) (d n : ℕ) :=
  curvature E n - D (n+1) / (d : ℝ)^2

theorem mixed_charge (E D : ℕ → ℝ) (d : ℕ) :
    charge (mixed E D d) d =
      E d - remainder E d - charge (fun n ↦ D (n+1)) d / (d : ℝ)^2 := by
  rw [← charge_eq]
  simp only [charge, mixed, mul_sub, Finset.sum_sub_distrib, Finset.sum_div, mul_div_assoc]



private theorem space_paid (E D : ℕ → ℝ) (hn : ∀ j, 0 ≤ E j) (hm : Antitone E)
    {d : ℕ} (hd : 0 < d)
    (h : ∀ j < d, D (d + j + 1) ≤ 4 * E (d + j + 1)) :
    (d : ℝ) * (charge (fun n ↦ D (n+1)) d / (d : ℝ)^2) ≤ 4 * budget E d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : charge (fun n ↦ D (n+1)) d ≤ (d : ℝ) * (4 * budget E d) := by
    unfold charge budget
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hb : (j : ℝ) + 1 ≤ d := by exact_mod_cast hj'
    apply le_trans (mul_le_mul_of_nonneg_left ((h j hj').trans
      (mul_le_mul_of_nonneg_left (hm (show d+j ≤ d+j+1 by omega)) (by norm_num)))
      (show 0 ≤ (j : ℝ)+1 by positivity))
    exact mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num) (hn _))
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hle hd'.le]

theorem signed_saving (E D : ℕ → ℝ) (hn : ∀ j, 0 ≤ E j) (hm : Antitone E)
    (hc : Antitone (fun i ↦ E i - E (i + 1))) {d : ℕ} (hd : 0 < d)
    (h : ∀ j < d, D (d + j + 1) ≤ 4 * E (d + j + 1)) :
    (d : ℝ) * (E d - charge (mixed E D d) d) ≤ 6 * budget E d := by
  rw [mixed_charge]
  linarith only [late_le E hn hm hc d, space_paid E D hn hm hd h]

end Clock

section Physical

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
local notation "X" => (Link3D S → SU2Group)
local notation "σ" => sliceHaar3D SU2Group S
variable {t l : ℝ} {v : (Link3D S → SU2Group) → ℝ} {p : Site3D S → ℝ}

def contrast (t l : ℝ) (v : X → ℝ) (p q : Site3D S → ℝ) (n : ℕ) :=
  energy σ (fun x ↦ cooled t l v p n x - cooled t l v q n x)

local notation "W" => divided S t l
local notation "Er" q:max => series σ W (seed v q)

/-- Both factors of the second time difference are cooled from the same seed. -/
theorem signed_time (h : Wave t l v) (p : Site3D S → ℝ) (n : ℕ) :
    curvature (Er p) n =
      energy σ (fun x ↦ cooled t l v p n x - cooled t l v p (n+2) x) := by
  let z := cooled t l v p n
  have hz : Continuous z := iterate_cont σ (divided_ct S t l) (seed_ct h.2.1 p) n
  have hw := divided_ct S t l
  have hy := evolve_cont σ hw hz
  have hu := evolve_cont σ hw hy
  have he : cooled t l v p (n+2) = evolve σ W (evolve σ W z) := by
    unfold cooled
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rfl
  rw [he]
  have hs (x : X) : (z x - evolve σ W (evolve σ W z) x)^2 =
      z x ^ 2 - 2 * (z x * evolve σ W (evolve σ W z) x) +
        evolve σ W (evolve σ W z) x ^ 2 := by ring
  have hi := integrable_of_continuous_compact σ (hz.pow 2)
  have hj := integrable_of_continuous_compact σ (hz.mul hu)
  have hk := integrable_of_continuous_compact σ (hu.pow 2)
  have he' : (Er p) (n+1) = energy σ (evolve σ W z) := by
    rw [series, Function.iterate_succ_apply']
    rfl
  have he'' : (Er p) (n+2) = energy σ (evolve σ W (evolve σ W z)) :=
    congrArg (energy σ) he
  rw [curvature, he', he'']
  change energy σ z - 2 * energy σ (evolve σ W z) +
    energy σ (evolve σ W (evolve σ W z)) =
      energy σ (fun x ↦ z x - evolve σ W (evolve σ W z) x)
  unfold energy
  simp_rw [hs]
  erw [integral_add (hi.sub (hj.const_mul 2)) hk]
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  erw [integral_sub hi (hj.const_mul 2)]
  simp only [Pi.pow_apply, Pi.mul_apply, integral_const_mul]
  rw [symmetry σ hw (divided_symm S t l) hz hy]
  simp only [sq]

theorem drops (h : Wave t l v) (p : Site3D S → ℝ) :
    Antitone (Er p) ∧ Antitone (fun n ↦ (Er p) n - (Er p) (n+1)) := by
  constructor
  · apply antitone_nat_of_succ_le
    intro n
    unfold series
    rw [Function.iterate_succ_apply']
    exact schur_one h _ (iterate_cont σ (divided_ct S t l) (seed_ct h.2.1 p) n)
  · apply antitone_nat_of_succ_le
    intro n
    have hh := (energy_nonneg σ _).trans_eq (signed_time h p n).symm
    unfold curvature at hh
    linarith


/-- A comparison at m,2m controls the first innovation and a block of m
predictors beginning at any later cooling d. The price is relative to E d.
The proof uses no lower estimate on the uncooled trial. -/
theorem earlier_block (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {m d : ℕ} (hm : 0 < m) (hd : 2 * m ≤ d)
    {A : ℝ} (ha : (Er p) m ≤ Real.exp A * (Er p) (2 * m)) :
    (m : ℝ) * ground σ W v 0 (innovation t l v p d) ≤ A * (Er p) d ∧
    (m : ℝ) * Real.exp (-A) / d ≤ fraction (Er p) d := by
  have he := all_positive hs ht h hp
  have h₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hu : (m : ℝ) * loss (Er p) m ≤ A := by
    have hx := Real.log_le_log (he m) ha
    rw [Real.log_mul (Real.exp_pos A).ne' (he (2 * m)).ne', Real.log_exp] at hx
    rw [loss, mul_div_cancel₀ _ h₀.ne']
    linarith only [hx]
  have hl (k : ℕ) (hk : 2 * m ≤ k) :=
    step_floor he (energy_convex σ (divided_ct S t l) (divided_symm S t l)
      (seed_ct h.2.1 p)) hm hk
  constructor
  · rw [noise h]
    have hh := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-loss (Er p) m))
      (he d).le).trans (hl d hd)
    nlinarith only [mul_le_mul_of_nonneg_left hh h₀.le,
      mul_le_mul_of_nonneg_right hu (he d).le]
  have hstep (k : ℕ) :
      Real.exp (-(k : ℝ)*loss (Er p) m) * (Er p) d ≤ (Er p) (d+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show -((k:ℝ)+1)*loss (Er p) m =
        -loss (Er p) m + -(k:ℝ)*loss (Er p) m by ring, Real.exp_add, mul_assoc, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (hl _ (by omega))
  have hbound : Real.exp (-A) * (Er p) d ≤ (Er p) (d+m) :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hu] :
      -A ≤ -(m:ℝ)*loss (Er p) m)) (he d).le).trans (hstep m)
  have hsum : (m:ℝ) * (Real.exp (-A) * (Er p) d) ≤ budget (Er p) d := by
    have hsub : Finset.range m ⊆ Finset.range d := Finset.range_mono (by omega)
    have hx : (∑ _j ∈ Finset.range m, Real.exp (-A) * (Er p) d) ≤
        ∑ j ∈ Finset.range m, (Er p) (d+j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hbound.trans ((drops h p).1 (Nat.add_le_add_left (Finset.mem_range.mp hj).le d))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hx
    exact hx.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ (he _).le))
  rw [fraction, div_le_div_iff₀ hd' (mul_pos hd' (he d))]
  unfold budget at hsum
  nlinarith only [mul_le_mul_of_nonneg_left hsum hd'.le]

theorem contrast_le (h : Wave t l v) {q : Site3D S → ℝ} {n : ℕ}
    (hq : (Er q) n ≤ (Er p) n) :
    contrast t l v p q n ≤ 4 * (Er p) n := by
  have hp' : Continuous (cooled t l v p n) :=
    iterate_cont σ (divided_ct S t l) (seed_ct h.2.1 p) n
  have hq' : Continuous (cooled t l v q n) :=
    iterate_cont σ (divided_ct S t l) (seed_ct h.2.1 q) n
  have hh : contrast t l v p q n ≤ 2 * energy σ (cooled t l v p n) +
      2 * energy σ (cooled t l v q n) := by
    unfold contrast energy
    rw [← integral_const_mul, ← integral_const_mul]
    erw [← integral_add ((integrable_of_continuous_compact σ (hp'.pow 2)).const_mul 2)
      ((integrable_of_continuous_compact σ (hq'.pow 2)).const_mul 2)]
    apply integral_mono (integrable_of_continuous_compact σ ((hp'.sub hq').pow 2))
      (((integrable_of_continuous_compact σ (hp'.pow 2)).const_mul 2).add
        ((integrable_of_continuous_compact σ (hq'.pow 2)).const_mul 2))
    intro x
    simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply]
    nlinarith only [sq_nonneg (cooled t l v p n x + cooled t l v q n x)]
  change contrast t l v p q n ≤ 2 * (Er p) n + 2 * (Er q) n at hh
  linarith only [hh, hq]


/-- The base cooling d is independent of the width r. In particular the
physical window can pay its later half uniformly over volumes and spacings. -/
theorem physical_band (h : Wave t l v) (p : Site3D S → ℝ) (d r : ℕ) :
    (∑ j ∈ Finset.Ico r (r+r), ((j : ℝ)+1) * curvature (Er p) (d+j)) ≤
      (24089/62500) * (Er p) d := by
  have hw := divided_ct S t l
  have hu : Continuous (cooled t l v p d) := iterate_cont σ hw (seed_ct h.2.1 p) d
  have hb := second_band σ hw (divided_symm S t l) (schur_one h) hu r
  have he (j : ℕ) : series σ W (cooled t l v p d) j = (Er p) (d+j) := by
    unfold cooled series
    rw [Nat.add_comm d j, Function.iterate_add_apply]
  simp_rw [he] at hb
  have hf (k : ℕ) : (∑ j ∈ Finset.range k, ((j : ℝ)+1) * curvature (Er p) (d+j)) =
      (Er p) d - (Er p) (d+k) - (k : ℝ) * ((Er p) (d+k) - (Er p) (d+k+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, curvature]
      simp only [← Nat.add_assoc]
      ring
  rw [Finset.sum_Ico_eq_sub _ (by omega), hf, hf]
  simp only [Nat.cast_add, ← Nat.add_assoc, Nat.add_zero] at hb ⊢
  linarith only [hb]

theorem innovation_sum (h : Wave t l v) (p : Site3D S → ℝ) (d : ℕ) :
    (∑ j ∈ Finset.range d, ((d : ℝ) - 1 - j) *
      ground σ W v 0 (innovation t l v p (d+j))) =
      (d : ℝ) * (Er p) d - budget (Er p) d := by
  simp_rw [noise h]
  exact weighted_innovations (Er p) d


/-- Directly pay the signed spatial innovation Gram of the later half.
The weight convention is d - 1 - j with d = r+r and j = r+k. -/
theorem late_innovations (h : Wave t l v) (p : Site3D S → ℝ) {r : ℕ} (hr : 0 < r) :
    (∑ k ∈ Finset.range r, ((r : ℝ)-1-k) *
      ground σ W v 0 (innovation t l v p (r+r+(r+k)))) ≤
      (23/250) * ((r:ℝ)+r) * (Er p) (r+r) := by
  have hd := drops h p
  have hw := divided_ct S t l
  have hx : Antitone (fun j ↦ (Er p) (r+r+j)) := fun _ _ hj ↦ hd.1 (Nat.add_le_add_left hj _)
  have ht (j : ℕ) : (Er p) (r+r+(j+1)) ^ 2 ≤ (Er p) (r+r+j) * (Er p) (r+r+(j+2)) := by
    simp only [← Nat.add_assoc]
    exact energy_convex σ hw (divided_symm S t l) (seed_ct h.2.1 p) _
  have hh := last_difference (E := fun j ↦ (Er p) (r+r+j)) (fun _ ↦ energy_nonneg σ _) hx ht r
  simp only [Nat.add_zero, ← Nat.add_assoc] at hh
  have he (s : ℕ) : (∑ k ∈ Finset.range s, ((r : ℝ)-1-k)) =
      (s : ℝ) * (2*r-1-s) / 2 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  let a := (Er p) (r+r+r) - (Er p) (r+r+r+1)
  have hc : (∑ k ∈ Finset.range r, ((r : ℝ)-1-k) *
      ground σ W v 0 (innovation t l v p (r+r+(r+k)))) ≤
      (∑ k ∈ Finset.range r, ((r : ℝ)-1-k)) * a := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : (k : ℝ)+1 ≤ r := by exact_mod_cast Finset.mem_range.mp hk
    rw [noise h]
    exact mul_le_mul_of_nonneg_left (hd.2 (show r+r+r ≤ r+r+(r+k) by omega))
      (by linarith only [hk'])
  rw [he] at hc
  refine hc.trans ?_
  have ha : 0 ≤ a := sub_nonneg.mpr (hd.1 (Nat.le_succ _))
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  change (r : ℝ)*a ≤ (46/125) * (Er p) (r+r) at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh hr'.le, mul_nonneg hr'.le ha]

theorem strict_ceiling (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) (q : Site3D S → ℝ) (d : ℕ) :
    charge (mixed (Er p) (contrast t l v p q) d) d < (Er p) d := by
  have hr : 0 < remainder (Er p) d := add_pos_of_pos_of_nonneg (all_positive hs ht h hp _)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      ((drops h p).1 (show d+d ≤ d+d+1 by omega))))
  rw [mixed_charge]
  apply lt_of_le_of_lt (sub_le_self _ _) (sub_lt_self _ hr)
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (energy_nonneg σ _)) (sq_nonneg _)

/-- No uniform margin on this signed curvature sum is supplied. -/
theorem margin_to_window (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {q : Site3D S → ℝ} {d : ℕ} (hd : 0 < d)
    (hq : ∀ j < d, (Er q) (d + j + 1) ≤ (Er p) (d + j + 1)) {η : ℝ}
    (hc : charge (mixed (Er p) (contrast t l v p q) d) d ≤ (1 - η) * (Er p) d) :
    η / 6 ≤ fraction (Er p) d := by
  have hm := drops h p
  have ha := signed_saving (Er p) (contrast t l v p q) (fun _ ↦ energy_nonneg σ _)
    hm.1 hm.2 hd (fun j hj ↦ contrast_le h (hq j hj))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [fraction, div_le_div_iff₀ (by norm_num) (mul_pos hd' (all_positive hs ht h hp d))]
  unfold budget at ha
  nlinarith only [ha, mul_le_mul_of_nonneg_left hc hd'.le]

end Physical


section Local

open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.Peristrophe
open Aperanton.Psychrotes (linkMul)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
  (su2PauliRot su2PauliRot_inv su2PauliRot_zero)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (coordinate pauli_square)
open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D (char_pauli pauli_add)

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "Ω" => (Link4D N → G)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

def traceAt (p : P) (U : Ω) := χ (plaquetteHolonomy4D U p)

def slope (e : L) (p : P) (i : Fin 3) (U : Ω) :=
  traceAt p (linkMul e (su2PauliRot i (Real.pi / 2)) U)

omit [∀ i, NeZero (N i)] in
private theorem trace_ct (p : P) : Continuous (traceAt p) :=
  (continuous_charPlaq G su2FundRep).comp (continuous_plaquetteHolonomy4D G p)

omit [∀ i, NeZero (N i)] in
private theorem slope_ct (e : L) (p : P) (i : Fin 3) : Continuous (slope e p i) :=
  (trace_ct p).comp (continuous_linkMul_config e _)

variable {e : Link4D N} {p : Plaquette4D N}

theorem rotated_face (hN : ∀ i, 2 ≤ N i) (hp : p ∈ linkStaplePlaquettes N e)
    (U : Ω) :
    (∀ i a, traceAt p (linkMul e (su2PauliRot i a) U) =
      Real.cos a * traceAt p U + Real.sin a * slope e p i U) ∧
    (∑ i, slope e p i U ^ 2) = 4 - traceAt p U ^ 2 := by
  rcases plaquetteHolonomy4D_linkMul_shape hN e U hp with ⟨x,z,h,h'⟩ | ⟨x,z,h,h'⟩
  · have hr (i : Fin 3) (a : ℝ) :
        traceAt p (linkMul e (su2PauliRot i a) U) =
        Real.cos a * traceAt p U - Real.sin a * coordinate i (z*x) := by
      rw [traceAt,traceAt,h',← h,su2_charPlaq_cyclic,char_pauli,su2_charPlaq_comm x z]
    have hh (i : Fin 3) : slope e p i U = -coordinate i (z*x) := by
      simp [slope,hr]
    constructor
    · intro i a
      rw [hr,hh]
      ring
    · simp_rw [hh,neg_sq,pauli_square,traceAt,← h,su2_charPlaq_comm z x]
  · have hr (i : Fin 3) (a : ℝ) :
        traceAt p (linkMul e (su2PauliRot i a) U) =
        Real.cos a * traceAt p U + Real.sin a * coordinate i (z*x) := by
      rw [traceAt,traceAt,h',← h,su2_charPlaq_cyclic,su2PauliRot_inv,char_pauli,
        Real.cos_neg,Real.sin_neg,su2_charPlaq_comm x z]
      ring
    have hh (i : Fin 3) : slope e p i U = coordinate i (z*x) := by
      simp [slope,hr]
    constructor
    · intro i a
      rw [hr,hh]
    · simp_rw [hh,pauli_square,traceAt,← h,su2_charPlaq_comm z x]

private theorem axis_deriv (hN : ∀ i, 2 ≤ N i) (hp : p ∈ linkStaplePlaquettes N e)
    (U : Ω) (i : Fin 3) (a : ℝ) :
    HasDerivAt (fun s ↦ traceAt p (linkMul e (su2PauliRot i s) U))
      (slope e p i (linkMul e (su2PauliRot i a) U)) a ∧
    HasDerivAt (fun s ↦ slope e p i (linkMul e (su2PauliRot i s) U))
      (-traceAt p (linkMul e (su2PauliRot i a) U)) a := by
  have hr := (rotated_face hN hp U).1 i
  have hk (s : ℝ) : slope e p i (linkMul e (su2PauliRot i s) U) =
      -Real.sin s * traceAt p U + Real.cos s * slope e p i U := by
    rw [slope, linkMul_linkMul, pauli_add, hr, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  constructor
  · simp_rw [hk,hr]
    exact ((Real.hasDerivAt_cos a).mul_const _).add ((Real.hasDerivAt_sin a).mul_const _)
  · simp_rw [hk,hr]
    convert ((Real.hasDerivAt_sin a).neg.mul_const (traceAt p U)).add
      ((Real.hasDerivAt_cos a).mul_const (slope e p i U)) using 1
    ring

def multiplier (c : ℝ) := 1 + (3/10) * (2-c)

private def tangent (e : L) (p : P) (i : Fin 3) (U : Ω) :=
  -(traceAt p U) * multiplier (traceAt p U) - (3/10) * slope e p i U ^ 2

private def wardAxis (t : ℝ) (e : L) (p : P) (i : Fin 3) (H : Ω → ℝ) (U : Ω) :=
  tangent e p i U * H U + (slope e p i U * multiplier (traceAt p U) * H U) *
    (t * ∑ q ∈ linkStaplePlaquettes N e, slope e q i U)

private theorem axis_integral (hN : ∀ i, 2 ≤ N i) (hp : p ∈ linkStaplePlaquettes N e)
    (t : ℝ) (i : Fin 3) {H : Ω → ℝ} (hh : Continuous H)
    (hoff : ∀ a U, H (linkMul e a U) = H U) :
    ymExpect4D G χ t N (wardAxis t e p i H) = 0 := by
  let F := fun U ↦ slope e p i U * multiplier (traceAt p U) * H U
  let dF := fun U ↦ tangent e p i U * H U
  have hm : Continuous (fun U ↦ multiplier (traceAt p U)) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub (trace_ct p)))
  have hc : Continuous F := ((slope_ct e p i).mul hm).mul hh
  have hd : Continuous dF :=
    ((((trace_ct p).neg.mul hm).sub (continuous_const.mul ((slope_ct e p i).pow 2))).mul hh)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have hz (U : Ω) : linkMul e (su2PauliRot i 0) U = U := by
    rw [su2PauliRot_zero]
    funext x
    simp [linkMul]
  have hf (U : Ω) (a : ℝ) (_ : a ∈ Metric.ball (0:ℝ) 1) :
      ∃ b, HasDerivAt (fun s ↦ F (linkMul e (su2PauliRot i s) U)) b a ∧
        |b| ≤ B ∧ (a = 0 → b = dF U) := by
    let Z := linkMul e (su2PauliRot i a) U
    refine ⟨dF Z, ?_, by simpa [Real.norm_eq_abs] using hB Z (Set.mem_univ _),
      fun ha ↦ by simp [Z,ha,hz]⟩
    have ha := axis_deriv hN hp U i a
    have hm' : HasDerivAt (fun s ↦ multiplier (traceAt p (linkMul e (su2PauliRot i s) U)))
        ((3/10) * (-slope e p i Z)) a :=
      (((ha.1.const_sub 2).const_mul (3/10:ℝ)).const_add 1)
    simp only [F, hoff, dF, tangent]
    rw [show H Z = H U from hoff _ _]
    convert (ha.2.mul hm').mul_const (H U) using 1
    dsimp [Z]
    ring
  have hs (U : Ω) (q : P) (hq : q ∈ linkStaplePlaquettes N e) (a : ℝ)
      (_ : a ∈ Metric.ball (0:ℝ) 1) :
      ∃ b, HasDerivAt (fun s ↦ χ (plaquetteHolonomy4D (linkMul e (su2PauliRot i s) U) q)) b a ∧
        |b| ≤ 2 ∧ (a = 0 → b = slope e q i U) :=
    ⟨_, (axis_deriv hN hq U i a).1, su2_abs_charPlaq_le_two _, fun ha ↦ by rw [ha,hz]⟩
  have hs' := continuous_charPlaq G su2FundRep
  exact ymExpect4D_linkMul_schwingerDyson_infinitesimal G (N := N) hs' t e
    (su2PauliRot i) (su2PauliRot_zero i) hc hd (fun q ↦ slope e q i)
    (fun q _ ↦ slope_ct e q i) one_pos hf hs
    (fun a ↦ (continuous_wilsonBoltzmann4D G hs' t).mul
      ((hc.comp (continuous_linkMul_config e (su2PauliRot i a))).mul
        (Real.continuous_exp.comp (continuous_linkMulDeltaAction_config hs' t e _))))

/-- The angular pairing includes all incident faces, including the tested face. -/
def starGram (e : L) (p : P) (U : Ω) :=
  ∑ i, slope e p i U * ∑ q ∈ linkStaplePlaquettes N e, slope e q i U

/-- A signed test independent of the varied bond. The trace deficit occurs
quadratically in the contact. The coefficient of its first power vanishes. -/
theorem quartic_contact (hN : ∀ i, 2 ≤ N i) (hp : p ∈ linkStaplePlaquettes N e)
    (t : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (hoff : ∀ a U, H (linkMul e a U) = H U) :
    ymExpect4D G χ t N (fun U ↦ H U *
      (t * multiplier (traceAt p U) * starGram e p U - 6 +
        (6/5) * (2-traceAt p U)^2)) = 0 := by
  have hm : Continuous (fun U ↦ multiplier (traceAt p U)) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub (trace_ct p)))
  have hc (i : Fin 3) (_ : i ∈ Finset.univ) : Continuous (wardAxis t e p i H) := by
    have ht : Continuous (tangent e p i) :=
      ((trace_ct p).neg.mul hm).sub (continuous_const.mul ((slope_ct e p i).pow 2))
    exact (ht.mul hh).add ((((slope_ct e p i).mul hm).mul hh).mul
      (continuous_const.mul (continuous_finsetSum _ fun q _ ↦ slope_ct e q i)))
  have he (U : Ω) : H U * (t * multiplier (traceAt p U) * starGram e p U - 6 +
      (6/5) * (2-traceAt p U)^2) = ∑ i, wardAxis t e p i H U := by
    have hs := (rotated_face hN hp U).2
    simp only [Fin.sum_univ_three] at hs
    simp only [Fin.sum_univ_three, starGram, wardAxis, tangent, multiplier]
    linarith only [congrArg (fun x : ℝ ↦ H U * x) hs]
  simp_rw [he]
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t Finset.univ
    (fun i ↦ wardAxis t e p i H) hc]
  exact Finset.sum_eq_zero fun i _ ↦ axis_integral hN hp t i hh hoff

end Local

end Aperanton.WilsonSquareWindow
