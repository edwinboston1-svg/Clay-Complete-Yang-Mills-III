import Aperanton.TheReflectedWilsonSquareAtOnePhysicalUnit4D
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A finite Wilson prediction window by completing squares

Every continuous trial is tested against the quarter-shifted, vacuum-centered
square. The estimate uses the exact one-step Gram loss on the trial and has
no large-clock restriction. The proof keeps the signed cross term up to the
last square. No uniform overlap or small physical loss is assumed to exist.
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

section Quadratic

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  {w : Y → Y → ℝ}

def pairedValue (u y : Y → ℝ) := ∫ x, u x * y x ∂μ

def trialCost (w : Y → Y → ℝ) (y : Y → ℝ) (d : ℕ) :=
  (d : ℝ) * energy μ y + (d : ℝ) * (d - 1 : ℝ) *
    (energy μ y - energy μ (evolve μ w y))

def samples (w : Y → Y → ℝ) (u : Y → ℝ) (d : ℕ) :=
  ∑ j ∈ Finset.range d, series μ w u j

omit [SecondCountableTopology Y] in
private theorem split_energy {u y : Y → ℝ} (hu : Continuous u) (hy : Continuous y) (a : ℝ) :
    energy μ (fun x ↦ u x - a * y x) =
      energy μ u - 2*a*pairedValue μ u y + a^2 * energy μ y := by
  have h (x : Y) : (u x - a * y x)^2 = (u x)^2 - 2*a*(u x * y x) + a^2*(y x)^2 := by
    ring
  have hi := integrable_of_continuous_compact μ (hu.pow 2)
  have hj := integrable_of_continuous_compact μ (hu.mul hy)
  have hk := integrable_of_continuous_compact μ (hy.pow 2)
  unfold energy pairedValue
  simp_rw [h]
  erw [integral_add (hi.sub (hj.const_mul (2*a))) (hk.const_mul (a^2))]
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  erw [integral_sub hi (hj.const_mul (2*a))]
  simp only [Pi.pow_apply, Pi.mul_apply, integral_const_mul]

private theorem completed_step (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x) {u y : Y → ℝ} (hu : Continuous u) (hy : Continuous y)
    (d : ℕ) :
    energy μ u + trialCost μ w y (d+1) - trialCost μ w (evolve μ w y) d -
      2*((d : ℝ)+1)*pairedValue μ u y + 2*(d : ℝ)*pairedValue μ (evolve μ w u) (evolve μ w y) =
    energy μ (fun x ↦ (u x - ((d : ℝ)+1)*y x) - (-(d : ℝ))*evolve μ w (evolve μ w y) x) +
      (d : ℝ) * (energy μ (evolve μ w y) - energy μ (evolve μ w (evolve μ w y))) := by
  have hz := evolve_cont μ hw hy
  have ht := evolve_cont μ hw hz
  have hh : pairedValue μ (fun x ↦ u x - ((d : ℝ)+1)*y x) (evolve μ w (evolve μ w y)) =
      pairedValue μ (evolve μ w u) (evolve μ w y) - ((d : ℝ)+1) * energy μ (evolve μ w y) := by
    unfold pairedValue energy
    simp_rw [sub_mul, mul_assoc, sq]
    erw [integral_sub (integrable_of_continuous_compact μ (hu.mul ht))
      ((integrable_of_continuous_compact μ (hy.mul ht)).const_mul ((d : ℝ)+1))]
    simp only [Pi.mul_apply, integral_const_mul]
    rw [symmetry μ hw hs hu hz, symmetry μ hw hs hy hz]
  have hc : Continuous (fun x ↦ u x - ((d : ℝ)+1)*y x) := hu.sub (continuous_const.mul hy)
  rw [split_energy μ hc ht, hh, split_energy μ hu hy]
  unfold trialCost
  push_cast
  ring

theorem completion (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x)
    (hc : ∀ a, Continuous a → energy μ (evolve μ w a) ≤ energy μ a)
    {u y : Y → ℝ} (hu : Continuous u) (hy : Continuous y) (d : ℕ) :
    2*(d : ℝ)*pairedValue μ u y ≤ samples μ w u d + trialCost μ w y d := by
  induction d generalizing u y with
  | zero => simp [samples, trialCost]
  | succ d ih =>
    have h := completed_step μ hw hs hu hy d
    have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (sub_nonneg.mpr (hc _ (evolve_cont μ hw hy)))
    have hp := ih (evolve_cont μ hw hu) (evolve_cont μ hw hy)
    have he : samples μ w u (d+1) = samples μ w (evolve μ w u) d + energy μ u := by
      simp only [samples, series, Finset.sum_range_succ', Function.iterate_succ_apply,
        Function.iterate_zero_apply]
    rw [he, Nat.cast_succ]
    have hh := (add_nonneg (energy_nonneg μ _) hb).trans_eq h.symm
    linarith only [hh, hp]

omit [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  [IsProbabilityMeasure μ] in
private theorem scale_series (w : Y → Y → ℝ) (u : Y → ℝ) (a : ℝ) (j : ℕ) :
    series μ w (fun x ↦ a * u x) j = a^2 * series μ w u j := by
  have he (i : ℕ) (x : Y) :
      (evolve μ w)^[i] (fun z ↦ a * u z) x = a * (evolve μ w)^[i] u x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ i u]
      change (∫ z, w x z * (evolve μ w)^[i] (fun y ↦ a * u y) z ∂μ) =
        a * (∫ z, w x z * (evolve μ w)^[i] u z ∂μ)
      simp_rw [ih, mul_left_comm (w x _) a, integral_const_mul]
  unfold series energy
  simp_rw [he, mul_pow, integral_const_mul]

/-- Homogeneous form, including trials orthogonal to the input. -/
theorem overlap_bound (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x)
    (hc : ∀ a, Continuous a → energy μ (evolve μ w a) ≤ energy μ a)
    {u y : Y → ℝ} (hu : Continuous u) (hy : Continuous y) {d : ℕ}
    (hp : 0 < samples μ w u d) :
    ((d : ℝ) * pairedValue μ u y)^2 ≤ samples μ w u d * trialCost μ w y d := by
  let a := (d : ℝ) * pairedValue μ u y / samples μ w u d
  have he : samples μ w (fun x ↦ a * u x) d = a^2 * samples μ w u d := by
    simp only [samples, scale_series, Finset.mul_sum]
  have ha : pairedValue μ (fun x ↦ a * u x) y = a * pairedValue μ u y := by
    simp only [pairedValue, mul_assoc, integral_const_mul]
  have h := completion μ hw hs hc (u := fun x ↦ a * u x) (continuous_const.mul hu) hy d
  rw [he, ha] at h
  have hb : a * samples μ w u d = (d : ℝ) * pairedValue μ u y := div_mul_cancel₀ _ hp.ne'
  rw [← hb]
  have he' : a^2 * samples μ w u d ≤ trialCost μ w y d := by
    linarith only [h, congrArg (fun x : ℝ ↦ a*x) hb]
  nlinarith only [mul_le_mul_of_nonneg_left he' hp.le]

end Quadratic


section Band

/-- A late *difference* has a uniform numerical price even for arbitrarily
small earlier energy, with no lower bound on the ratios. -/
theorem last_difference {E : ℕ → ℝ} (hn : ∀ j, 0 ≤ E j) (hm : Antitone E)
    (hc : ∀ j, E (j + 1) ^ 2 ≤ E j * E (j + 2)) (r : ℕ) :
    (r : ℝ) * (E r - E (r+1)) ≤ (46/125) * E 0 := by
  rcases (hn r).eq_or_lt with he | he
  · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (hn (r+1))
    rw [← he]
    linarith only [h, hn 0]
  let q := E (r+1) / E r
  have hq : 0 ≤ q := div_nonneg (hn _) he.le
  have hq' : q ≤ 1 := (div_le_one he).mpr (hm (Nat.le_succ r))
  have hqr : q * E r = E (r+1) := div_mul_cancel₀ _ he.ne'
  have hs (j : ℕ) (hj : j ≤ r) : E (j+1) ≤ q * E j := by
    induction hj using Nat.decreasingInduction with
    | self => exact hqr.ge
    | of_succ j hj ih =>
      have hh := (hc j).trans (mul_le_mul_of_nonneg_left ih (hn j))
      by_contra! hx
      have hh' := mul_lt_mul_of_pos_right hx
        ((mul_nonneg hq (hn j)).trans_lt hx)
      nlinarith only [hh,hh']
  have hu (j : ℕ) (hj : j ≤ r) : E j ≤ q ^ j * E 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (hs j (by omega)).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hq)
  let x := (r : ℝ)*(1-q)
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq')
  have hp : q ^ r ≤ Real.exp (-x) := by
    rw [show -x = (r : ℝ)*(q-1) by unfold x; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq (by linarith only [Real.add_one_le_exp (q-1)]) r
  have hz : x * Real.exp (-x) ≤ 46/125 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    have h := mul_le_mul_of_nonneg_right (show x ≤ Real.exp (x-1) by
      linarith only [Real.add_one_le_exp (x-1)]) (Real.exp_pos 1).le
    rw [← Real.exp_add, sub_add_cancel] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le hx, hx]
  calc
    _ = x * E r := by unfold x; rw [← hqr]; ring
    _ ≤ x * (q ^ r * E 0) := mul_le_mul_of_nonneg_left (hu r le_rfl) hx
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp hx).trans hz) (hn 0)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  {w : Y → Y → ℝ}

private theorem mid_pair (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x) {u y : Y → ℝ} (hu : Continuous u) (hy : Continuous y)
    (r : ℕ) : pairedValue μ u ((evolve μ w)^[r] y) =
      pairedValue μ ((evolve μ w)^[r] u) y := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply' _ r y, Function.iterate_succ_apply _ r u]
    exact (symmetry μ hw hs hu (iterate_cont μ hw hy r)).trans
      (ih (evolve_cont μ hw hu))

private theorem pair_series (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x) {u : Y → ℝ} (hu : Continuous u) (a : ℝ) (j r : ℕ) :
    series μ w (fun x ↦ (evolve μ w)^[r+r] u x - a * u x) j =
      series μ w u (j+r+r) - 2*a*series μ w u (j+r) + a^2*series μ w u j := by
  let T := evolve μ w
  have hf := iterate_cont μ hw hu
  have hlin (k : ℕ) : T^[k] (fun x ↦ T^[r+r] u x - a * u x) =
      fun x ↦ T^[k+r+r] u x - a * T^[k] u x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, show k+1+r+r = k+r+r+1 by omega,
        Function.iterate_succ_apply' T (k+r+r), Function.iterate_succ_apply' T k]
      funext x
      have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
      unfold T evolve
      simp_rw [mul_sub, mul_left_comm (w x _) a]
      erw [integral_sub (integrable_of_continuous_compact μ (hx.mul (hf (k+r+r))))
        ((integrable_of_continuous_compact μ (hx.mul (hf k))).const_mul a)]
      simp only [Pi.mul_apply, integral_const_mul]
      rfl
  have he : pairedValue μ (T^[j+r+r] u) (T^[j] u) = energy μ (T^[j+r] u) := by
    rw [show T^[j+r+r] u = T^[r] (T^[j+r] u) by rw [← Function.iterate_add_apply,
      show r+(j+r) = j+r+r by omega]]
    change pairedValue μ ((evolve μ w)^[r] ((evolve μ w)^[j+r] u)) ((evolve μ w)^[j] u) = _
    rw [← mid_pair μ hw hs (hf (j+r)) (hf j), ← Function.iterate_add_apply, Nat.add_comm r j]
    simp only [pairedValue, energy, sq, T]
  change energy μ (T^[j] (fun x ↦ T^[r+r] u x - a * u x)) = _
  rw [hlin, split_energy μ (hf (j+r+r)) (hf j), he]
  rfl

/-- Price the entire block r through 2r-1. Keeping the two polarized
energies avoids an estimate on each spatial link or on each lag separately. -/
theorem second_band (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x)
    (hc : ∀ a, Continuous a → energy μ (evolve μ w a) ≤ energy μ a)
    {u : Y → ℝ} (hu : Continuous u) (r : ℕ) :
    series μ w u r - series μ w u (r+r) +
      (r : ℝ) * (series μ w u r - series μ w u (r+1)) -
      2*(r : ℝ) * (series μ w u (r+r) - series μ w u (r+r+1)) ≤
      (24089/62500) * series μ w u 0 := by
  let z (a : ℝ) := fun x ↦ (evolve μ w)^[r+r] u x - a * u x
  have hz (a : ℝ) : Continuous (z a) :=
    (iterate_cont μ hw hu _).sub (continuous_const.mul hu)
  have hm (a : ℝ) : Antitone (series μ w (z a)) := by
    apply antitone_nat_of_succ_le
    intro n
    unfold series
    rw [Function.iterate_succ_apply']
    exact hc _ (iterate_cont μ hw (hz a) n)
  have h₁ := last_difference (E := series μ w (z (217/250)))
    (fun _ ↦ energy_nonneg μ _) (hm (217/250))
    (energy_convex μ hw hs (hz _)) r
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
    (sub_nonneg.mpr (hm (33/250) (Nat.le_succ r)))
  have h₃ : 0 ≤ series μ w (z (33/250)) 0 := energy_nonneg μ _
  unfold z at h₁ h₂ h₃
  simp only [pair_series μ hw hs hu, zero_add,
    show r+1+r = r+r+1 by omega, show r+r+1+r = r+r+r+1 by omega] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end Band

section Physical

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
local notation "X" => (Link3D S → SU2Group)
local notation "σ" => sliceHaar3D SU2Group S
variable {t l : ℝ} {v : (Link3D S → SU2Group) → ℝ} {p : Site3D S → ℝ}

def fraction (E : ℕ → ℝ) (d : ℕ) :=
  (∑ j ∈ Finset.range d, E (d+j)) / ((d : ℝ)*E d)

def cooled (t l : ℝ) (v : X → ℝ) (p : Site3D S → ℝ) (d : ℕ) :=
  (evolve σ (divided S t l))^[d] (seed v p)

theorem sampled (t l : ℝ) (v : X → ℝ) (p : Site3D S → ℝ) (d : ℕ) :
    samples σ (divided S t l) (cooled t l v p d) d =
      ∑ j ∈ Finset.range d, (series σ (divided S t l) (seed v p)) (d+j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold cooled series
  rw [Nat.add_comm d j, Function.iterate_add_apply]

/-- The trial need not lie in a spectral subspace. Overlap is squared
relative to the actual quarter reflection, with the trial normalized. -/
theorem physical_trial (hs : ∀ j, 2 ≤ S j) (ht : 32956 / 100000 ≤ t)
    (h : Wave t l v) (hp : ∑ z, p z ≠ 0) {d : ℕ} (hd : 0 < d)
    {y : X → ℝ} (hy : Continuous y) (hn : energy σ y = 1)
    {C b : ℝ} (hb : b ^ 2 * (series σ (divided S t l) (seed v p)) d ≤
      pairedValue σ (cooled t l v p d) y ^ 2)
    (hc : (d : ℝ) * (1 - energy σ (evolve σ (divided S t l) y)) ≤ C) :
    b^2 / (1+C) ≤ fraction (series σ (divided S t l) (seed v p)) d := by
  have he := all_positive hs ht h hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < samples σ (divided S t l) (cooled t l v p d) d := by
    rw [sampled]
    exact Finset.sum_pos (fun j _ ↦ he _) ⟨0, Finset.mem_range.mpr hd⟩
  have hc' := schur_one h y hy
  rw [hn] at hc'
  have hc0 := (mul_nonneg hd'.le (sub_nonneg.mpr hc')).trans hc
  have hu := iterate_cont σ (divided_ct S t l) (seed_ct h.2.1 p) d
  have hu' : Continuous (cooled t l v p d) := hu
  have hh := overlap_bound σ (divided_ct S t l) (divided_symm S t l)
    (schur_one h) hu' hy ha
  have hk : trialCost σ (divided S t l) y d ≤ (d : ℝ) * (1+C) := by
    rw [trialCost, hn]
    nlinarith only [mul_le_mul_of_nonneg_left hc hd'.le,
      mul_nonneg hd'.le (sub_nonneg.mpr hc')]
  have hm := hh.trans (mul_le_mul_of_nonneg_left hk ha.le)
  rw [sampled, mul_pow] at hm
  rw [fraction, div_le_div_iff₀ (by positivity) (mul_pos hd' (he d))]
  apply le_of_mul_le_mul_left _ hd'
  nlinarith only [hm, mul_le_mul_of_nonneg_left hb (sq_nonneg (d : ℝ))]

end Physical

end Aperanton.WilsonSquareWindow
