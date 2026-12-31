import Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D

/-!
# Signed reflected Wilson rows and arbitrary selections of steps

A row of width w has scale 128w.  The source power window below is a restriction
on the actual lattice, and the two rows in a step use one coupling and one torus.
The allowance for arbitrary masks is stated with its dependence on the selected
errors.  No assertion of summability outside the source window is made.
-/

namespace Aperanton.SignedWilsonRowsAndMasks4D

open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax infNorm_ax normSq_ax)
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open scoped Real

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

inductive Channel
  | pseudo
  | stress

def coeff : Channel → ℝ
  | .pseudo => 1 / (4 * π ^ 4)
  | .stress => 3 / (8 * π ^ 4)

theorem coeff_pos (o : Channel) : 0 < coeff o := by
  cases o <;> unfold coeff <;> positivity

variable {N : ℕ} [NeZero N]

def mark (o : Channel) (z : Site4D (cube4 N)) : (Link4D (cube4 N) → G₂) → ℝ :=
  match o with
  | .pseudo => plaqDualPseudoscalarField χ z
  | .stress => plaqStressTensorField χ 0 1 z

/-- Negative of the ordinary Wilson pair with the common ultraviolet scaling. -/
def signal (o : Channel) (β : ℝ) (z : Site4D (cube4 N)) (x : SiteZ4) : ℝ :=
  -(β ^ 2 * ymExpect4D G₂ χ β (cube4 N) (fun U ↦ mark o z U * mark o (atSite z x) U))

theorem signal_eq (o : Channel) (β : ℝ) (z : Site4D (cube4 N)) (x : SiteZ4) :
    signal o β z x = -(β ^ 2 * wCov χ β (cube4 N) (mark o z) (mark o (atSite z x))) := by
  have h : ymExpect4D G₂ χ β (cube4 N) (mark o z) = 0 := by
    cases o with
    | pseudo => exact ymExpect4D_pseudoscalar_eq_zero su2GaugeCarrier β N z
    | stress => exact ymExpect4D_stress_eq_zero su2GaugeCarrier β N z 0 1
  unfold signal wCov
  rw [h, zero_mul, sub_zero]

def late (o : Channel) (β : ℝ) (z : Site4D (cube4 N)) (w : ℕ) : ℝ :=
  (∑ k ∈ Finset.range w, signal o β z (ax (↑(264 * w + 2 * k + 1 : ℕ)))) / w

/-- A single threshold works at all axial gaps in the indicated source window. -/
theorem axial (o : Channel) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → T ≤ t →
      16*t^36 ≤ M → (t : ℝ)^300 ≤ β → ∀ z : Site4D (cube4 M), ∀ r : ℕ,
      0 < r → t ≤ r → r + 1 ≤ 8*t →
      |(r : ℝ)^8 * signal o β z (ax r) - coeff o| ≤ ε * coeff o := by
  have he := mul_pos hε (coeff_pos o)
  obtain ⟨T,hT⟩ := su2_pseudoscalar_pair_law he
  obtain ⟨R,hR⟩ := su2_offdiag_pair_law he
  refine ⟨max T R, ?_⟩
  intro M m t _ β hM hm ht hs hb z r hr h₁ h₂
  have ha : t ≤ infNormZ4 (ax r) := by simpa [infNorm_ax] using h₁
  have hu : infNormZ4 (ax r) + 1 ≤ 8*t := by simpa [infNorm_ax] using h₂
  rw [signal_eq, ← abs_neg]
  cases o with
  | pseudo =>
    have h := hT hM hm (le_trans (le_max_left _ _) ht) hs hb z ha hu
    rw [normSq_ax, Int.cast_natCast, ← pow_mul] at h
    unfold mark coeff
    convert h using 2
    · ring
    · rfl
  | stress =>
    have hn : (r : ℤ) ≠ 0 := by omega
    have h := hR hM hm (le_trans (le_max_right _ _) ht) hs hb z ha hu
    rw [offLimit_ax hn, normSq_ax, Int.cast_natCast, ← pow_mul] at h
    unfold mark coeff
    convert h using 2
    · ring
    · rfl

theorem split_range (f : ℕ → ℝ) (w : ℕ) :
    ∑ k ∈ Finset.range (2*w), f k =
    ∑ k ∈ Finset.range w, (f (2*k) + f (2*k+1)) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- Convexity at the two *odd* gaps.  The midpoint itself is even. -/
theorem odd_gaps {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z)
    (h : x * y ≤ z ^ 2) : 2 / z ^ 8 ≤ 1 / x ^ 8 + 1 / y ^ 8 := by
  have hp := pow_le_pow_left₀ (mul_pos hx hy).le h 4
  rw [mul_pow, ← pow_mul] at hp
  have h₁ : 2 / z^8 ≤ 2 / (x^4*y^4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
  refine h₁.trans ?_
  have H : 2 * (x^4*y^4) ≤ x^8 + y^8 := by nlinarith only [sq_nonneg (x^4-y^4)]
  rw [div_add_div _ _ (by positivity : x^8 ≠ 0) (by positivity : y^8 ≠ 0)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right H (show 0 ≤ x^4*y^4 by positivity) using 1 <;> ring

set_option maxHeartbeats 1000000 in
-- Clear three eighth powers and compare both extrema of the error interval.
theorem one_cell {a b c t x y k ε : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y ≤ (2 * t) ^ 2) (hk : 0 < k) (he : 0 ≤ ε) (he' : ε < 1)
    (ha : |t ^ 8 * a - k| ≤ ε * k) (hb : |x ^ 8 * b - k| ≤ ε * k) (hc : |y ^ 8 * c - k| ≤ ε * k) :
    0 < a ∧ 2 * (1-ε)*a ≤ 256 * (1+ε)*(b+c) := by
  have hp : 0 < (1-ε)*k := mul_pos (by linarith) hk
  have hlo : (1-ε)*k ≤ t^8*a := by linarith [(abs_le.mp ha).1]
  have hu : t^8*a ≤ (1+ε)*k := by linarith [(abs_le.mp ha).2]
  have h₁ : (1-ε)*k * (1/x^8) ≤ b := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith [(abs_le.mp hb).1]
  have h₂ : (1-ε)*k * (1/y^8) ≤ c := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith [(abs_le.mp hc).1]
  have h₃ := mul_le_mul_of_nonneg_left (odd_gaps hx hy (by positivity) hxy) hp.le
  rw [mul_add, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h₃
  have h₄ : 2*((1-ε)*k) ≤ 256*t^8*(b+c) := by
    have h₅ := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
      (show 0 ≤ (2*t)^8 by positivity)
    linarith only [h₃,h₅]
  refine ⟨pos_of_mul_pos_right (hp.trans_le hlo) (by positivity), ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < t^8 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he'.le),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1+ε by positivity)]

def oddRow (F : SiteZ4 → ℝ) (w : ℕ) :=
  (∑ k ∈ Finset.range w, F (ax (↑(264 * w + 2 * k + 1 : ℕ)))) / w

set_option maxHeartbeats 1000000 in
-- Normalize the three integer gap formulas under real coercion.
theorem retain_of {ε c : ℝ} (he : 0 < ε) (he' : ε < 1) (hc₀ : 0 < c)
    {w : ℕ} (hw : 0 < w) (F : SiteZ4 → ℝ)
    (h : ∀ r : ℕ, 0 < r → 128*w ≤ r → r + 1 ≤ 8*(128*w) →
      |(r : ℝ)^8 * F (ax r) - c| ≤ ε * c) :
    0 < oddRow F w ∧ (1-ε) * oddRow F w ≤ 256 * (1+ε) * oddRow F (2*w) := by
  let f (a k : ℕ) := F (ax (↑(264*a + 2*k + 1 : ℕ)))
  have hc (k : ℕ) (hk : k ∈ Finset.range w) :
      0 < f w k ∧ 2*(1-ε)*f w k ≤ 256*(1+ε)*(f (2*w) (2*k)+f (2*w) (2*k+1)) := by
    have hk' := Finset.mem_range.mp hk
    refine one_cell (t := ((264*w+2*k+1 : ℕ) : ℝ))
      (x := ((264*(2*w)+2*(2*k)+1 : ℕ) : ℝ))
      (y := ((264*(2*w)+2*(2*k+1)+1 : ℕ) : ℝ))
      (by positivity) (by positivity) (by positivity) ?_ hc₀ he.le he' ?_ ?_ ?_
    · push_cast
      linarith
    all_goals exact h _ (by omega) (by omega) (by omega)
  have hh := Finset.sum_le_sum (s := Finset.range w) (fun k hk ↦ (hc k hk).2)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← split_range] at hh
  change 0 < (∑ k ∈ Finset.range w, f w k) / (w : ℝ) ∧
    (1-ε) * ((∑ k ∈ Finset.range w, f w k) / (w : ℝ)) ≤
      256 * (1+ε) * ((∑ k ∈ Finset.range (2*w), f (2*w) k) / ((2*w : ℕ) : ℝ))
  constructor
  · exact div_pos (Finset.sum_pos (fun k hk ↦ (hc k hk).1)
      ⟨0, Finset.mem_range.mpr hw⟩) (by positivity)
  · rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) w)]

/-- Row retention on the original torus. No independent time sampling is used. -/
theorem late_retained (o : Channel) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ T : ℕ, ∀ {M m w : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 0 < w →
      T ≤ 128*w → 16*(128*w)^36 ≤ M → ((128*w : ℕ) : ℝ)^300 ≤ β →
      ∀ z : Site4D (cube4 M), 0 < late o β z w ∧
        (1-ε) * late o β z w ≤ 256 * (1+ε) * late o β z (2*w) := by
  obtain ⟨T,hT⟩ := axial o he
  refine ⟨T, ?_⟩
  intro M m w _ β hM hm hw ht hs hb z
  exact retain_of he he' (coeff_pos o) hw (signal o β z) (hT hM hm ht hs hb z)

/-- Drift on a fixed physical refinement.  The stress row is already scaled by β². -/
def drift (o : Channel) (βs : ℕ → ℝ) (m i : ℕ) : ℝ :=
  match o with
  | .pseudo => (βs (m-i-1) / βs (m-i)) ^ 2
  | .stress => 1

def ratio (u g : ℕ → ℝ) (i : ℕ) := 256 * g i * u (i+1) / u i

theorem ratio_lower {u g : ℕ → ℝ} {i : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (hu : 0 < u i) (hg : 0 ≤ g i)
    (hb : (1 - ε) * u i ≤ 256 * (1 + ε) * u (i + 1)) :
    g i * (1-ε) / (1+ε) ≤ ratio u g i := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) hu]
  linarith only [mul_le_mul_of_nonneg_left hb hg]

/-- A bound for any mask, with a separate lower bound for each retention.
The signed rows are compared before a positive part is taken. -/
theorem masked {u g e : ℕ → ℝ} (A : Finset ℕ)
    (hu : ∀ i ∈ A, 0 < u i) (hg : ∀ i ∈ A, 0 ≤ g i)
    (he : ∀ i ∈ A, 0 ≤ e i)
    (hb : ∀ i ∈ A, (1 - e i) * u i ≤ 256 * (1 + e i) * u (i + 1))
    (hc : ∀ i ∈ A, 1 / 2 ≤ g i * (1 - e i) / (1 + e i)) :
    (∀ i ∈ A, 1/2 ≤ ratio u g i) ∧
    (∏ i ∈ A, u i) ≤
      (∏ i ∈ A, ((1+e i) / (g i * (1-e i)))) * ∏ i ∈ A, (256 * g i * u (i+1)) := by
  have h (i : ℕ) (hi : i ∈ A) := ratio_lower (he i hi) (hu i hi) (hg i hi) (hb i hi)
  refine ⟨fun i hi ↦ (hc i hi).trans (h i hi), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi ↦ (hu i hi).le) ?_
  intro i hi
  have hp : 0 < g i * (1-e i) / (1+e i) := lt_of_lt_of_le (by norm_num) (hc i hi)
  rw [← inv_div, le_inv_mul_iff₀ hp]
  exact (le_div_iff₀ (hu i hi)).mp (h i hi)

/-- Exact cost of the worst subset.  The extremal mask is exhibited. -/
theorem worst_mask (s : Finset ℕ) (b : ℕ → ℝ) :
    (∀ A ⊆ s, ∑ i ∈ A, b i ≤ ∑ i ∈ s, max (b i) 0) ∧
    ∑ i ∈ s.filter (fun i ↦ 0 < b i), b i = ∑ i ∈ s, max (b i) 0 := by
  constructor
  · intro A hA
    exact (Finset.sum_le_sum (s := A) (fun i _ ↦ le_max_left (b i) 0)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hA (fun i _ _ ↦ le_max_right _ _))
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    split
    · exact (max_eq_left (by linarith : 0 ≤ b i)).symm
    · exact (max_eq_right (by linarith : b i ≤ 0)).symm

/-- One torus for every entry of a comparison. The width w is h/128. -/
def rows (o : Channel) (βs : ℕ → ℝ) (m w : ℕ) (z : Site4D (cube4 N)) (i : ℕ) :=
  late o (βs m) z (2^i*w)

/-- The source powers hold at each *selected* old scale. The product keeps
the individual drift factors even across holes in the mask. -/
theorem physical_mask (o : Channel) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ T : ℕ, ∀ {M l m j w : ℕ} [NeZero M] (βs : ℕ → ℝ) (z : Site4D (cube4 M))
      (A : Finset ℕ), M = 2*l → 2 ≤ l → 0 < w → A ⊆ Finset.range (m-j) →
      (∀ i ∈ A, T ≤ 128*(2^i*w) ∧ 16*(128*(2^i*w))^36 ≤ M ∧
        ((128*(2^i*w) : ℕ) : ℝ)^300 ≤ βs m) →
      (∀ i ∈ A, 1/2 ≤ drift o βs m i * (1-ε) / (1+ε)) →
      (∀ i ∈ A, 1/2 ≤ ratio (rows o βs m w z) (drift o βs m) i) ∧
      (∏ i ∈ A, rows o βs m w z i) ≤
        (∏ i ∈ A, ((1+ε)/(drift o βs m i * (1-ε)))) *
        ∏ i ∈ A, (256 * drift o βs m i * rows o βs m w z (i+1)) := by
  obtain ⟨T,hT⟩ := late_retained o he he'
  refine ⟨T, ?_⟩
  intro M l m j w _ βs z A hM hl hw _ hpow hc
  have h (i : ℕ) (hi : i ∈ A) :=
    hT hM hl (by positivity : 0 < 2^i*w) (hpow i hi).1 (hpow i hi).2.1 (hpow i hi).2.2 z
  refine masked (u := rows o βs m w z) (g := drift o βs m) (e := fun _ ↦ ε) A
    (fun i hi ↦ (h i hi).1) ?_ (fun _ _ ↦ he.le) ?_ hc
  · intro i _
    cases o <;> simp only [drift] <;> positivity
  · intro i hi
    unfold rows
    rw [pow_succ', mul_assoc 2]
    exact (h i hi).2

end
end Aperanton.SignedWilsonRowsAndMasks4D
