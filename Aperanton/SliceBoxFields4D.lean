/-
  Aperanton/SliceBoxFields4D.lean -- lane B1, statements 2 to 6, AND THEIR LIFT TO THE INFINITE-
  VOLUME DATUM `SliceVolumeDatum4D.volDatum`:
  THE BOX FIELDS OF THE TIME-SLICE DATA, REAL SPACE TRANSLATIONS, THE OBSTRUCTION CONTROL,
  UNITARY SPACE TRANSLATIONS ON THE OS HILBERT SPACE, BOUNDED SLAB OPERATORS AND MULTI-VARIABLE
  SPACETIME FUNCTIONS, AND SU(2) ALONG THE LAST COLD SCHEDULE.

  Serves: `DOCS/III-SLICE-BOX-FIELDS-4D-THE-BOX-FIELDS-AND-SPACE-TRANSLATIONS.md`.

  What is proved here, for every compact gauge carrier `C`, every schedule `β`, every base side
  `M ≠ 0`, and every `a_UV > 0` (simultaneously on the finite-torus datum `sliceDatum C β M ha`
  and on the infinite-volume datum `volDatum C β M ha`):
    1. `LocalSliceFamily`, `constLocalFamily`, `spatialPlaqFamily`, `BoxSym`, `BoxObs`,
       `toSliceSym`, `toVolSym`, `toObs`, `boxAlg`, `toVObs` (statement 2): base-side-independent
       box fields integrated with the Riemann weight `a_m^3`, mapped into `Obs G M` at every base
       side `M` and compatibly into `VObs G M` (`vproj r ∘ toVObs = toObs (2^r * M)`).
    2. THE OBSTRUCTION CONTROL (`rectBox_same_sliceSym`, `rectBox_shifted_ne`,
       `no_obs_map_shifts_boxes`): two box symbols (`[0, a_UV] × [0, 2 a_UV] × [0, a_UV]` and
       `[0, 2 a_UV] × [0, a_UV] × [0, a_UV]` with the constant local field `1`) have the EXACT SAME
       `SliceSym G M` at every base side `M`, while after shifting by `(a_UV / 2, 0, 0)` their
       images in `Obs G M` are distinct (`6 a_UV^3 ≠ 8 a_UV^3`). No map of `Obs G M` (or `boxAlg`)
       can translate every box; the real space translations live on `BoxObs G`.
    3. `boxSpaceTrans s` (`s : Fin 3 → ℝ`) (statement 3): group of algebra automorphisms of
       `BoxObs G` commuting with `boxTrans` and `boxRefl` and preserving `boxPos` and `boxSlab δ`;
       invariance `boxSliceEv_spaceTrans` and `boxVolEv_spaceTrans`; global Lipschitz continuity of
       `s ↦ ev (y * boxSpaceTrans s x)` and `t ↦ ev (y * boxTrans t x)` on both `boxSliceEv` and
       `boxVolEv`; spatial periodicity `2 M a_UV` on `toObs` at each finite `M` (`toObs_period`).
    4. `BoxCarrierDatum`, `boxSliceCarrier`, `boxVolCarrier`, `spaceOp` (statement 4): strongly
       continuous unitary representation `s ↦ spaceOp 𝔅 s` of `ℝ³` on `OSHilbert`, fixing the
       vacuum and commuting with `osSemigroup`, `osEvolve`, and `osRealTime`, together with full
       unitarity `osRealTime 0 = 1` of the real-time evolution.
    5. `slab_os_bound`, `slabOp`, `boxTwoPointTube`, `boxTwoPointWightman`, `boxMultiTube`,
       `boxMultiWightman` (statement 5): dyadic iterated OS reflection bound giving bounded slab
       operators `K_{z, δ} [y] = [z · τ_δ y]` on `OSHilbert` for every observable `z` supported in
       `[0, δ]`, spatial covariance of `slabOp`, and two-point and `m`-point spacetime functions
       holomorphic in the complex times, jointly continuous, space-time translation covariant,
       positive definite, equal to the continuum Wilson expectations at positive Euclidean times,
       and uniquely determined on the closed tube by their Euclidean values (`boxMultiTube_unique`).
    6. `boxSliceDatum_gap`, `boxVolDatum_gap`, `su2_boxSliceDatum_hasMassGap`,
       `su2_boxVolDatum_hasMassGap`, `su2_boxVolDatum_capstone`, and the zero-schedule control
       `su2_boxVolDatum_trivial_zero_schedule` (statement 6).

  Scope (Law 51). No rotations (`O(4)` / Lorentz boosts are not acted on `BoxObs G`), no
  nonzero connected correlation is proved here, and `lastColdSchedule M` is not proved to tend to
  infinity. No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceSpaceShift4D
import Aperanton.SliceVolumeDatum4D
import Aperanton.OSRealTimeSymmetries
import Aperanton.OSRealTimeUniqueness

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Aperanton.SliceBoxFields4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceSpaceShift4D
open Aperanton.SliceVolumeDatum4D Aperanton.ClayYangMillsDefs Aperanton.LastColdCoupling
open Aperanton.SliceGapAlongLastCold Aperanton.SliceGapEveryVolume Aperanton.OSRealTime

noncomputable section

/-! ## Part 1. Riemann sums over a window and over a spatial box -/

/-- The integers `n` with `c - h ≤ a n ≤ c + h` (for `0 < a`). -/
def win (a c h : ℝ) : Finset ℤ := Finset.Ico ⌈(c - h) / a⌉ (⌊(c + h) / a⌋ + 1)

lemma mem_win_iff {a c h : ℝ} (ha : 0 < a) (n : ℤ) :
    n ∈ win a c h ↔ c - h ≤ a * n ∧ a * n ≤ c + h := mem_win ha n

/-- The Riemann sum of `g` over the window, with the weight `a`. -/
def rsum (a c h : ℝ) (g : ℤ → ℝ) : ℝ := a * wsum a c h g

lemma rsum_eq (a c h : ℝ) (g : ℤ → ℝ) : rsum a c h g = a * ∑ n ∈ win a c h, g n := rfl

lemma abs_rsum_le {a c h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (g : ℤ → ℝ) {B : ℝ}
    (hB : ∀ n, |g n| ≤ B) : |rsum a c h g| ≤ (2 * h + a) * B :=
  abs_mul_wsum_le ha hh g hB

lemma abs_rsum_sub_le {a c c' h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (g : ℤ → ℝ) {B : ℝ}
    (hB : ∀ n, |g n| ≤ B) : |rsum a c h g - rsum a c' h g| ≤ 2 * B * (|c - c'| + a) :=
  abs_mul_wsum_sub_le ha hh g hB

lemma rsum_sub (a c h : ℝ) (g g' : ℤ → ℝ) :
    rsum a c h g - rsum a c h g' = rsum a c h (fun n ↦ g n - g' n) := by
  unfold rsum wsum
  rw [Finset.sum_sub_distrib, mul_sub]

lemma abs_rsum_fn_sub_le {a c h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (g g' : ℤ → ℝ) {B : ℝ}
    (hB : ∀ n, |g n - g' n| ≤ B) : |rsum a c h g - rsum a c h g'| ≤ (2 * h + a) * B := by
  rw [rsum_sub]
  exact abs_rsum_le ha hh _ hB

lemma rsum_shift {a c h : ℝ} (ha : 0 < a) (g : ℤ → ℝ) (j : ℤ) :
    rsum a (c + a * j) h g = rsum a c h (fun n ↦ g (n + j)) := by
  unfold rsum
  rw [wsum_shift ha]

lemma rsum_congr_fn {a c h : ℝ} {g g' : ℤ → ℝ} (hg : ∀ n, g n = g' n) :
    rsum a c h g = rsum a c h g' := by
  rw [show g = g' from funext hg]

lemma rsum_const (a c h K : ℝ) : rsum a c h (fun _ ↦ K) = K * rsum a c h (fun _ ↦ 1) := by
  unfold rsum wsum
  rw [Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul]
  ring

/-- The sites of the box `[p - w, p + w]` on the lattice of spacing `a`. -/
def boxSites (a : ℝ) (p w : Fin 3 → ℝ) : Finset (ℤ × ℤ × ℤ) :=
  win a (p 0) (w 0) ×ˢ win a (p 1) (w 1) ×ˢ win a (p 2) (w 2)

lemma mem_boxSites {a : ℝ} (ha : 0 < a) (p w : Fin 3 → ℝ) (n : ℤ × ℤ × ℤ) :
    n ∈ boxSites a p w ↔
      (p 0 - w 0 ≤ a * n.1 ∧ a * n.1 ≤ p 0 + w 0) ∧
      (p 1 - w 1 ≤ a * n.2.1 ∧ a * n.2.1 ≤ p 1 + w 1) ∧
      (p 2 - w 2 ≤ a * n.2.2 ∧ a * n.2.2 ≤ p 2 + w 2) := by
  unfold boxSites
  rw [Finset.mem_product, Finset.mem_product, mem_win_iff ha, mem_win_iff ha, mem_win_iff ha]

/-- **THE RIEMANN SUM OVER THE SITES OF THE BOX, WITH THE WEIGHT `a^3`.** -/
def boxSum (a : ℝ) (p w : Fin 3 → ℝ) (g : ℤ × ℤ × ℤ → ℝ) : ℝ :=
  a ^ 3 * ∑ n ∈ boxSites a p w, g n

/-- The triple Riemann sum over three windows with the centres `q₀`, `q₁`, `q₂`. -/
def rsum3 (a q₀ q₁ q₂ : ℝ) (w : Fin 3 → ℝ) (g : ℤ × ℤ × ℤ → ℝ) : ℝ :=
  rsum a q₀ (w 0) fun n₀ ↦ rsum a q₁ (w 1) fun n₁ ↦ rsum a q₂ (w 2) fun n₂ ↦ g (n₀, n₁, n₂)

lemma boxSum_eq_rsum3 (a : ℝ) (p w : Fin 3 → ℝ) (g : ℤ × ℤ × ℤ → ℝ) :
    boxSum a p w g = rsum3 a (p 0) (p 1) (p 2) w g := by
  unfold boxSum boxSites rsum3 rsum wsum win
  rw [Finset.sum_product]
  simp only [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₀ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦
    Finset.sum_congr rfl fun n₂ _ ↦ ?_
  ring

lemma boxSum_const_one (a : ℝ) (p w : Fin 3 → ℝ) :
    boxSum a p w (fun _ ↦ 1) =
      rsum a (p 0) (w 0) (fun _ ↦ 1) * rsum a (p 1) (w 1) (fun _ ↦ 1) *
        rsum a (p 2) (w 2) (fun _ ↦ 1) := by
  unfold boxSum boxSites
  rw [rsum_eq, rsum_eq, rsum_eq, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, Finset.card_product, Finset.card_product]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

lemma abs_rsum3_le {a q₀ q₁ q₂ : ℝ} (ha : 0 < a) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : ℤ × ℤ × ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) :
    |rsum3 a q₀ q₁ q₂ w g| ≤ (2 * w 0 + a) * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) := by
  unfold rsum3
  refine abs_rsum_le ha (hw 0) _ fun n₀ ↦ ?_
  refine abs_rsum_le ha (hw 1) _ fun n₁ ↦ ?_
  exact abs_rsum_le ha (hw 2) _ fun n₂ ↦ hB _

lemma abs_rsum3_sub_le₀ {a q₀ q₀' q₁ q₂ : ℝ} (ha : 0 < a) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : ℤ × ℤ × ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) :
    |rsum3 a q₀ q₁ q₂ w g - rsum3 a q₀' q₁ q₂ w g| ≤
      2 * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) * (|q₀ - q₀'| + a) := by
  unfold rsum3
  refine abs_rsum_sub_le ha (hw 0) _ fun n₀ ↦ ?_
  refine abs_rsum_le ha (hw 1) _ fun n₁ ↦ ?_
  exact abs_rsum_le ha (hw 2) _ fun n₂ ↦ hB _

lemma abs_rsum3_sub_le₁ {a q₀ q₁ q₁' q₂ : ℝ} (ha : 0 < a) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : ℤ × ℤ × ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) :
    |rsum3 a q₀ q₁ q₂ w g - rsum3 a q₀ q₁' q₂ w g| ≤
      (2 * w 0 + a) * (2 * ((2 * w 2 + a) * B) * (|q₁ - q₁'| + a)) := by
  unfold rsum3
  refine abs_rsum_fn_sub_le ha (hw 0) _ _ fun n₀ ↦ ?_
  refine abs_rsum_sub_le ha (hw 1) _ fun n₁ ↦ ?_
  exact abs_rsum_le ha (hw 2) _ fun n₂ ↦ hB _

lemma abs_rsum3_sub_le₂ {a q₀ q₁ q₂ q₂' : ℝ} (ha : 0 < a) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : ℤ × ℤ × ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) :
    |rsum3 a q₀ q₁ q₂ w g - rsum3 a q₀ q₁ q₂' w g| ≤
      (2 * w 0 + a) * ((2 * w 1 + a) * (2 * B * (|q₂ - q₂'| + a))) := by
  unfold rsum3
  refine abs_rsum_fn_sub_le ha (hw 0) _ _ fun n₀ ↦ ?_
  refine abs_rsum_fn_sub_le ha (hw 1) _ _ fun n₁ ↦ ?_
  exact abs_rsum_sub_le ha (hw 2) _ fun n₂ ↦ hB _

lemma rsum3_shift {a q₀ q₁ q₂ : ℝ} (ha : 0 < a) (w : Fin 3 → ℝ) (g : ℤ × ℤ × ℤ → ℝ)
    (j₀ j₁ j₂ : ℤ) :
    rsum3 a (q₀ + a * j₀) (q₁ + a * j₁) (q₂ + a * j₂) w g =
      rsum3 a q₀ q₁ q₂ w (fun n ↦ g (n.1 + j₀, n.2.1 + j₁, n.2.2 + j₂)) := by
  unfold rsum3
  rw [rsum_shift ha]
  refine rsum_congr_fn fun n₀ ↦ ?_
  show rsum a (q₁ + a * j₁) (w 1) _ = _
  rw [rsum_shift ha]
  refine rsum_congr_fn fun n₁ ↦ ?_
  show rsum a (q₂ + a * j₂) (w 2) _ = _
  rw [rsum_shift ha]

lemma boxSum_shift {a : ℝ} (ha : 0 < a) (p w : Fin 3 → ℝ) (g : ℤ × ℤ × ℤ → ℝ) (j : Fin 3 → ℤ) :
    boxSum a (fun i ↦ p i + a * (j i : ℝ)) w g =
      boxSum a p w (fun n ↦ g (n.1 + j 0, n.2.1 + j 1, n.2.2 + j 2)) := by
  rw [boxSum_eq_rsum3, boxSum_eq_rsum3]
  exact rsum3_shift ha w g (j 0) (j 1) (j 2)

/-- The `ℓ¹` norm of a vector of `ℝ³`. -/
def l1 (s : Fin 3 → ℝ) : ℝ := |s 0| + |s 1| + |s 2|

lemma l1_nonneg (s : Fin 3 → ℝ) : 0 ≤ l1 s := by
  unfold l1
  positivity

lemma l1_zero : l1 (0 : Fin 3 → ℝ) = 0 := by
  simp [l1]

lemma abs_le_l1 (s : Fin 3 → ℝ) (i : Fin 3) : |s i| ≤ l1 s := by
  unfold l1
  fin_cases i
  · show |s 0| ≤ _
    linarith [abs_nonneg (s 1), abs_nonneg (s 2)]
  · show |s 1| ≤ _
    linarith [abs_nonneg (s 0), abs_nonneg (s 2)]
  · show |s 2| ≤ _
    linarith [abs_nonneg (s 0), abs_nonneg (s 1)]

lemma continuous_l1 : Continuous l1 :=
  ((continuous_apply 0).abs.add (continuous_apply 1).abs).add (continuous_apply 2).abs

lemma l1_le_three_mul_dist (s s' : Fin 3 → ℝ) : l1 (s - s') ≤ 3 * dist s s' := by
  unfold l1
  have h0 := dist_le_pi_dist s s' 0
  have h1 := dist_le_pi_dist s s' 1
  have h2 := dist_le_pi_dist s s' 2
  rw [Real.dist_eq] at h0 h1 h2
  simp only [Pi.sub_apply]
  linarith

lemma mul3_le {x X y Y B d D : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hy : 0 ≤ y) (hyY : y ≤ Y)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hdD : d ≤ D) : x * (y * (B * d)) ≤ X * (Y * (B * D)) := by
  have h1 : B * d ≤ B * D := mul_le_mul_of_nonneg_left hdD hB
  have h2 : y * (B * d) ≤ Y * (B * D) :=
    mul_le_mul hyY h1 (mul_nonneg hB hd) (le_trans hy hyY)
  exact mul_le_mul hxX h2 (mul_nonneg hy (mul_nonneg hB hd)) (le_trans hx hxX)

/-- The Riemann sum over a box is bounded by the enlarged volume times the summand bound. -/
lemma abs_boxSum_le {a : ℝ} (ha : 0 < a) {p w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (g : ℤ × ℤ × ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) :
    |boxSum a p w g| ≤ (2 * w 0 + a) * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) := by
  rw [boxSum_eq_rsum3]
  exact abs_rsum3_le ha hw g hB

/-- **THE RIEMANN SUM OVER A BOX IS LIPSCHITZ IN THE CENTRE OF THE BOX, UP TO ONE SPACING.** -/
lemma abs_boxSum_sub_le {a A : ℝ} (ha : 0 < a) (haA : a ≤ A) {p p' w : Fin 3 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (g : ℤ × ℤ × ℤ → ℝ) {B : ℝ} (hB : ∀ n, |g n| ≤ B) :
    |boxSum a p w g - boxSum a p' w g| ≤
      ((2 * w 1 + A) * ((2 * w 2 + A) * (2 * B)) + (2 * w 0 + A) * ((2 * w 2 + A) * (2 * B)) +
        (2 * w 0 + A) * ((2 * w 1 + A) * (2 * B))) * (l1 (p - p') + a) := by
  rw [boxSum_eq_rsum3, boxSum_eq_rsum3]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (0, 0, 0))
  have h2B : 0 ≤ 2 * B := by positivity
  have h0 := abs_rsum3_sub_le₀ (q₀ := p 0) (q₀' := p' 0) (q₁ := p 1) (q₂ := p 2) ha hw g hB
  have h1 := abs_rsum3_sub_le₁ (q₀ := p' 0) (q₁ := p 1) (q₁' := p' 1) (q₂ := p 2) ha hw g hB
  have h2 := abs_rsum3_sub_le₂ (q₀ := p' 0) (q₁ := p' 1) (q₂ := p 2) (q₂' := p' 2) ha hw g hB
  have d0 : |p 0 - p' 0| + a ≤ l1 (p - p') + a := by
    have := abs_le_l1 (p - p') 0
    simp only [Pi.sub_apply] at this
    linarith
  have d1 : |p 1 - p' 1| + a ≤ l1 (p - p') + a := by
    have := abs_le_l1 (p - p') 1
    simp only [Pi.sub_apply] at this
    linarith
  have d2 : |p 2 - p' 2| + a ≤ l1 (p - p') + a := by
    have := abs_le_l1 (p - p') 2
    simp only [Pi.sub_apply] at this
    linarith
  have m0 : 2 * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) * (|p 0 - p' 0| + a) ≤
      (2 * w 1 + A) * ((2 * w 2 + A) * ((2 * B) * (l1 (p - p') + a))) := by
    have e : 2 * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) * (|p 0 - p' 0| + a) =
        (2 * w 1 + a) * ((2 * w 2 + a) * ((2 * B) * (|p 0 - p' 0| + a))) := by ring
    rw [e]
    exact mul3_le (by linarith [hw 1]) (by linarith) (by linarith [hw 2]) (by linarith) h2B
      (by linarith [abs_nonneg (p 0 - p' 0)]) d0
  have m1 : (2 * w 0 + a) * (2 * ((2 * w 2 + a) * B) * (|p 1 - p' 1| + a)) ≤
      (2 * w 0 + A) * ((2 * w 2 + A) * ((2 * B) * (l1 (p - p') + a))) := by
    have e : (2 * w 0 + a) * (2 * ((2 * w 2 + a) * B) * (|p 1 - p' 1| + a)) =
        (2 * w 0 + a) * ((2 * w 2 + a) * ((2 * B) * (|p 1 - p' 1| + a))) := by ring
    rw [e]
    exact mul3_le (by linarith [hw 0]) (by linarith) (by linarith [hw 2]) (by linarith) h2B
      (by linarith [abs_nonneg (p 1 - p' 1)]) d1
  have m2 : (2 * w 0 + a) * ((2 * w 1 + a) * (2 * B * (|p 2 - p' 2| + a))) ≤
      (2 * w 0 + A) * ((2 * w 1 + A) * ((2 * B) * (l1 (p - p') + a))) :=
    mul3_le (by linarith [hw 0]) (by linarith) (by linarith [hw 1]) (by linarith) h2B
      (by linarith [abs_nonneg (p 2 - p' 2)]) d2
  set S₀ := rsum3 a (p 0) (p 1) (p 2) w g
  set S₁ := rsum3 a (p' 0) (p 1) (p 2) w g
  set S₂ := rsum3 a (p' 0) (p' 1) (p 2) w g
  set S₃ := rsum3 a (p' 0) (p' 1) (p' 2) w g
  have htri : |S₀ - S₃| ≤ |S₀ - S₁| + |S₁ - S₂| + |S₂ - S₃| := by
    have e : S₀ - S₃ = (S₀ - S₁) + (S₁ - S₂) + (S₂ - S₃) := by ring
    rw [e]
    linarith [abs_add_le (S₀ - S₁ + (S₁ - S₂)) (S₂ - S₃), abs_add_le (S₀ - S₁) (S₁ - S₂)]
  calc |S₀ - S₃|
      ≤ |S₀ - S₁| + |S₁ - S₂| + |S₂ - S₃| := htri
    _ ≤ (2 * w 1 + A) * ((2 * w 2 + A) * ((2 * B) * (l1 (p - p') + a))) +
          (2 * w 0 + A) * ((2 * w 2 + A) * ((2 * B) * (l1 (p - p') + a))) +
          (2 * w 0 + A) * ((2 * w 1 + A) * ((2 * B) * (l1 (p - p') + a))) := by
        linarith
    _ = ((2 * w 1 + A) * ((2 * w 2 + A) * (2 * B)) + (2 * w 0 + A) * ((2 * w 2 + A) * (2 * B)) +
          (2 * w 0 + A) * ((2 * w 1 + A) * (2 * B))) * (l1 (p - p') + a) := by
        ring

/-! ## Part 2. Base-side-independent local slice fields, box symbols, and the obstruction control -/

/-- An integer triple cast to a site of the spatial three-torus `Ms`. -/
def intSite (Ms : Fin 3 → ℕ) (n : ℤ × ℤ × ℤ) : Site3D Ms
  | 0 => (n.1 : ZMod (Ms 0))
  | 1 => (n.2.1 : ZMod (Ms 1))
  | 2 => (n.2.2 : ZMod (Ms 2))

lemma intSite_add (Ms : Fin 3 → ℕ) (n : ℤ × ℤ × ℤ) (j : Fin 3 → ℤ) :
    intSite Ms (n.1 + j 0, n.2.1 + j 1, n.2.2 + j 2) =
      intSite Ms n + fun i ↦ (j i : ZMod (Ms i)) := by
  funext i
  fin_cases i <;> simp [intSite, Int.cast_add]

lemma shiftSite3D_comm {Ms : Fin 3 → ℕ} (x : Site3D Ms) (a b : Fin 3) :
    shiftSite3D (shiftSite3D x a) b = shiftSite3D (shiftSite3D x b) a := by
  funext c
  by_cases hca : c = a <;> by_cases hcb : c = b
  · subst hca; subst hcb; rfl
  · subst hca
    simp [shiftSite3D, Function.update_of_ne hcb, Function.update_of_ne (Ne.symm hcb)]
  · subst hcb
    simp [shiftSite3D, Function.update_of_ne hca, Function.update_of_ne (Ne.symm hca)]
  · simp [shiftSite3D, Function.update_of_ne hca, Function.update_of_ne hcb]

/-- **A BASE-SIDE-INDEPENDENT LOCAL SLICE FIELD**: for every spatial three-torus `Ms`, a continuous
`gauge3D`-invariant function of the spatial slice links `Link3D Ms → G`, bounded by `B` uniformly
across all spatial tori `Ms`. -/
structure LocalSliceFamily (G : Type) [Group G] [TopologicalSpace G] where
  fn : (Ms : Fin 3 → ℕ) → (Link3D Ms → G) → ℝ
  fn_cont : ∀ Ms : Fin 3 → ℕ, Continuous (fn Ms)
  fn_gauge : ∀ (Ms : Fin 3 → ℕ) (g : Site3D Ms → G) (V : Link3D Ms → G),
    fn Ms (gauge3D g V) = fn Ms V
  B : ℝ
  fn_bound : ∀ (Ms : Fin 3 → ℕ) (V : Link3D Ms → G), |fn Ms V| ≤ B

lemma LocalSliceFamily.B_nonneg {G : Type} [Group G] [TopologicalSpace G]
    (loc : LocalSliceFamily G) : 0 ≤ loc.B :=
  le_trans (abs_nonneg _) (loc.fn_bound (fun _ ↦ 1) (fun _ ↦ 1))

/-- The constant local slice field `c`. -/
def constLocalFamily {G : Type} [Group G] [TopologicalSpace G] (c : ℝ) : LocalSliceFamily G where
  fn := fun _ _ ↦ c
  fn_cont := fun _ ↦ continuous_const
  fn_gauge := fun _ _ _ ↦ rfl
  B := |c|
  fn_bound := fun _ _ ↦ le_rfl

/-- The ordered spatial plaquette holonomy at the origin `(0 : Site3D Ms)` in directions `a, b`. -/
def plaq3DOrigin {Ms : Fin 3 → ℕ} {G : Type} [Group G] (a b : Fin 3) (V : Link3D Ms → G) : G :=
  V (0, a) * V (shiftSite3D 0 a, b) * (V (shiftSite3D 0 b, a))⁻¹ * (V (0, b))⁻¹

lemma plaq3DOrigin_gauge3D {Ms : Fin 3 → ℕ} {G : Type} [Group G] (a b : Fin 3)
    (g : Site3D Ms → G) (V : Link3D Ms → G) :
    plaq3DOrigin a b (gauge3D g V) = g 0 * plaq3DOrigin a b V * (g 0)⁻¹ := by
  unfold plaq3DOrigin gauge3D
  rw [shiftSite3D_comm (0 : Site3D Ms) b a]
  group

/-- **THE SPATIAL WILSON PLAQUETTE LOCAL FAMILY** in directions `a, b` for any gauge carrier `C`. -/
def spatialPlaqFamily {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (a b : Fin 3) : LocalSliceFamily G where
  fn := fun Ms V ↦ C.wilsonPlaq (plaq3DOrigin a b V)
  fn_cont := fun _ ↦ by
    refine C.continuous_wilsonPlaq.comp ?_
    unfold plaq3DOrigin
    exact (((continuous_apply (0, a)).mul (continuous_apply (shiftSite3D 0 a, b))).mul
      (continuous_apply (shiftSite3D 0 b, a)).inv).mul (continuous_apply (0, b)).inv
  fn_gauge := fun _ g V ↦ by
    rw [plaq3DOrigin_gauge3D, C.wilsonPlaq_conj]
  B := C.wilsonPlaq 1
  fn_bound := fun _ V ↦ Aperanton.Peristrophe.abs_wilsonPlaq_le C _

/-- **A BOX SYMBOL** (independent of the base side `M`): a physical time window `[c - h, c + h]`,
a physical spatial box `[p - w, p + w] ⊂ ℝ³`, and a local slice field family `loc`. -/
structure BoxSym (G : Type) [Group G] [TopologicalSpace G] where
  c : ℝ
  h : ℝ
  hh : 0 ≤ h
  p : Fin 3 → ℝ
  w : Fin 3 → ℝ
  hw : ∀ i, 0 ≤ w i
  loc : LocalSliceFamily G

section BoxSymbols

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Time translation of a box symbol by `t : ℝ`. -/
def BoxSym.shiftTime (t : ℝ) (b : BoxSym G) : BoxSym G := { b with c := b.c + t }

/-- Time reflection of a box symbol. -/
def BoxSym.reflTime (b : BoxSym G) : BoxSym G := { b with c := -b.c }

/-- Real space translation of a box symbol by `s : Fin 3 → ℝ`. -/
def BoxSym.shiftSpace (s : Fin 3 → ℝ) (b : BoxSym G) : BoxSym G := { b with p := b.p + s }

/-- Positive-time support (`0 ≤ c - h`). -/
def BoxSym.IsPos (b : BoxSym G) : Prop := 0 ≤ b.c - b.h

/-- Support inside the finite positive time slab `[0, δ]`. -/
def BoxSym.InSlab (δ : ℝ) (b : BoxSym G) : Prop := 0 ≤ b.c - b.h ∧ b.c + b.h ≤ δ

/-- The uniform bound on the spatial Riemann sum of `b` for spacings `≤ a_UV`. -/
def boxSliceBound (a_UV : ℝ) (b : BoxSym G) : ℝ :=
  (2 * b.w 0 + a_UV) * (2 * b.w 1 + a_UV) * (2 * b.w 2 + a_UV) * b.loc.B

/-- The spatial Lipschitz constant of the Riemann sum of `b` for spacings `≤ a_UV`. -/
def boxLipConst (a_UV : ℝ) (b : BoxSym G) : ℝ :=
  (2 * b.w 1 + a_UV) * ((2 * b.w 2 + a_UV) * (2 * b.loc.B)) +
    (2 * b.w 0 + a_UV) * ((2 * b.w 2 + a_UV) * (2 * b.loc.B)) +
    (2 * b.w 0 + a_UV) * ((2 * b.w 1 + a_UV) * (2 * b.loc.B))

lemma boxSliceBound_nonneg {a_UV : ℝ} (ha : 0 < a_UV) (b : BoxSym G) :
    0 ≤ boxSliceBound a_UV b := by
  unfold boxSliceBound
  have h0 : 0 ≤ 2 * b.w 0 + a_UV := by linarith [b.hw 0]
  have h1 : 0 ≤ 2 * b.w 1 + a_UV := by linarith [b.hw 1]
  have h2 : 0 ≤ 2 * b.w 2 + a_UV := by linarith [b.hw 2]
  exact mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) b.loc.B_nonneg

lemma boxLipConst_nonneg {a_UV : ℝ} (ha : 0 < a_UV) (b : BoxSym G) :
    0 ≤ boxLipConst a_UV b := by
  unfold boxLipConst
  have h0 : 0 ≤ 2 * b.w 0 + a_UV := by linarith [b.hw 0]
  have h1 : 0 ≤ 2 * b.w 1 + a_UV := by linarith [b.hw 1]
  have h2 : 0 ≤ 2 * b.w 2 + a_UV := by linarith [b.hw 2]
  have hB : 0 ≤ 2 * b.loc.B := mul_nonneg (by norm_num) b.loc.B_nonneg
  positivity

/-- The Riemann-summed slice function of `b` at spacing `a` on any spatial torus `Ms`. -/
def BoxSym.evalSlice (a : ℝ) (b : BoxSym G) (Ms : Fin 3 → ℕ) (V : Link3D Ms → G) : ℝ :=
  boxSum a b.p b.w (fun n ↦ b.loc.fn Ms (sliceShift (intSite Ms n) V))

lemma BoxSym.continuous_evalSlice (a : ℝ) (b : BoxSym G) (Ms : Fin 3 → ℕ) :
    Continuous (b.evalSlice a Ms) := by
  unfold BoxSym.evalSlice boxSum
  exact continuous_const.mul (continuous_finsetSum _ fun n _ ↦
    (b.loc.fn_cont Ms).comp (continuous_sliceShift (intSite Ms n)))

lemma BoxSym.evalSlice_gauge (a : ℝ) (b : BoxSym G) (Ms : Fin 3 → ℕ) (g : Site3D Ms → G)
    (V : Link3D Ms → G) : b.evalSlice a Ms (gauge3D g V) = b.evalSlice a Ms V := by
  unfold BoxSym.evalSlice boxSum
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [sliceShift_gauge3D, b.loc.fn_gauge]

lemma BoxSym.abs_evalSlice_le {a a_UV : ℝ} (ha : 0 < a) (hle : a ≤ a_UV) (b : BoxSym G)
    (Ms : Fin 3 → ℕ) (V : Link3D Ms → G) :
    |b.evalSlice a Ms V| ≤ boxSliceBound a_UV b := by
  have h1 := abs_boxSum_le (p := b.p) ha b.hw
    (fun n ↦ b.loc.fn Ms (sliceShift (intSite Ms n) V)) (fun n ↦ b.loc.fn_bound Ms _)
  unfold BoxSym.evalSlice boxSliceBound
  have hB := b.loc.B_nonneg
  have h0 : 2 * b.w 0 + a ≤ 2 * b.w 0 + a_UV := by linarith
  have h1' : 2 * b.w 1 + a ≤ 2 * b.w 1 + a_UV := by linarith
  have h2 : 2 * b.w 2 + a ≤ 2 * b.w 2 + a_UV := by linarith
  have p2 : (2 * b.w 2 + a) * b.loc.B ≤ (2 * b.w 2 + a_UV) * b.loc.B :=
    mul_le_mul_of_nonneg_right h2 hB
  have p1 : (2 * b.w 1 + a) * ((2 * b.w 2 + a) * b.loc.B) ≤
      (2 * b.w 1 + a_UV) * ((2 * b.w 2 + a_UV) * b.loc.B) :=
    mul_le_mul h1' p2 (mul_nonneg (by linarith [b.hw 2]) hB) (by linarith [b.hw 1])
  have p0 : (2 * b.w 0 + a) * ((2 * b.w 1 + a) * ((2 * b.w 2 + a) * b.loc.B)) ≤
      (2 * b.w 0 + a_UV) * ((2 * b.w 1 + a_UV) * ((2 * b.w 2 + a_UV) * b.loc.B)) :=
    mul_le_mul h0 p1 (mul_nonneg (by linarith [b.hw 1]) (mul_nonneg (by linarith [b.hw 2]) hB))
      (by linarith [b.hw 0])
  calc |boxSum a b.p b.w (fun n ↦ b.loc.fn Ms (sliceShift (intSite Ms n) V))|
      ≤ (2 * b.w 0 + a) * ((2 * b.w 1 + a) * ((2 * b.w 2 + a) * b.loc.B)) := h1
    _ ≤ (2 * b.w 0 + a_UV) * ((2 * b.w 1 + a_UV) * ((2 * b.w 2 + a_UV) * b.loc.B)) := p0
    _ = (2 * b.w 0 + a_UV) * (2 * b.w 1 + a_UV) * (2 * b.w 2 + a_UV) * b.loc.B := by ring

lemma BoxSym.abs_evalSlice_shiftSpace_sub_le {a a_UV : ℝ} (ha : 0 < a) (hle : a ≤ a_UV)
    (b : BoxSym G) (s s' : Fin 3 → ℝ) (Ms : Fin 3 → ℕ) (V : Link3D Ms → G) :
    |(b.shiftSpace s).evalSlice a Ms V - (b.shiftSpace s').evalSlice a Ms V| ≤
      boxLipConst a_UV b * (l1 (s - s') + a) := by
  have h := abs_boxSum_sub_le (p := b.p + s) (p' := b.p + s') ha hle b.hw
    (fun n ↦ b.loc.fn Ms (sliceShift (intSite Ms n) V)) (fun n ↦ b.loc.fn_bound Ms _)
  have hsub : (b.p + s) - (b.p + s') = s - s' := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsub] at h
  exact h

lemma BoxSym.evalSlice_lattice_shift {a : ℝ} (ha : 0 < a) (b : BoxSym G) (Ms : Fin 3 → ℕ)
    (j : Fin 3 → ℤ) (V : Link3D Ms → G) :
    (b.shiftSpace (fun i ↦ a * (j i : ℝ))).evalSlice a Ms V =
      b.evalSlice a Ms (sliceShift (fun i ↦ (j i : ZMod (Ms i))) V) := by
  unfold BoxSym.evalSlice BoxSym.shiftSpace
  have hp : b.p + (fun i ↦ a * (j i : ℝ)) = fun i ↦ b.p i + a * (j i : ℝ) := rfl
  rw [hp, boxSum_shift ha]
  unfold boxSum
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [intSite_add, ← sliceShift_sliceShift]

/-- **STATEMENT 2 (SYMBOL MAP TO `SliceSym G M`)**: a base-side-independent box symbol read on the
spatial torus of any base side `M`. -/
def BoxSym.toSliceSym (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (b : BoxSym G) : SliceSym G M where
  c := b.c
  h := b.h
  hh := b.hh
  f := fun m V ↦ b.evalSlice (spacing a_UV m) (spatSides M m) V
  f_cont := fun m ↦ b.continuous_evalSlice _ _
  f_gauge := fun m g V ↦ b.evalSlice_gauge _ _ g V
  B := boxSliceBound a_UV b
  f_bound := fun m V ↦ b.abs_evalSlice_le (spacing_pos ha m) (spacing_le ha m) _ V

/-- **SYMBOL MAP TO `VolSym G M`** (the infinite-volume datum of `SliceVolumeDatum4D`). -/
def BoxSym.toVolSym (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (b : BoxSym G) : VolSym G M where
  c := b.c
  h := b.h
  hh := b.hh
  f := fun r m V ↦ b.evalSlice (spacing a_UV m) (spatSides (2 ^ r * M) m) V
  f_cont := fun r m ↦ b.continuous_evalSlice _ _
  f_gauge := fun r m g V ↦ b.evalSlice_gauge _ _ g V
  B := boxSliceBound a_UV b
  f_bound := fun r m V ↦ b.abs_evalSlice_le (spacing_pos ha m) (spacing_le ha m) _ V

lemma BoxSym.toVolSym_at (a_UV : ℝ) (ha : 0 < a_UV) (M r : ℕ) (b : BoxSym G) :
    (b.toVolSym a_UV ha M).at r = b.toSliceSym a_UV ha (2 ^ r * M) := rfl

lemma BoxSym.toSliceSym_shiftTime (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (t : ℝ) (b : BoxSym G) :
    (b.shiftTime t).toSliceSym a_UV ha M = (b.toSliceSym a_UV ha M).shift t := rfl

lemma BoxSym.toSliceSym_reflTime (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (b : BoxSym G) :
    b.reflTime.toSliceSym a_UV ha M = (b.toSliceSym a_UV ha M).refl := rfl

lemma BoxSym.toVolSym_shiftTime (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (t : ℝ) (b : BoxSym G) :
    (b.shiftTime t).toVolSym a_UV ha M = (b.toVolSym a_UV ha M).shift t := rfl

lemma BoxSym.toVolSym_reflTime (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (b : BoxSym G) :
    b.reflTime.toVolSym a_UV ha M = (b.toVolSym a_UV ha M).refl := rfl

lemma BoxSym.shiftTime_zero (b : BoxSym G) : b.shiftTime 0 = b := by
  cases b; simp [BoxSym.shiftTime]

lemma BoxSym.shiftTime_add (s t : ℝ) (b : BoxSym G) :
    (b.shiftTime t).shiftTime s = b.shiftTime (s + t) := by
  cases b; simp only [BoxSym.shiftTime, BoxSym.mk.injEq, and_true]; ring

lemma BoxSym.reflTime_reflTime (b : BoxSym G) : b.reflTime.reflTime = b := by
  cases b; simp [BoxSym.reflTime]

lemma BoxSym.reflTime_shiftTime (t : ℝ) (b : BoxSym G) :
    (b.shiftTime t).reflTime = b.reflTime.shiftTime (-t) := by
  cases b; simp only [BoxSym.shiftTime, BoxSym.reflTime, BoxSym.mk.injEq, and_true]; ring

lemma BoxSym.shiftSpace_zero (b : BoxSym G) : b.shiftSpace 0 = b := by
  cases b; simp [BoxSym.shiftSpace]

lemma BoxSym.shiftSpace_add (s s' : Fin 3 → ℝ) (b : BoxSym G) :
    (b.shiftSpace s').shiftSpace s = b.shiftSpace (s + s') := by
  cases b
  simp only [BoxSym.shiftSpace, BoxSym.mk.injEq, true_and, and_true]
  funext i
  simp only [Pi.add_apply]
  ring

lemma BoxSym.shiftSpace_shiftTime (s : Fin 3 → ℝ) (t : ℝ) (b : BoxSym G) :
    (b.shiftTime t).shiftSpace s = (b.shiftSpace s).shiftTime t := rfl

lemma BoxSym.shiftSpace_reflTime (s : Fin 3 → ℝ) (b : BoxSym G) :
    b.reflTime.shiftSpace s = (b.shiftSpace s).reflTime := rfl

lemma BoxSym.isPos_shiftTime {t : ℝ} (ht : 0 ≤ t) {b : BoxSym G} (hb : b.IsPos) :
    (b.shiftTime t).IsPos := by
  unfold BoxSym.IsPos at hb ⊢
  show 0 ≤ b.c + t - b.h
  linarith

lemma BoxSym.isPos_shiftSpace (s : Fin 3 → ℝ) (b : BoxSym G) :
    (b.shiftSpace s).IsPos ↔ b.IsPos := Iff.rfl

lemma BoxSym.inSlab_shiftSpace (δ : ℝ) (s : Fin 3 → ℝ) (b : BoxSym G) :
    (b.shiftSpace s).InSlab δ ↔ b.InSlab δ := Iff.rfl

/-- Shifting a box symbol by any integer multiple of the physical torus period `2 M a_UV` leaves
`toSliceSym a_UV ha M` IDENTICAL in `SliceSym G M`. -/
theorem BoxSym.toSliceSym_period (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (z : Fin 3 → ℤ)
    (b : BoxSym G) :
    (b.shiftSpace (fun i ↦ (z i : ℝ) * (2 * (M : ℝ) * a_UV))).toSliceSym a_UV ha M =
      b.toSliceSym a_UV ha M := by
  have hB : boxSliceBound a_UV (b.shiftSpace (fun i ↦ (z i : ℝ) * (2 * (M : ℝ) * a_UV))) =
      boxSliceBound a_UV b := rfl
  have hf : (fun (m : ℕ) (V : Link3D (spatSides M m) → G) ↦
      (b.shiftSpace (fun i ↦ (z i : ℝ) * (2 * (M : ℝ) * a_UV))).evalSlice
        (spacing a_UV m) (spatSides M m) V) =
      fun m V ↦ b.evalSlice (spacing a_UV m) (spatSides M m) V := by
    funext m V
    let j : Fin 3 → ℤ := fun i ↦ z i * ((spatSides M m i : ℕ) : ℤ)
    have hvec : (fun i ↦ (z i : ℝ) * (2 * (M : ℝ) * a_UV)) =
        fun i ↦ spacing a_UV m * (j i : ℝ) := by
      funext i
      simp only [j, spatSides, spacing, rungN]
      have h13 : ((13 : ℝ) ^ m) ≠ 0 := by positivity
      push_cast
      field_simp [h13]
    rw [hvec, b.evalSlice_lattice_shift (spacing_pos ha m)]
    have hzero : (fun i : Fin 3 ↦ (j i : ZMod (spatSides M m i))) = 0 := by
      funext i
      show ((z i * ((spatSides M m i : ℕ) : ℤ) : ℤ) : ZMod (spatSides M m i)) = 0
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
    rw [hzero, sliceShift_zero]
  unfold BoxSym.toSliceSym
  simp only [BoxSym.shiftSpace, SliceSym.mk.injEq, true_and]
  exact ⟨hf, hB⟩

/-- **THE POLYNOMIAL ALGEBRA OF BOX OBSERVABLES** (independent of `M`). -/
abbrev BoxObs (G : Type) [Group G] [TopologicalSpace G] : Type := MvPolynomial (BoxSym G) ℝ

/-- **CANONICAL ALGEBRA MORPHISM `BoxObs G →ₐ[ℝ] Obs G M`** at base side `M`. -/
def toObs (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) : BoxObs G →ₐ[ℝ] Obs G M :=
  MvPolynomial.rename (BoxSym.toSliceSym a_UV ha M)

/-- **STATEMENT 2 (`boxAlg`)**: the subalgebra of `Obs G M` generated by the box fields. -/
def boxAlg (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) : Subalgebra ℝ (Obs G M) :=
  (toObs a_UV ha M).range

/-- **CANONICAL ALGEBRA MORPHISM `BoxObs G →ₐ[ℝ] VObs G M`** into the infinite-volume algebra. -/
def toVObs (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) : BoxObs G →ₐ[ℝ] VObs G M :=
  MvPolynomial.rename (BoxSym.toVolSym a_UV ha M)

lemma vproj_toVObs (a_UV : ℝ) (ha : 0 < a_UV) (M r : ℕ) (x : BoxObs G) :
    vproj r (toVObs a_UV ha M x) = toObs a_UV ha (2 ^ r * M) x := by
  simp only [vproj, toVObs, toObs, MvPolynomial.rename_rename]
  rfl

/-! ### The Obstruction Control: why real space translations live on `BoxObs`, not on `Obs G M` -/

/-- Explicit 3-vector helper on `Fin 3 → ℝ`. -/
def vec3 (x₀ x₁ x₂ : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then x₀ else if i = 1 then x₁ else x₂

@[simp] lemma vec3_zero (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 0 = x₀ := rfl
@[simp] lemma vec3_one (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 1 = x₁ := rfl
@[simp] lemma vec3_two (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 2 = x₂ := rfl

lemma vec3_nonneg {x₀ x₁ x₂ : ℝ} (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (i : Fin 3) :
    0 ≤ vec3 x₀ x₁ x₂ i := by
  unfold vec3
  split_ifs <;> assumption

/-- First test box: `[0, a_UV] × [0, 2 a_UV] × [0, a_UV]` with the constant local field `1`. -/
def rectBox₁ (a_UV : ℝ) (ha : 0 < a_UV) : BoxSym G where
  c := 0
  h := 0
  hh := le_rfl
  p := vec3 (a_UV / 2) a_UV (a_UV / 2)
  w := vec3 (a_UV / 2) a_UV (a_UV / 2)
  hw := vec3_nonneg (by linarith) ha.le (by linarith)
  loc := constLocalFamily 1

/-- Second test box: `[0, 2 a_UV] × [0, a_UV] × [0, a_UV]` with the constant local field `1`. -/
def rectBox₂ (a_UV : ℝ) (ha : 0 < a_UV) : BoxSym G where
  c := 0
  h := 0
  hh := le_rfl
  p := vec3 a_UV (a_UV / 2) (a_UV / 2)
  w := vec3 a_UV (a_UV / 2) (a_UV / 2)
  hw := vec3_nonneg ha.le (by linarith) (by linarith)
  loc := constLocalFamily 1

/-- **CONTROL PART 1**: at EVERY base side `M`, `rectBox₁` and `rectBox₂` define the EXACT SAME
`SliceSym G M` (their Riemann sums agree at every rung `m` and every slice configuration `V`). -/
theorem rectBox_same_sliceSym (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) :
    (rectBox₁ (G := G) a_UV ha).toSliceSym a_UV ha M =
      (rectBox₂ (G := G) a_UV ha).toSliceSym a_UV ha M := by
  have hf : ∀ (m : ℕ) (V : Link3D (spatSides M m) → G),
      (rectBox₁ (G := G) a_UV ha).evalSlice (spacing a_UV m) (spatSides M m) V =
        (rectBox₂ (G := G) a_UV ha).evalSlice (spacing a_UV m) (spatSides M m) V := by
    intro m V
    unfold BoxSym.evalSlice rectBox₁ rectBox₂ constLocalFamily
    simp only [boxSum_const_one, vec3_zero, vec3_one, vec3_two]
    ring
  have hB : boxSliceBound a_UV (rectBox₁ (G := G) a_UV ha) =
      boxSliceBound a_UV (rectBox₂ (G := G) a_UV ha) := by
    unfold boxSliceBound rectBox₁ rectBox₂ constLocalFamily
    simp only [vec3_zero, vec3_one, vec3_two]
    ring
  unfold BoxSym.toSliceSym
  simp only [rectBox₁, rectBox₂, SliceSym.mk.injEq, true_and]
  exact ⟨funext fun m ↦ funext (hf m), hB⟩

private lemma win_zero_one {a : ℝ} (ha : 0 < a) :
    win a (a / 2) (a / 2) = ({0, 1} : Finset ℤ) := by
  ext n
  rw [mem_win_iff ha]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := nonneg_of_mul_nonneg_right (by linarith) ha
    have hn1 : (n : ℝ) ≤ 1 := by
      have : a * (n : ℝ) ≤ a * 1 := by linarith
      exact le_of_mul_le_mul_left this ha
    have i0 : 0 ≤ n := by exact_mod_cast hn0
    have i1 : n ≤ 1 := by exact_mod_cast hn1
    omega
  · rintro (rfl | rfl) <;> push_cast <;> constructor <;> linarith

private lemma win_zero_two {a : ℝ} (ha : 0 < a) :
    win a a a = ({0, 1, 2} : Finset ℤ) := by
  ext n
  rw [mem_win_iff ha]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := nonneg_of_mul_nonneg_right (by linarith) ha
    have hn2 : (n : ℝ) ≤ 2 := by
      have : a * (n : ℝ) ≤ a * 2 := by linarith
      exact le_of_mul_le_mul_left this ha
    have i0 : 0 ≤ n := by exact_mod_cast hn0
    have i2 : n ≤ 2 := by exact_mod_cast hn2
    omega
  · rintro (rfl | rfl | rfl) <;> push_cast <;> constructor <;> linarith

private lemma win_shift_one {a : ℝ} (ha : 0 < a) :
    win a a (a / 2) = ({1} : Finset ℤ) := by
  ext n
  rw [mem_win_iff ha]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : a * 1 ≤ a * (2 * (n : ℝ)) := by linarith
      exact le_of_mul_le_mul_left this ha
    have hn2 : 2 * (n : ℝ) ≤ 3 := by
      have : a * (2 * (n : ℝ)) ≤ a * 3 := by linarith
      exact le_of_mul_le_mul_left this ha
    have i1 : 1 ≤ 2 * n := by exact_mod_cast hn1
    have i2 : 2 * n ≤ 3 := by exact_mod_cast hn2
    omega
  · rintro rfl; push_cast; constructor <;> linarith

private lemma win_shift_one_two {a : ℝ} (ha : 0 < a) :
    win a (3 * a / 2) a = ({1, 2} : Finset ℤ) := by
  ext n
  rw [mem_win_iff ha]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : a * 1 ≤ a * (2 * (n : ℝ)) := by linarith
      exact le_of_mul_le_mul_left this ha
    have hn2 : 2 * (n : ℝ) ≤ 5 := by
      have : a * (2 * (n : ℝ)) ≤ a * 5 := by linarith
      exact le_of_mul_le_mul_left this ha
    have i1 : 1 ≤ 2 * n := by exact_mod_cast hn1
    have i2 : 2 * n ≤ 5 := by exact_mod_cast hn2
    omega
  · rintro (rfl | rfl) <;> push_cast <;> constructor <;> linarith

/-- **CONTROL PART 2**: after translating by `vec3 (a_UV / 2) 0 0`, `rectBox₁` and `rectBox₂` yield
DISTINCT `SliceSym G M` (at `m = 0` they evaluate to `6 a_UV^3` and `8 a_UV^3`). -/
theorem rectBox_shifted_ne (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) :
    ((rectBox₁ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0)).toSliceSym a_UV ha M ≠
      ((rectBox₂ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0)).toSliceSym a_UV ha M := by
  intro heq
  have hf := congrArg (fun σ : SliceSym G M ↦ σ.f 0 (fun _ ↦ (1 : G))) heq
  have ha0 : spacing a_UV 0 = a_UV := by simp [spacing]
  have r01 : rsum a_UV (a_UV / 2) (a_UV / 2) (fun _ ↦ 1) = 2 * a_UV := by
    rw [rsum_eq, win_zero_one ha]; norm_num; ring
  have r02 : rsum a_UV a_UV a_UV (fun _ ↦ 1) = 3 * a_UV := by
    rw [rsum_eq, win_zero_two ha]; norm_num; ring
  have rs1 : rsum a_UV a_UV (a_UV / 2) (fun _ ↦ 1) = 1 * a_UV := by
    rw [rsum_eq, win_shift_one ha]; norm_num
  have rs2 : rsum a_UV (3 * a_UV / 2) a_UV (fun _ ↦ 1) = 2 * a_UV := by
    rw [rsum_eq, win_shift_one_two ha]; norm_num; ring
  have hL : (((rectBox₁ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0)).toSliceSym
      a_UV ha M).f 0 (fun _ ↦ (1 : G)) = 6 * a_UV ^ 3 := by
    show ((rectBox₁ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0)).evalSlice
      (spacing a_UV 0) (spatSides M 0) (fun _ ↦ (1 : G)) = 6 * a_UV ^ 3
    rw [ha0]
    unfold BoxSym.evalSlice BoxSym.shiftSpace rectBox₁ constLocalFamily
    rw [boxSum_const_one]
    simp only [Pi.add_apply, vec3_zero, vec3_one, vec3_two, add_zero]
    have c1 : a_UV / 2 + a_UV / 2 = a_UV := by ring
    rw [c1, rs1, r02, r01]
    ring
  have hR : (((rectBox₂ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0)).toSliceSym
      a_UV ha M).f 0 (fun _ ↦ (1 : G)) = 8 * a_UV ^ 3 := by
    show ((rectBox₂ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0)).evalSlice
      (spacing a_UV 0) (spatSides M 0) (fun _ ↦ (1 : G)) = 8 * a_UV ^ 3
    rw [ha0]
    unfold BoxSym.evalSlice BoxSym.shiftSpace rectBox₂ constLocalFamily
    rw [boxSum_const_one]
    simp only [Pi.add_apply, vec3_zero, vec3_one, vec3_two, add_zero]
    have c2 : a_UV + a_UV / 2 = 3 * a_UV / 2 := by ring
    rw [c2, rs2, r01]
    ring
  rw [hL, hR] at hf
  have hpos : 0 < a_UV ^ 3 := pow_pos ha 3
  linarith

/-- **THE OBSTRUCTION CONTROL**: at EVERY base side `M`, no map of `Obs G M` (nor of `boxAlg`) can
translate every box generator by `vec3 (a_UV / 2) 0 0`. -/
theorem no_obs_map_shifts_boxes (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) :
    ¬ ∃ T : Obs G M → Obs G M, ∀ b : BoxSym G,
      T (toObs a_UV ha M (MvPolynomial.X b)) =
        toObs a_UV ha M (MvPolynomial.X (b.shiftSpace (vec3 (a_UV / 2) 0 0))) := by
  rintro ⟨T, hT⟩
  have hsame : toObs a_UV ha M (MvPolynomial.X (rectBox₁ (G := G) a_UV ha)) =
      toObs a_UV ha M (MvPolynomial.X (rectBox₂ (G := G) a_UV ha)) := by
    simp only [toObs, MvPolynomial.rename_X, rectBox_same_sliceSym]
  have h1 := hT (rectBox₁ (G := G) a_UV ha)
  have h2 := hT (rectBox₂ (G := G) a_UV ha)
  rw [hsame] at h1
  have heq : toObs a_UV ha M
        (MvPolynomial.X ((rectBox₁ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0))) =
      toObs a_UV ha M
        (MvPolynomial.X ((rectBox₂ (G := G) a_UV ha).shiftSpace (vec3 (a_UV / 2) 0 0))) :=
    h1.symm.trans h2
  simp only [toObs, MvPolynomial.rename_X] at heq
  exact rectBox_shifted_ne a_UV ha M (MvPolynomial.X_injective heq)

end BoxSymbols

/-! ## Part 3. Statement 3: Real space translations on `BoxObs`, invariance, and Lipschitz bounds -/

section AlgebraMaps

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Time translation on `BoxObs G`. -/
def boxTrans (t : ℝ) : BoxObs G →ₐ[ℝ] BoxObs G := MvPolynomial.rename (BoxSym.shiftTime t)

/-- Time reflection on `BoxObs G`. -/
def boxRefl : BoxObs G →ₐ[ℝ] BoxObs G := MvPolynomial.rename BoxSym.reflTime

/-- **STATEMENT 3 (`boxSpaceTrans`)**: space translation by a real vector `s : Fin 3 → ℝ`. -/
def boxSpaceTrans (s : Fin 3 → ℝ) : BoxObs G →ₐ[ℝ] BoxObs G :=
  MvPolynomial.rename (BoxSym.shiftSpace s)

/-- Subalgebra of positive-time box observables (`0 ≤ c - h`). -/
def boxPos (G : Type) [Group G] [TopologicalSpace G] : Subalgebra ℝ (BoxObs G) :=
  MvPolynomial.supported ℝ {b : BoxSym G | b.IsPos}

/-- Subalgebra of box observables supported in the finite positive time slab `[0, δ]`. -/
def boxSlab (G : Type) [Group G] [TopologicalSpace G] (δ : ℝ) : Subalgebra ℝ (BoxObs G) :=
  MvPolynomial.supported ℝ {b : BoxSym G | b.InSlab δ}

lemma boxTrans_zero (p : BoxObs G) : boxTrans 0 p = p := by
  have h : (BoxSym.shiftTime (0 : ℝ) : BoxSym G → BoxSym G) = id := funext BoxSym.shiftTime_zero
  simp [boxTrans, h]

lemma boxTrans_add (s t : ℝ) (p : BoxObs G) : boxTrans (s + t) p = boxTrans s (boxTrans t p) := by
  have h : (BoxSym.shiftTime s : BoxSym G → BoxSym G) ∘ BoxSym.shiftTime t =
      BoxSym.shiftTime (s + t) := funext (BoxSym.shiftTime_add s t)
  simp only [boxTrans, MvPolynomial.rename_rename, h]

lemma boxRefl_boxRefl (p : BoxObs G) : boxRefl (boxRefl p) = p := by
  have h : (BoxSym.reflTime : BoxSym G → BoxSym G) ∘ BoxSym.reflTime = id :=
    funext BoxSym.reflTime_reflTime
  simp [boxRefl, MvPolynomial.rename_rename, h]

lemma boxRefl_boxTrans (t : ℝ) (p : BoxObs G) :
    boxRefl (boxTrans t p) = boxTrans (-t) (boxRefl p) := by
  have h : (BoxSym.reflTime : BoxSym G → BoxSym G) ∘ BoxSym.shiftTime t =
      BoxSym.shiftTime (-t) ∘ BoxSym.reflTime := funext (BoxSym.reflTime_shiftTime t)
  simp only [boxRefl, boxTrans, MvPolynomial.rename_rename, h]

theorem boxSpaceTrans_zero (p : BoxObs G) : boxSpaceTrans 0 p = p := by
  have h : (BoxSym.shiftSpace (0 : Fin 3 → ℝ) : BoxSym G → BoxSym G) = id :=
    funext BoxSym.shiftSpace_zero
  simp [boxSpaceTrans, h]

theorem boxSpaceTrans_add (s s' : Fin 3 → ℝ) (p : BoxObs G) :
    boxSpaceTrans (s + s') p = boxSpaceTrans s (boxSpaceTrans s' p) := by
  have h : (BoxSym.shiftSpace s : BoxSym G → BoxSym G) ∘ BoxSym.shiftSpace s' =
      BoxSym.shiftSpace (s + s') := funext (BoxSym.shiftSpace_add s s')
  simp only [boxSpaceTrans, MvPolynomial.rename_rename, h]

theorem boxSpaceTrans_neg_cancel (s : Fin 3 → ℝ) (p : BoxObs G) :
    boxSpaceTrans (-s) (boxSpaceTrans s p) = p := by
  rw [← boxSpaceTrans_add, neg_add_cancel, boxSpaceTrans_zero]

theorem boxSpaceTrans_cancel_neg (s : Fin 3 → ℝ) (p : BoxObs G) :
    boxSpaceTrans s (boxSpaceTrans (-s) p) = p := by
  rw [← boxSpaceTrans_add, add_neg_cancel, boxSpaceTrans_zero]

theorem boxSpaceTrans_boxTrans (s : Fin 3 → ℝ) (t : ℝ) (p : BoxObs G) :
    boxSpaceTrans s (boxTrans t p) = boxTrans t (boxSpaceTrans s p) := by
  have h : (BoxSym.shiftSpace s : BoxSym G → BoxSym G) ∘ BoxSym.shiftTime t =
      BoxSym.shiftTime t ∘ BoxSym.shiftSpace s := funext (BoxSym.shiftSpace_shiftTime s t)
  simp only [boxSpaceTrans, boxTrans, MvPolynomial.rename_rename, h]

theorem boxSpaceTrans_boxRefl (s : Fin 3 → ℝ) (p : BoxObs G) :
    boxSpaceTrans s (boxRefl p) = boxRefl (boxSpaceTrans s p) := by
  have h : (BoxSym.shiftSpace s : BoxSym G → BoxSym G) ∘ BoxSym.reflTime =
      BoxSym.reflTime ∘ BoxSym.shiftSpace s := funext (BoxSym.shiftSpace_reflTime s)
  simp only [boxSpaceTrans, boxRefl, MvPolynomial.rename_rename, h]

lemma boxTrans_mem_boxPos {t : ℝ} (ht : 0 ≤ t) {p : BoxObs G} (hp : p ∈ boxPos G) :
    boxTrans t p ∈ boxPos G := by
  classical
  unfold boxPos at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro b hb
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ p hb)
  exact BoxSym.isPos_shiftTime ht (hp hb₀)

theorem boxSpaceTrans_mem_boxPos (s : Fin 3 → ℝ) {p : BoxObs G} (hp : p ∈ boxPos G) :
    boxSpaceTrans s p ∈ boxPos G := by
  classical
  unfold boxPos at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro b hb
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ p hb)
  exact (BoxSym.isPos_shiftSpace s b₀).mpr (hp hb₀)

theorem boxSpaceTrans_mem_boxPos_iff (s : Fin 3 → ℝ) (p : BoxObs G) :
    boxSpaceTrans s p ∈ boxPos G ↔ p ∈ boxPos G :=
  ⟨fun h ↦ by simpa [boxSpaceTrans_neg_cancel] using boxSpaceTrans_mem_boxPos (-s) h,
    boxSpaceTrans_mem_boxPos s⟩

theorem boxSpaceTrans_mem_boxSlab (δ : ℝ) (s : Fin 3 → ℝ) {p : BoxObs G} (hp : p ∈ boxSlab G δ) :
    boxSpaceTrans s p ∈ boxSlab G δ := by
  classical
  unfold boxSlab at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro b hb
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ p hb)
  exact (BoxSym.inSlab_shiftSpace δ s b₀).mpr (hp hb₀)

lemma boxSlab_le_boxPos (δ : ℝ) {p : BoxObs G} (hp : p ∈ boxSlab G δ) : p ∈ boxPos G := by
  classical
  unfold boxSlab at hp
  unfold boxPos
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro b hb
  exact (hp hb).1

lemma boxSlab_refl_shift {δ : ℝ} {p : BoxObs G} (hp : p ∈ boxSlab G δ) :
    boxTrans δ (boxRefl p) ∈ boxPos G := by
  classical
  unfold boxSlab at hp
  unfold boxPos
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro b hb
  have h1 := MvPolynomial.vars_rename (BoxSym.shiftTime δ) (boxRefl p) hb
  obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp h1
  have h2 := MvPolynomial.vars_rename BoxSym.reflTime p hb₁
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp h2
  obtain ⟨_, hup⟩ := hp hb₀
  show 0 ≤ -b₀.c + δ - b₀.h
  linarith

/-- Every positive-time box observable `p ∈ boxPos G` belongs to `boxSlab G δ` for a finite `δ ≥ 0`
(the maximum upper window endpoint of its finitely many generators). -/
theorem exists_boxSlab_of_mem_boxPos {p : BoxObs G} (hp : p ∈ boxPos G) :
    ∃ δ : ℝ, 0 ≤ δ ∧ p ∈ boxSlab G δ := by
  classical
  unfold boxPos at hp
  rw [MvPolynomial.mem_supported] at hp
  have hterm : ∀ b ∈ p.vars, 0 ≤ b.c + b.h := fun b hb ↦ by
    have h1 : 0 ≤ b.c - b.h := hp hb
    have h2 : 0 ≤ b.h := b.hh
    linarith
  refine ⟨∑ b ∈ p.vars, (b.c + b.h), Finset.sum_nonneg hterm, ?_⟩
  unfold boxSlab
  rw [MvPolynomial.mem_supported]
  exact fun b hb ↦ ⟨hp hb, Finset.single_le_sum hterm hb⟩

lemma toObs_boxTrans (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (t : ℝ) (p : BoxObs G) :
    toObs a_UV ha M (boxTrans t p) = transAlg t (toObs a_UV ha M p) := by
  simp only [toObs, boxTrans, transAlg, MvPolynomial.rename_rename]
  rfl

lemma toObs_boxRefl (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (p : BoxObs G) :
    toObs a_UV ha M (boxRefl p) = reflAlg (toObs a_UV ha M p) := by
  simp only [toObs, boxRefl, reflAlg, MvPolynomial.rename_rename]
  rfl

lemma toObs_mem_posAlg (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) {p : BoxObs G} (hp : p ∈ boxPos G) :
    toObs a_UV ha M p ∈ posAlg G M := by
  classical
  unfold boxPos at hp
  unfold posAlg
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro σ hσ
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ p hσ)
  exact hp hb

lemma toVObs_boxTrans (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (t : ℝ) (p : BoxObs G) :
    toVObs a_UV ha M (boxTrans t p) = transV t (toVObs a_UV ha M p) := by
  simp only [toVObs, boxTrans, transV, MvPolynomial.rename_rename]
  rfl

lemma toVObs_boxRefl (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (p : BoxObs G) :
    toVObs a_UV ha M (boxRefl p) = reflV (toVObs a_UV ha M p) := by
  simp only [toVObs, boxRefl, reflV, MvPolynomial.rename_rename]
  rfl

lemma toVObs_mem_posV (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) {p : BoxObs G} (hp : p ∈ boxPos G) :
    toVObs a_UV ha M p ∈ posV G M := by
  classical
  unfold boxPos at hp
  unfold posV
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro σ hσ
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ p hσ)
  exact hp hb

/-- On a finite torus of base side `M`, translating `BoxObs` by any integer multiple of `2 M a_UV`
is trivial in `Obs G M`. -/
theorem toObs_period (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (z : Fin 3 → ℤ) (p : BoxObs G) :
    toObs a_UV ha M (boxSpaceTrans (fun i ↦ (z i : ℝ) * (2 * (M : ℝ) * a_UV)) p) =
      toObs a_UV ha M p := by
  have h : (BoxSym.toSliceSym a_UV ha M : BoxSym G → SliceSym G M) ∘
      BoxSym.shiftSpace (fun i ↦ (z i : ℝ) * (2 * (M : ℝ) * a_UV)) =
      BoxSym.toSliceSym a_UV ha M := funext (BoxSym.toSliceSym_period a_UV ha M z)
  simp only [toObs, boxSpaceTrans, MvPolynomial.rename_rename, h]

end AlgebraMaps

/-! ### Uniform and Lipschitz lattice bounds for `boxSpaceTrans` and `boxTrans` -/

section LatticeBounds

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Invariant uniform bound predicate on `BoxObs G`: `p` and all its space-time translates have
lattice images bounded by `B` across EVERY base side `M`, rung `m`, time extent `k`, and gauge
configuration `U`. -/
def IsBoxBounded (a_UV : ℝ) (ha : 0 < a_UV) (p : BoxObs G) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (t : ℝ) (s : Fin 3 → ℝ) (M m k : ℕ) (U : Link4D (latN M m k) → G),
    |rep a_UV M m k (toObs a_UV ha M (boxTrans t (boxSpaceTrans s p))) U| ≤ B

lemma IsBoxBounded.eval_le {a_UV : ℝ} {ha : 0 < a_UV} {p : BoxObs G} {B : ℝ}
    (hp : IsBoxBounded a_UV ha p B) (M m k : ℕ) (U : Link4D (latN M m k) → G) :
    |rep a_UV M m k (toObs a_UV ha M p) U| ≤ B := by
  have h := hp.2 0 0 M m k U
  rwa [boxSpaceTrans_zero, boxTrans_zero] at h

lemma IsBoxBounded.mul {a_UV : ℝ} {ha : 0 < a_UV} {p q : BoxObs G} {B₁ B₂ : ℝ}
    (hp : IsBoxBounded a_UV ha p B₁) (hq : IsBoxBounded a_UV ha q B₂) :
    IsBoxBounded a_UV ha (p * q) (B₁ * B₂) := by
  refine ⟨mul_nonneg hp.1 hq.1, fun t s M m k U ↦ ?_⟩
  rw [map_mul, map_mul, map_mul, rep_mul, abs_mul]
  exact mul_le_mul (hp.2 t s M m k U) (hq.2 t s M m k U) (abs_nonneg _) hp.1

lemma IsBoxBounded.shiftTime {a_UV : ℝ} {ha : 0 < a_UV} {p : BoxObs G} {B : ℝ}
    (hp : IsBoxBounded a_UV ha p B) (t₀ : ℝ) :
    IsBoxBounded a_UV ha (boxTrans t₀ p) B := by
  refine ⟨hp.1, fun t s M m k U ↦ ?_⟩
  rw [boxSpaceTrans_boxTrans, ← boxTrans_add]
  exact hp.2 (t + t₀) s M m k U

lemma IsBoxBounded.shiftSpace {a_UV : ℝ} {ha : 0 < a_UV} {p : BoxObs G} {B : ℝ}
    (hp : IsBoxBounded a_UV ha p B) (s₀ : Fin 3 → ℝ) :
    IsBoxBounded a_UV ha (boxSpaceTrans s₀ p) B := by
  refine ⟨hp.1, fun t s M m k U ↦ ?_⟩
  rw [← boxSpaceTrans_add]
  exact hp.2 t (s + s₀) M m k U

lemma IsBoxBounded.reflTime {a_UV : ℝ} {ha : 0 < a_UV} {p : BoxObs G} {B : ℝ}
    (hp : IsBoxBounded a_UV ha p B) :
    IsBoxBounded a_UV ha (boxRefl p) B := by
  refine ⟨hp.1, fun t s M m k U ↦ ?_⟩
  have htr : boxTrans t (boxRefl (boxSpaceTrans s p)) =
      boxRefl (boxTrans (-t) (boxSpaceTrans s p)) := by
    rw [boxRefl_boxTrans, neg_neg]
  have heq : toObs a_UV ha M (boxTrans t (boxSpaceTrans s (boxRefl p))) =
      reflAlg (toObs a_UV ha M (boxTrans (-t) (boxSpaceTrans s p))) := by
    rw [boxSpaceTrans_boxRefl, htr, toObs_boxRefl]
  rw [heq, rep_reflAlg M m k ha]
  exact hp.2 (-t) s M m k (reflLinkConfig0 U)

lemma abs_genFn_box_shiftSpace_sub_le {a_UV : ℝ} (ha : 0 < a_UV) (M m k : ℕ) (b : BoxSym G)
    (s s' : Fin 3 → ℝ) (U : Link4D (latN M m k) → G) :
    |genFn a_UV M m k ((b.shiftSpace s).toSliceSym a_UV ha M) U -
        genFn a_UV M m k ((b.shiftSpace s').toSliceSym a_UV ha M) U| ≤
      (2 * b.h + a_UV) * boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m) := by
  have ham := spacing_pos ha m
  have hle := spacing_le ha m
  have h1 : |rsum (spacing a_UV m) b.c b.h
        (fun n ↦ (b.shiftSpace s).evalSlice (spacing a_UV m) (spatSides M m)
          (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) -
      rsum (spacing a_UV m) b.c b.h
        (fun n ↦ (b.shiftSpace s').evalSlice (spacing a_UV m) (spatSides M m)
          (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U))| ≤
      (2 * b.h + spacing a_UV m) *
        (boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m)) :=
    abs_rsum_fn_sub_le ham b.hh _ _ fun n ↦
      b.abs_evalSlice_shiftSpace_sub_le ham hle s s' _ _
  have h2 : (2 * b.h + spacing a_UV m) * (boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m)) ≤
      (2 * b.h + a_UV) * boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m) := by
    have hnn : 0 ≤ boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m) :=
      mul_nonneg (boxLipConst_nonneg ha b) (add_nonneg (l1_nonneg _) ham.le)
    calc (2 * b.h + spacing a_UV m) * (boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m))
        ≤ (2 * b.h + a_UV) * (boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (2 * b.h + a_UV) * boxLipConst a_UV b * (l1 (s - s') + spacing a_UV m) := by ring
  exact h1.trans h2

/-- **GLOBAL UNIFORM AND SPACE-LIPSCHITZ BOUNDS ON `BoxObs G`** (with constants independent of `M`,
`m`, `k`, `U`, `s`, `s'`). -/
theorem rep_boxSpaceTrans_bounds {a_UV : ℝ} (ha : 0 < a_UV) (p : BoxObs G) :
    ∃ B Cs : ℝ, IsBoxBounded a_UV ha p B ∧ 0 ≤ Cs ∧
      ∀ (s s' : Fin 3 → ℝ) (M m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U -
          rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s' p)) U| ≤
            Cs * (l1 (s - s') + spacing a_UV m) := by
  refine MvPolynomial.induction_on (motive := fun p : BoxObs G ↦
    ∃ B Cs : ℝ, IsBoxBounded a_UV ha p B ∧ 0 ≤ Cs ∧
      ∀ (s s' : Fin 3 → ℝ) (M m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U -
          rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s' p)) U| ≤
            Cs * (l1 (s - s') + spacing a_UV m)) p ?_ ?_ ?_
  · intro c
    refine ⟨|c|, 0, ⟨abs_nonneg c, fun t s M m k U ↦ ?_⟩, le_rfl, fun s s' M m k U ↦ ?_⟩
    · simp [boxSpaceTrans, boxTrans, toObs, rep_C]
    · simp [boxSpaceTrans, toObs, rep_C]
  · rintro p q ⟨B₁, C₁, hB₁, hC₁, hc₁⟩ ⟨B₂, C₂, hB₂, hC₂, hc₂⟩
    refine ⟨B₁ + B₂, C₁ + C₂, ⟨add_nonneg hB₁.1 hB₂.1, fun t s M m k U ↦ ?_⟩,
      add_nonneg hC₁ hC₂, fun s s' M m k U ↦ ?_⟩
    · rw [map_add, map_add, map_add, rep_add]
      exact (abs_add_le _ _).trans (add_le_add (hB₁.2 t s M m k U) (hB₂.2 t s M m k U))
    · simp only [map_add, rep_add]
      have e : (rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U +
            rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s q)) U) -
          (rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s' p)) U +
            rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s' q)) U) =
          (rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U -
            rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s' p)) U) +
          (rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s q)) U -
            rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s' q)) U) := by ring
      rw [e]
      calc _ ≤ C₁ * (l1 (s - s') + spacing a_UV m) + C₂ * (l1 (s - s') + spacing a_UV m) :=
            (abs_add_le _ _).trans (add_le_add (hc₁ s s' M m k U) (hc₂ s s' M m k U))
        _ = (C₁ + C₂) * (l1 (s - s') + spacing a_UV m) := by ring
  · rintro p b ⟨B₁, C₁, hB₁, hC₁, hc₁⟩
    let Bb : ℝ := (2 * b.h + a_UV) * boxSliceBound a_UV b
    let Lb : ℝ := (2 * b.h + a_UV) * boxLipConst a_UV b
    have hBb : 0 ≤ Bb := mul_nonneg (by linarith [b.hh]) (boxSliceBound_nonneg ha b)
    have hLb : 0 ≤ Lb := mul_nonneg (by linarith [b.hh]) (boxLipConst_nonneg ha b)
    have hb_bdd : IsBoxBounded a_UV ha (MvPolynomial.X b) Bb := by
      refine ⟨hBb, fun t s M m k U ↦ ?_⟩
      have hX : toObs a_UV ha M (boxTrans t (boxSpaceTrans s (MvPolynomial.X b))) =
          MvPolynomial.X (((b.shiftSpace s).shiftTime t).toSliceSym a_UV ha M) := by
        simp [boxSpaceTrans, boxTrans, toObs]
      rw [hX, rep_X]
      exact abs_genFn_le M m k ha (((b.shiftSpace s).shiftTime t).toSliceSym a_UV ha M) U
    refine ⟨B₁ * Bb, C₁ * Bb + B₁ * Lb, hB₁.mul hb_bdd,
      add_nonneg (mul_nonneg hC₁ hBb) (mul_nonneg hB₁.1 hLb), fun s s' M m k U ↦ ?_⟩
    have hX : ∀ u : Fin 3 → ℝ, toObs a_UV ha M (boxSpaceTrans u (MvPolynomial.X b)) =
        MvPolynomial.X ((b.shiftSpace u).toSliceSym a_UV ha M) := fun u ↦ by
      simp [boxSpaceTrans, toObs]
    simp only [map_mul, rep_mul, hX, rep_X]
    set A := rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U
    set A' := rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s' p)) U
    set Gs := genFn a_UV M m k ((b.shiftSpace s).toSliceSym a_UV ha M) U
    set Gs' := genFn a_UV M m k ((b.shiftSpace s').toSliceSym a_UV ha M) U
    have hA : |A - A'| ≤ C₁ * (l1 (s - s') + spacing a_UV m) := hc₁ s s' M m k U
    have hA' : |A'| ≤ B₁ := (hB₁.shiftSpace s').eval_le M m k U
    have hG : |Gs| ≤ Bb := abs_genFn_le M m k ha ((b.shiftSpace s).toSliceSym a_UV ha M) U
    have hGG : |Gs - Gs'| ≤ Lb * (l1 (s - s') + spacing a_UV m) :=
      abs_genFn_box_shiftSpace_sub_le ha M m k b s s' U
    have hΔ : 0 ≤ l1 (s - s') + spacing a_UV m :=
      add_nonneg (l1_nonneg _) (spacing_pos ha m).le
    have e : A * Gs - A' * Gs' = (A - A') * Gs + A' * (Gs - Gs') := by ring
    rw [e]
    have t1 : |(A - A') * Gs| ≤ C₁ * (l1 (s - s') + spacing a_UV m) * Bb := by
      rw [abs_mul]
      exact mul_le_mul hA hG (abs_nonneg _) (mul_nonneg hC₁ hΔ)
    have t2 : |A' * (Gs - Gs')| ≤ B₁ * (Lb * (l1 (s - s') + spacing a_UV m)) := by
      rw [abs_mul]
      exact mul_le_mul hA' hGG (abs_nonneg _) hB₁.1
    calc |(A - A') * Gs + A' * (Gs - Gs')|
        ≤ |(A - A') * Gs| + |A' * (Gs - Gs')| := abs_add_le _ _
      _ ≤ C₁ * (l1 (s - s') + spacing a_UV m) * Bb +
            B₁ * (Lb * (l1 (s - s') + spacing a_UV m)) := add_le_add t1 t2
      _ = (C₁ * Bb + B₁ * Lb) * (l1 (s - s') + spacing a_UV m) := by ring

theorem exists_isBoxBounded {a_UV : ℝ} (ha : 0 < a_UV) (p : BoxObs G) :
    ∃ B : ℝ, IsBoxBounded a_UV ha p B := by
  obtain ⟨B, _, hB, _, _⟩ := rep_boxSpaceTrans_bounds ha p
  exact ⟨B, hB⟩

/-- Uniform time-Lipschitz constant on `BoxObs G` (independent of `M`, `m`, `k`, `U`). -/
theorem rep_boxTrans_bounds {a_UV : ℝ} (ha : 0 < a_UV) (p : BoxObs G) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (t t' : ℝ) (M m k : ℕ) (U : Link4D (latN M m k) → G),
      |rep a_UV M m k (toObs a_UV ha M (boxTrans t p)) U -
        rep a_UV M m k (toObs a_UV ha M (boxTrans t' p)) U| ≤
          Ct * (|t - t'| + spacing a_UV m) := by
  refine MvPolynomial.induction_on (motive := fun p : BoxObs G ↦
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (t t' : ℝ) (M m k : ℕ) (U : Link4D (latN M m k) → G),
      |rep a_UV M m k (toObs a_UV ha M (boxTrans t p)) U -
        rep a_UV M m k (toObs a_UV ha M (boxTrans t' p)) U| ≤
          Ct * (|t - t'| + spacing a_UV m)) p ?_ ?_ ?_
  · intro c
    refine ⟨0, le_rfl, fun t t' M m k U ↦ ?_⟩
    simp [boxTrans, toObs, rep_C]
  · rintro p q ⟨C₁, hC₁, hc₁⟩ ⟨C₂, hC₂, hc₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun t t' M m k U ↦ ?_⟩
    simp only [map_add, rep_add]
    have e : (rep a_UV M m k (toObs a_UV ha M (boxTrans t p)) U +
          rep a_UV M m k (toObs a_UV ha M (boxTrans t q)) U) -
        (rep a_UV M m k (toObs a_UV ha M (boxTrans t' p)) U +
          rep a_UV M m k (toObs a_UV ha M (boxTrans t' q)) U) =
        (rep a_UV M m k (toObs a_UV ha M (boxTrans t p)) U -
          rep a_UV M m k (toObs a_UV ha M (boxTrans t' p)) U) +
        (rep a_UV M m k (toObs a_UV ha M (boxTrans t q)) U -
          rep a_UV M m k (toObs a_UV ha M (boxTrans t' q)) U) := by ring
    rw [e]
    calc _ ≤ C₁ * (|t - t'| + spacing a_UV m) + C₂ * (|t - t'| + spacing a_UV m) :=
        (abs_add_le _ _).trans (add_le_add (hc₁ t t' M m k U) (hc₂ t t' M m k U))
      _ = (C₁ + C₂) * (|t - t'| + spacing a_UV m) := by ring
  · rintro p b ⟨C₁, hC₁, hc₁⟩
    obtain ⟨B₁, hB₁⟩ := exists_isBoxBounded ha p
    let Bb : ℝ := (2 * b.h + a_UV) * boxSliceBound a_UV b
    let Lt : ℝ := 2 * boxSliceBound a_UV b
    have hBb : 0 ≤ Bb := mul_nonneg (by linarith [b.hh]) (boxSliceBound_nonneg ha b)
    have hLt : 0 ≤ Lt := mul_nonneg (by norm_num) (boxSliceBound_nonneg ha b)
    refine ⟨C₁ * Bb + B₁ * Lt, add_nonneg (mul_nonneg hC₁ hBb) (mul_nonneg hB₁.1 hLt),
      fun t t' M m k U ↦ ?_⟩
    have hX : ∀ r : ℝ, toObs a_UV ha M (boxTrans r (MvPolynomial.X b)) =
        MvPolynomial.X ((b.toSliceSym a_UV ha M).shift r) := fun r ↦ by
      simp [boxTrans, toObs, BoxSym.toSliceSym_shiftTime]
    simp only [map_mul, rep_mul, hX, rep_X]
    set A := rep a_UV M m k (toObs a_UV ha M (boxTrans t p)) U
    set A' := rep a_UV M m k (toObs a_UV ha M (boxTrans t' p)) U
    set Gt := genFn a_UV M m k ((b.toSliceSym a_UV ha M).shift t) U
    set Gt' := genFn a_UV M m k ((b.toSliceSym a_UV ha M).shift t') U
    have hA : |A - A'| ≤ C₁ * (|t - t'| + spacing a_UV m) := hc₁ t t' M m k U
    have hA' : |A'| ≤ B₁ := (hB₁.shiftTime t').eval_le M m k U
    have hG : |Gt| ≤ Bb := abs_genFn_le M m k ha ((b.toSliceSym a_UV ha M).shift t) U
    have hGG : |Gt - Gt'| ≤ Lt * (|t - t'| + spacing a_UV m) :=
      abs_genFn_shift_sub_le M m k ha (b.toSliceSym a_UV ha M) t t' U
    have hΔ : 0 ≤ |t - t'| + spacing a_UV m :=
      add_nonneg (abs_nonneg _) (spacing_pos ha m).le
    have e : A * Gt - A' * Gt' = (A - A') * Gt + A' * (Gt - Gt') := by ring
    rw [e]
    have u1 : |(A - A') * Gt| ≤ C₁ * (|t - t'| + spacing a_UV m) * Bb := by
      rw [abs_mul]
      exact mul_le_mul hA hG (abs_nonneg _) (mul_nonneg hC₁ hΔ)
    have u2 : |A' * (Gt - Gt')| ≤ B₁ * (Lt * (|t - t'| + spacing a_UV m)) := by
      rw [abs_mul]
      exact mul_le_mul hA' hGG (abs_nonneg _) hB₁.1
    calc |(A - A') * Gt + A' * (Gt - Gt')|
        ≤ |(A - A') * Gt| + |A' * (Gt - Gt')| := abs_add_le _ _
      _ ≤ C₁ * (|t - t'| + spacing a_UV m) * Bb +
            B₁ * (Lt * (|t - t'| + spacing a_UV m)) := add_le_add u1 u2
      _ = (C₁ * Bb + B₁ * Lt) * (|t - t'| + spacing a_UV m) := by ring

/-- Lattice approximation to a real spatial shift `s` at rung `m`. -/
def approxSite (s : Fin 3 → ℝ) (a_UV : ℝ) (M m : ℕ) : Site3D (spatSides M m) :=
  fun i ↦ ((⌊s i / spacing a_UV m⌋ : ℤ) : ZMod (spatSides M m i))

lemma genFn_approxSite_sub_le {a_UV : ℝ} (ha : 0 < a_UV) (M m k : ℕ) (b : BoxSym G)
    (s : Fin 3 → ℝ) (U : Link4D (latN M m k) → G) :
    |genFn a_UV M m k ((b.shiftSpace s).toSliceSym a_UV ha M) U -
        genFn a_UV M m k (spaceShift (approxSite s a_UV M) (b.toSliceSym a_UV ha M)) U| ≤
      (2 * b.h + a_UV) * boxLipConst a_UV b * (4 * spacing a_UV m) := by
  have ham := spacing_pos ha m
  let s_m : Fin 3 → ℝ := fun i ↦ spacing a_UV m * (⌊s i / spacing a_UV m⌋ : ℝ)
  have heq : genFn a_UV M m k (spaceShift (approxSite s a_UV M) (b.toSliceSym a_UV ha M)) U =
      genFn a_UV M m k ((b.shiftSpace s_m).toSliceSym a_UV ha M) U := by
    unfold genFn
    congr 1
    refine wsum_congr ham fun n _ _ ↦ ?_
    show b.evalSlice (spacing a_UV m) (spatSides M m)
        (sliceShift (approxSite s a_UV M m) (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) =
      (b.shiftSpace s_m).evalSlice (spacing a_UV m) (spatSides M m)
        (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)
    exact (b.evalSlice_lattice_shift ham (spatSides M m)
      (fun i ↦ ⌊s i / spacing a_UV m⌋) _).symm
  rw [heq]
  have h1 := abs_genFn_box_shiftSpace_sub_le ha M m k b s s_m U
  have hl1 : l1 (s - s_m) + spacing a_UV m ≤ 4 * spacing a_UV m := by
    have coord : ∀ i : Fin 3, |s i - s_m i| ≤ spacing a_UV m := fun i ↦ by
      have hf1 : (⌊s i / spacing a_UV m⌋ : ℝ) ≤ s i / spacing a_UV m := Int.floor_le _
      have hf2 : s i / spacing a_UV m < (⌊s i / spacing a_UV m⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 : s_m i ≤ s i := by
        show spacing a_UV m * (⌊s i / spacing a_UV m⌋ : ℝ) ≤ s i
        linarith [(le_div_iff₀ ham).mp hf1]
      have hm2 : s i < s_m i + spacing a_UV m := by
        show s i < spacing a_UV m * (⌊s i / spacing a_UV m⌋ : ℝ) + spacing a_UV m
        linarith [(div_lt_iff₀ ham).mp hf2]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have c0 := coord 0
    have c1 := coord 1
    have c2 := coord 2
    unfold l1
    simp only [Pi.sub_apply]
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hl1
    (mul_nonneg (by linarith [b.hh]) (boxLipConst_nonneg ha b)))

theorem rep_boxSpaceTrans_sub_approxSite {a_UV : ℝ} (ha : 0 < a_UV) (p : BoxObs G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Fin 3 → ℝ) (M m k : ℕ) (U : Link4D (latN M m k) → G),
      |rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U -
        rep a_UV M m k (spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M p)) U| ≤
          K * spacing a_UV m := by
  refine MvPolynomial.induction_on (motive := fun p : BoxObs G ↦
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Fin 3 → ℝ) (M m k : ℕ) (U : Link4D (latN M m k) → G),
      |rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U -
        rep a_UV M m k (spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M p)) U| ≤
          K * spacing a_UV m) p ?_ ?_ ?_
  · intro c
    refine ⟨0, le_rfl, fun s M m k U ↦ ?_⟩
    simp [boxSpaceTrans, spaceShiftAlg, toObs, rep_C]
  · rintro p q ⟨K₁, hK₁, hk₁⟩ ⟨K₂, hK₂, hk₂⟩
    refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun s M m k U ↦ ?_⟩
    simp only [map_add, rep_add]
    have e : (rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U +
          rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s q)) U) -
        (rep a_UV M m k (spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M p)) U +
          rep a_UV M m k (spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M q)) U) =
        (rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U -
          rep a_UV M m k (spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M p)) U) +
        (rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s q)) U -
          rep a_UV M m k (spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M q)) U) := by ring
    rw [e]
    calc _ ≤ K₁ * spacing a_UV m + K₂ * spacing a_UV m :=
        (abs_add_le _ _).trans (add_le_add (hk₁ s M m k U) (hk₂ s M m k U))
      _ = (K₁ + K₂) * spacing a_UV m := by ring
  · rintro p b ⟨K₁, hK₁, hk₁⟩
    obtain ⟨B₁, hB₁⟩ := exists_isBoxBounded ha p
    let Bb : ℝ := (2 * b.h + a_UV) * boxSliceBound a_UV b
    let Lb4 : ℝ := 4 * ((2 * b.h + a_UV) * boxLipConst a_UV b)
    have hBb : 0 ≤ Bb := mul_nonneg (by linarith [b.hh]) (boxSliceBound_nonneg ha b)
    have hLb4 : 0 ≤ Lb4 :=
      mul_nonneg (by norm_num) (mul_nonneg (by linarith [b.hh]) (boxLipConst_nonneg ha b))
    refine ⟨K₁ * Bb + B₁ * Lb4, add_nonneg (mul_nonneg hK₁ hBb) (mul_nonneg hB₁.1 hLb4),
      fun s M m k U ↦ ?_⟩
    have hX1 : toObs a_UV ha M (boxSpaceTrans s (MvPolynomial.X b)) =
        MvPolynomial.X ((b.shiftSpace s).toSliceSym a_UV ha M) := by
      simp [boxSpaceTrans, toObs]
    have hX2 : spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M (MvPolynomial.X b)) =
        MvPolynomial.X (spaceShift (approxSite s a_UV M) (b.toSliceSym a_UV ha M)) := by
      simp [spaceShiftAlg, toObs]
    simp only [map_mul, rep_mul, hX1, hX2, rep_X]
    set A := rep a_UV M m k (toObs a_UV ha M (boxSpaceTrans s p)) U
    set A' := rep a_UV M m k (spaceShiftAlg (approxSite s a_UV M) (toObs a_UV ha M p)) U
    set Gs := genFn a_UV M m k ((b.shiftSpace s).toSliceSym a_UV ha M) U
    set Gs' := genFn a_UV M m k (spaceShift (approxSite s a_UV M) (b.toSliceSym a_UV ha M)) U
    have hA : |A - A'| ≤ K₁ * spacing a_UV m := hk₁ s M m k U
    have hA' : |A'| ≤ B₁ := by
      dsimp only [A']
      rw [rep_spaceShiftAlg]
      exact hB₁.eval_le M m k (confShift (approxSite s a_UV M m) U)
    have hG : |Gs| ≤ Bb := abs_genFn_le M m k ha ((b.shiftSpace s).toSliceSym a_UV ha M) U
    have hGG : |Gs - Gs'| ≤ Lb4 * spacing a_UV m := by
      have h0 := genFn_approxSite_sub_le ha M m k b s U
      have e : (2 * b.h + a_UV) * boxLipConst a_UV b * (4 * spacing a_UV m) =
          Lb4 * spacing a_UV m := by ring
      rwa [e] at h0
    have e : A * Gs - A' * Gs' = (A - A') * Gs + A' * (Gs - Gs') := by ring
    rw [e]
    have t1 : |(A - A') * Gs| ≤ K₁ * spacing a_UV m * Bb := by
      rw [abs_mul]
      exact mul_le_mul hA hG (abs_nonneg _) (mul_nonneg hK₁ (spacing_pos ha m).le)
    have t2 : |A' * (Gs - Gs')| ≤ B₁ * (Lb4 * spacing a_UV m) := by
      rw [abs_mul]
      exact mul_le_mul hA' hGG (abs_nonneg _) hB₁.1
    calc |(A - A') * Gs + A' * (Gs - Gs')|
        ≤ |(A - A') * Gs| + |A' * (Gs - Gs')| := abs_add_le _ _
      _ ≤ K₁ * spacing a_UV m * Bb + B₁ * (Lb4 * spacing a_UV m) := add_le_add t1 t2
      _ = (K₁ * Bb + B₁ * Lb4) * spacing a_UV m := by ring

end LatticeBounds

/-! ### Continuum expectations `boxSliceEv` and `boxVolEv`, invariance, and continuity -/

section Expectations

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- Continuum expectation on `BoxObs G` at base side `M`. -/
def boxSliceEv (ha : 0 < a_UV) : BoxObs G →ₗ[ℝ] ℝ :=
  (ev C β M ha).comp (toObs a_UV ha M).toLinearMap

/-- Infinite-volume continuum expectation on `BoxObs G` (limit `2^r M`, `r → hyperfilter`). -/
def boxVolEv (ha : 0 < a_UV) : BoxObs G →ₗ[ℝ] ℝ :=
  (evV C β M ha).comp (toVObs a_UV ha M).toLinearMap

lemma boxSliceEv_apply (ha : 0 < a_UV) (x : BoxObs G) :
    boxSliceEv C β M ha x = ev C β M ha (toObs a_UV ha M x) := rfl

lemma boxVolEv_apply (ha : 0 < a_UV) (x : BoxObs G) :
    boxVolEv C β M ha x = evV C β M ha (toVObs a_UV ha M x) := rfl

theorem tendsto_boxSliceEv_boxVolEv (ha : 0 < a_UV) (x : BoxObs G) :
    Tendsto (fun r : ℕ ↦ boxSliceEv C β (2 ^ r * M) ha x)
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (boxVolEv C β M ha x)) := by
  have h := tendsto_evVseq C β M ha (toVObs a_UV ha M x)
  simpa only [vproj_toVObs, boxSliceEv_apply, boxVolEv_apply] using h

lemma abs_boxSliceEv_le_of_isBoxBounded (ha : 0 < a_UV) {x : BoxObs G} {B : ℝ}
    (hx : IsBoxBounded a_UV ha x B) : |boxSliceEv C β M ha x| ≤ B := by
  rw [boxSliceEv_apply]
  refine hypLim_abs_le _ _ (Filter.Eventually.of_forall fun m ↦ ?_)
  exact abs_evLat_le C β M ha m (toObs a_UV ha M x) (hx.eval_le M m)

lemma abs_boxVolEv_le_of_isBoxBounded (ha : 0 < a_UV) {x : BoxObs G} {B : ℝ}
    (hx : IsBoxBounded a_UV ha x B) : |boxVolEv C β M ha x| ≤ B := by
  have hlim := (tendsto_boxSliceEv_boxVolEv C β M ha x).abs
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun r ↦
    abs_boxSliceEv_le_of_isBoxBounded C β (2 ^ r * M) ha hx)

/-- **STATEMENT 3 (`ev` INVARIANCE AT EVERY BASE SIDE `M`)**: the continuum expectation is
invariant under every real spatial translation `s : Fin 3 → ℝ`. -/
theorem boxSliceEv_spaceTrans (ha : 0 < a_UV) (s : Fin 3 → ℝ) (x : BoxObs G) :
    boxSliceEv C β M ha (boxSpaceTrans s x) = boxSliceEv C β M ha x := by
  obtain ⟨K, hK, hk⟩ := rep_boxSpaceTrans_sub_approxSite (G := G) ha x
  rw [boxSliceEv_apply, boxSliceEv_apply]
  refine hypLim_eq_of_tendsto_sub _ _ ?_
  have hbound : ∀ m : ℕ,
      |evLat C β M ha m (toObs a_UV ha M (boxSpaceTrans s x)) -
        evLat C β M ha m (toObs a_UV ha M x)| ≤ K * spacing a_UV m := by
    intro m
    rw [← evLat_spaceShift C β M ha m (approxSite s a_UV M) (toObs a_UV ha M x)]
    exact abs_evLat_sub_le C β M ha m _ _ (fun k U ↦ hk s M m k U)
  have hlim : Tendsto (fun m ↦ K * spacing a_UV m) atTop (𝓝 0) := by
    simpa using (tendsto_spacing a_UV).const_mul K
  exact squeeze_zero_norm (fun m ↦ by rw [Real.norm_eq_abs]; exact hbound m) hlim

/-- **INFINITE-VOLUME `evV` INVARIANCE**: `boxVolEv` is invariant under every `s : Fin 3 → ℝ`. -/
theorem boxVolEv_spaceTrans (ha : 0 < a_UV) (s : Fin 3 → ℝ) (x : BoxObs G) :
    boxVolEv C β M ha (boxSpaceTrans s x) = boxVolEv C β M ha x := by
  have h1 := tendsto_boxSliceEv_boxVolEv C β M ha (boxSpaceTrans s x)
  have h2 := tendsto_boxSliceEv_boxVolEv C β M ha x
  have heq : (fun r : ℕ ↦ boxSliceEv C β (2 ^ r * M) ha (boxSpaceTrans s x)) =
      fun r : ℕ ↦ boxSliceEv C β (2 ^ r * M) ha x :=
    funext fun r ↦ boxSliceEv_spaceTrans C β (2 ^ r * M) ha s x
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **GLOBAL LIPSCHITZ ESTIMATE IN SPACE** on `boxSliceEv` (with Lipschitz constant independent of
base side `M`). -/
theorem boxSliceEv_spaceTrans_lipschitz (ha : 0 < a_UV) (x y : BoxObs G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℕ) [NeZero N] (s s' : Fin 3 → ℝ),
      |boxSliceEv C β N ha (y * boxSpaceTrans s x) -
        boxSliceEv C β N ha (y * boxSpaceTrans s' x)| ≤ L * l1 (s - s') := by
  obtain ⟨By, hBy⟩ := exists_isBoxBounded ha y
  obtain ⟨Bx, Cx, _, hCx, hcx⟩ := rep_boxSpaceTrans_bounds ha x
  refine ⟨By * Cx, mul_nonneg hBy.1 hCx, fun N _ s s' ↦ ?_⟩
  have hlat : ∀ m : ℕ,
      |evLat C β N ha m (toObs a_UV ha N (y * boxSpaceTrans s x)) -
        evLat C β N ha m (toObs a_UV ha N (y * boxSpaceTrans s' x))| ≤
          By * Cx * (l1 (s - s') + spacing a_UV m) := by
    intro m
    refine abs_evLat_sub_le C β N ha m _ _ fun k U ↦ ?_
    rw [map_mul (toObs a_UV ha N), map_mul (toObs a_UV ha N), rep_mul, rep_mul, ← mul_sub, abs_mul]
    calc |rep a_UV N m k (toObs a_UV ha N y) U| *
          |rep a_UV N m k (toObs a_UV ha N (boxSpaceTrans s x)) U -
            rep a_UV N m k (toObs a_UV ha N (boxSpaceTrans s' x)) U|
        ≤ By * (Cx * (l1 (s - s') + spacing a_UV m)) :=
          mul_le_mul (hBy.eval_le N m k U) (hcx s s' N m k U) (abs_nonneg _) hBy.1
      _ = By * Cx * (l1 (s - s') + spacing a_UV m) := by ring
  have hL := ((tendsto_evLat C β N ha (toObs a_UV ha N (y * boxSpaceTrans s x))).sub
    (tendsto_evLat C β N ha (toObs a_UV ha N (y * boxSpaceTrans s' x)))).abs
  have hR : Tendsto (fun m : ℕ ↦ By * Cx * (l1 (s - s') + spacing a_UV m))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (By * Cx * l1 (s - s'))) := by
    have hs := (tendsto_spacing a_UV).mono_left hyperfilter_le_atTop
    have h1 := ((tendsto_const_nhds (x := l1 (s - s'))).add hs).const_mul (By * Cx)
    simpa using h1
  exact le_of_tendsto_of_tendsto' hL hR hlat

/-- **STATEMENT 3 (CONTINUITY IN SPACE)** on `boxSliceEv` at every base side `M`. -/
theorem continuous_boxSliceEv_spaceTrans (ha : 0 < a_UV) (x y : BoxObs G) :
    Continuous (fun s : Fin 3 → ℝ ↦ boxSliceEv C β M ha (y * boxSpaceTrans s x)) := by
  obtain ⟨L, hL, hlip⟩ := boxSliceEv_spaceTrans_lipschitz C β ha x y
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  refine ⟨ε / (3 * L + 1), by positivity, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hlip M s s₀
  have h2 := l1_le_three_mul_dist s s₀
  have h3 : L * l1 (s - s₀) ≤ (3 * L + 1) * dist s s₀ := by
    nlinarith [dist_nonneg (x := s) (y := s₀), l1_nonneg (s - s₀)]
  have h4 : (3 * L + 1) * dist s s₀ < ε := by
    have hpos : 0 < 3 * L + 1 := by positivity
    calc (3 * L + 1) * dist s s₀ < (3 * L + 1) * (ε / (3 * L + 1)) :=
          mul_lt_mul_of_pos_left hs hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  linarith

/-- **CONTINUITY IN SPACE ON INFINITE VOLUME `boxVolEv`.** -/
theorem continuous_boxVolEv_spaceTrans (ha : 0 < a_UV) (x y : BoxObs G) :
    Continuous (fun s : Fin 3 → ℝ ↦ boxVolEv C β M ha (y * boxSpaceTrans s x)) := by
  obtain ⟨L, hL, hlip⟩ := boxSliceEv_spaceTrans_lipschitz C β ha x y
  have hv : ∀ s s' : Fin 3 → ℝ,
      |boxVolEv C β M ha (y * boxSpaceTrans s x) -
        boxVolEv C β M ha (y * boxSpaceTrans s' x)| ≤ L * l1 (s - s') := by
    intro s s'
    have h1 := ((tendsto_boxSliceEv_boxVolEv C β M ha (y * boxSpaceTrans s x)).sub
      (tendsto_boxSliceEv_boxVolEv C β M ha (y * boxSpaceTrans s' x))).abs
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun r ↦ hlip (2 ^ r * M) s s')
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  refine ⟨ε / (3 * L + 1), by positivity, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hv s s₀
  have h2 := l1_le_three_mul_dist s s₀
  have h3 : L * l1 (s - s₀) ≤ (3 * L + 1) * dist s s₀ := by
    nlinarith [dist_nonneg (x := s) (y := s₀), l1_nonneg (s - s₀)]
  have h4 : (3 * L + 1) * dist s s₀ < ε := by
    have hpos : 0 < 3 * L + 1 := by positivity
    calc (3 * L + 1) * dist s s₀ < (3 * L + 1) * (ε / (3 * L + 1)) :=
          mul_lt_mul_of_pos_left hs hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  linarith

/-- Global time-Lipschitz estimate on `boxSliceEv` (independent of `M`), giving continuity in `t`
for both `boxSliceEv` and `boxVolEv`. -/
theorem boxSliceEv_boxTrans_lipschitz (ha : 0 < a_UV) (x y : BoxObs G) :
    ∃ Lt : ℝ, 0 ≤ Lt ∧ ∀ (N : ℕ) [NeZero N] (t t' : ℝ),
      |boxSliceEv C β N ha (y * boxTrans t x) -
        boxSliceEv C β N ha (y * boxTrans t' x)| ≤ Lt * |t - t'| := by
  obtain ⟨By, hBy⟩ := exists_isBoxBounded ha y
  obtain ⟨Ct, hCt, hct⟩ := rep_boxTrans_bounds ha x
  refine ⟨By * Ct, mul_nonneg hBy.1 hCt, fun N _ t t' ↦ ?_⟩
  have hlat : ∀ m : ℕ,
      |evLat C β N ha m (toObs a_UV ha N (y * boxTrans t x)) -
        evLat C β N ha m (toObs a_UV ha N (y * boxTrans t' x))| ≤
          By * Ct * (|t - t'| + spacing a_UV m) := by
    intro m
    refine abs_evLat_sub_le C β N ha m _ _ fun k U ↦ ?_
    rw [map_mul (toObs a_UV ha N), map_mul (toObs a_UV ha N), rep_mul, rep_mul, ← mul_sub, abs_mul]
    calc |rep a_UV N m k (toObs a_UV ha N y) U| *
          |rep a_UV N m k (toObs a_UV ha N (boxTrans t x)) U -
            rep a_UV N m k (toObs a_UV ha N (boxTrans t' x)) U|
        ≤ By * (Ct * (|t - t'| + spacing a_UV m)) :=
          mul_le_mul (hBy.eval_le N m k U) (hct t t' N m k U) (abs_nonneg _) hBy.1
      _ = By * Ct * (|t - t'| + spacing a_UV m) := by ring
  have hL := ((tendsto_evLat C β N ha (toObs a_UV ha N (y * boxTrans t x))).sub
    (tendsto_evLat C β N ha (toObs a_UV ha N (y * boxTrans t' x)))).abs
  have hR : Tendsto (fun m : ℕ ↦ By * Ct * (|t - t'| + spacing a_UV m))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (By * Ct * |t - t'|)) := by
    have hs := (tendsto_spacing a_UV).mono_left hyperfilter_le_atTop
    have h1 := ((tendsto_const_nhds (x := |t - t'|)).add hs).const_mul (By * Ct)
    simpa using h1
  exact le_of_tendsto_of_tendsto' hL hR hlat

theorem continuous_boxSliceEv_boxTrans (ha : 0 < a_UV) (x y : BoxObs G) :
    Continuous (fun t : ℝ ↦ boxSliceEv C β M ha (y * boxTrans t x)) := by
  obtain ⟨Lt, hLt, hlip⟩ := boxSliceEv_boxTrans_lipschitz C β ha x y
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  refine ⟨ε / (Lt + 1), by positivity, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have h1 := hlip M t t₀
  have h2 : Lt * |t - t₀| ≤ (Lt + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
  have hpos : 0 < Lt + 1 := by positivity
  have h3 : (Lt + 1) * |t - t₀| < ε := by
    calc (Lt + 1) * |t - t₀| < (Lt + 1) * (ε / (Lt + 1)) := mul_lt_mul_of_pos_left ht hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  linarith

theorem continuous_boxVolEv_boxTrans (ha : 0 < a_UV) (x y : BoxObs G) :
    Continuous (fun t : ℝ ↦ boxVolEv C β M ha (y * boxTrans t x)) := by
  obtain ⟨Lt, hLt, hlip⟩ := boxSliceEv_boxTrans_lipschitz C β ha x y
  have hv : ∀ t t' : ℝ,
      |boxVolEv C β M ha (y * boxTrans t x) -
        boxVolEv C β M ha (y * boxTrans t' x)| ≤ Lt * |t - t'| := by
    intro t t'
    have h1 := ((tendsto_boxSliceEv_boxVolEv C β M ha (y * boxTrans t x)).sub
      (tendsto_boxSliceEv_boxVolEv C β M ha (y * boxTrans t' x))).abs
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun r ↦ hlip (2 ^ r * M) t t')
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  refine ⟨ε / (Lt + 1), by positivity, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have h1 := hv t t₀
  have h2 : Lt * |t - t₀| ≤ (Lt + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
  have hpos : 0 < Lt + 1 := by positivity
  have h3 : (Lt + 1) * |t - t₀| < ε := by
    calc (Lt + 1) * |t - t₀| < (Lt + 1) * (ε / (Lt + 1)) := mul_lt_mul_of_pos_left ht hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  linarith

end Expectations

/-! ## Part 4. Statement 4: `BoxCarrierDatum`, `boxSliceDatum`, `boxVolDatum`, and Unitary `U(s)` -/

/-- A continuum expectation on `BoxObs G` satisfying all Euclidean time-axis, space-translation,
uniform-bound, and continuity axioms (inhabited by both `boxSliceCarrier` and `boxVolCarrier`). -/
structure BoxCarrierDatum (G : Type) [Group G] [TopologicalSpace G] (a_UV : ℝ) (ha : 0 < a_UV) where
  ev : BoxObs G →ₗ[ℝ] ℝ
  ev_one : ev 1 = 1
  ev_sq_nonneg : ∀ x : BoxObs G, 0 ≤ ev (x * x)
  ev_refl : ∀ x : BoxObs G, ev (boxRefl x) = ev x
  ev_trans : ∀ (t : ℝ) (x : BoxObs G), ev (boxTrans t x) = ev x
  ev_space : ∀ (s : Fin 3 → ℝ) (x : BoxObs G), ev (boxSpaceTrans s x) = ev x
  rp : ∀ {x : BoxObs G}, x ∈ boxPos G → 0 ≤ ev (boxRefl x * x)
  ev_le_of_bdd : ∀ {x : BoxObs G} {B : ℝ}, IsBoxBounded a_UV ha x B → |ev x| ≤ B
  cont_space : ∀ x y : BoxObs G, Continuous (fun s : Fin 3 → ℝ ↦ ev (y * boxSpaceTrans s x))
  cont_time : ∀ x y : BoxObs G, Continuous (fun t : ℝ ↦ ev (y * boxTrans t x))

section CarrierHilbert

variable {G : Type} [Group G] [TopologicalSpace G] {a_UV : ℝ} {ha : 0 < a_UV}
  (𝔅 : BoxCarrierDatum G a_UV ha)

/-- The `TimeAxisDatum` associated to a `BoxCarrierDatum`. -/
def BoxCarrierDatum.toTimeAxisDatum : TimeAxisDatum where
  Obs := BoxObs G
  ev := 𝔅.ev
  ev_one := 𝔅.ev_one
  ev_sq_nonneg := 𝔅.ev_sq_nonneg
  refl := boxRefl
  refl_refl := boxRefl_boxRefl
  ev_refl := 𝔅.ev_refl
  trans := boxTrans
  trans_zero := boxTrans_zero
  trans_add := boxTrans_add
  ev_trans := 𝔅.ev_trans
  refl_trans := boxRefl_boxTrans
  Pos := boxPos G
  trans_pos := fun _ ht _ hp ↦ boxTrans_mem_boxPos ht hp
  rp := fun _ hp ↦ 𝔅.rp hp

/-- Shorthand for the OS pre-Hilbert/Hilbert data of `𝔅`. -/
abbrev BoxCarrierDatum.osData : OSData (boxPos G) := 𝔅.toTimeAxisDatum.toOSData

lemma box_posShift_coe {t : ℝ} (ht : 0 ≤ t) (x : boxPos G) :
    ((𝔅.osData.shift t x : boxPos G) : BoxObs G) = boxTrans t (x : BoxObs G) :=
  𝔅.toTimeAxisDatum.posShift_coe (x := x) ht

/-- Action of `s : Fin 3 → ℝ` on positive-time box observables. -/
def spacePos (s : Fin 3 → ℝ) : boxPos G →ₗ[ℝ] boxPos G where
  toFun x := ⟨boxSpaceTrans s (x : BoxObs G), boxSpaceTrans_mem_boxPos s x.2⟩
  map_add' x y := Subtype.ext (map_add (boxSpaceTrans s) _ _)
  map_smul' c x := Subtype.ext (map_smul (boxSpaceTrans s) c _)

lemma spacePos_coe (s : Fin 3 → ℝ) (x : boxPos G) :
    ((spacePos s x : boxPos G) : BoxObs G) = boxSpaceTrans s (x : BoxObs G) := rfl

lemma spacePos_zero (x : boxPos G) : spacePos (0 : Fin 3 → ℝ) x = x :=
  Subtype.ext (boxSpaceTrans_zero _)

lemma spacePos_add (s s' : Fin 3 → ℝ) (x : boxPos G) :
    spacePos (s + s') x = spacePos s (spacePos s' x) :=
  Subtype.ext (boxSpaceTrans_add s s' _)

lemma spacePos_form (s : Fin 3 → ℝ) (x y : boxPos G) :
    𝔅.osData.S (spacePos s x) (spacePos s y) = 𝔅.osData.S x y := by
  show 𝔅.ev (boxRefl (boxSpaceTrans s (x : BoxObs G)) * boxSpaceTrans s (y : BoxObs G)) =
    𝔅.ev (boxRefl (x : BoxObs G) * (y : BoxObs G))
  rw [← boxSpaceTrans_boxRefl, ← map_mul (boxSpaceTrans s), 𝔅.ev_space]

lemma spacePos_shift (s : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : boxPos G) :
    spacePos s (𝔅.osData.shift t x) = 𝔅.osData.shift t (spacePos s x) :=
  Subtype.ext (by
    change boxSpaceTrans s ((𝔅.osData.shift t x : boxPos G) : BoxObs G) =
      ((𝔅.osData.shift t (spacePos s x) : boxPos G) : BoxObs G)
    rw [box_posShift_coe 𝔅 ht, box_posShift_coe 𝔅 ht]
    exact boxSpaceTrans_boxTrans s t _)

/-- **STATEMENT 4 (`spaceOp`)**: the real unitary operator `U(s)` on `OSHilbert 𝔅.osData`. -/
def spaceOp (s : Fin 3 → ℝ) : OSHilbert 𝔅.osData →L[ℝ] OSHilbert 𝔅.osData :=
  osSymmOp 𝔅.osData (spacePos s) (spacePos_form 𝔅 s)

theorem spaceOp_embed (s : Fin 3 → ℝ) (x : boxPos G) :
    spaceOp 𝔅 s (osEmbed 𝔅.osData x) = osEmbed 𝔅.osData (spacePos s x) :=
  osSymmOp_embed _ _ _ x

theorem inner_spaceOp (s : Fin 3 → ℝ) (φ ψ : OSHilbert 𝔅.osData) :
    ⟪spaceOp 𝔅 s φ, spaceOp 𝔅 s ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ :=
  inner_osSymmOp _ _ _ φ ψ

theorem norm_spaceOp (s : Fin 3 → ℝ) (ψ : OSHilbert 𝔅.osData) :
    ‖spaceOp 𝔅 s ψ‖ = ‖ψ‖ :=
  norm_osSymmOp _ _ _ ψ

theorem spaceOp_zero : spaceOp 𝔅 0 = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change spaceOp 𝔅 0 (osEmbed 𝔅.osData x) = osEmbed 𝔅.osData x
    rw [spaceOp_embed, spacePos_zero]

theorem spaceOp_add (s s' : Fin 3 → ℝ) :
    spaceOp 𝔅 (s + s') = spaceOp 𝔅 s * spaceOp 𝔅 s' := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change spaceOp 𝔅 (s + s') (osEmbed 𝔅.osData x) =
      spaceOp 𝔅 s (spaceOp 𝔅 s' (osEmbed 𝔅.osData x))
    rw [spaceOp_embed, spaceOp_embed, spaceOp_embed, spacePos_add]

theorem spaceOp_neg_mul (s : Fin 3 → ℝ) : spaceOp 𝔅 (-s) * spaceOp 𝔅 s = 1 := by
  rw [← spaceOp_add, neg_add_cancel, spaceOp_zero]

theorem spaceOp_mul_neg (s : Fin 3 → ℝ) : spaceOp 𝔅 s * spaceOp 𝔅 (-s) = 1 := by
  rw [← spaceOp_add, add_neg_cancel, spaceOp_zero]

theorem spaceOp_vacuum (s : Fin 3 → ℝ) :
    spaceOp 𝔅 s (osVacuum 𝔅.osData) = osVacuum 𝔅.osData :=
  osSymmOp_vacuum _ _ _ (Subtype.ext (map_one (boxSpaceTrans s)))

theorem spaceOp_commute_osSemigroup (s : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    spaceOp 𝔅 s * osSemigroup 𝔅.osData t = osSemigroup 𝔅.osData t * spaceOp 𝔅 s :=
  osSymmOp_semigroup _ _ _ (fun {_} hτ x ↦ spacePos_shift 𝔅 s hτ x) ht

theorem spaceOp_commute_osEvolve (s : Fin 3 → ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    Cx.map (spaceOp 𝔅 s) * osEvolve 𝔅.osData z =
      osEvolve 𝔅.osData z * Cx.map (spaceOp 𝔅 s) :=
  osSymmOp_commute_osEvolve _ _ _ (fun {_} hτ x ↦ spacePos_shift 𝔅 s hτ x) hz

theorem spaceOp_commute_osRealTime (s : Fin 3 → ℝ) (t : ℝ) :
    Cx.map (spaceOp 𝔅 s) * osRealTime 𝔅.osData t =
      osRealTime 𝔅.osData t * Cx.map (spaceOp 𝔅 s) :=
  osSymmOp_commute_osRealTime _ _ _ (fun {_} hτ x ↦ spacePos_shift 𝔅 s hτ x) t

/-- Complex adjoint of `Cx.map (spaceOp 𝔅 s)` is `Cx.map (spaceOp 𝔅 (-s))`. -/
theorem star_cx_spaceOp (s : Fin 3 → ℝ) :
    star (Cx.map (spaceOp 𝔅 s)) = Cx.map (spaceOp 𝔅 (-s)) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hre : ∀ a b : OSHilbert 𝔅.osData,
      ⟪spaceOp 𝔅 s a, b⟫_ℝ = ⟪a, spaceOp 𝔅 (-s) b⟫_ℝ := fun a b ↦ by
    have h := inner_spaceOp 𝔅 (-s) (spaceOp 𝔅 s a) b
    have hcancel : spaceOp 𝔅 (-s) (spaceOp 𝔅 s a) = a :=
      congrArg (fun T : OSHilbert 𝔅.osData →L[ℝ] OSHilbert 𝔅.osData ↦ T a) (spaceOp_neg_mul 𝔅 s)
    rw [hcancel] at h
    exact h.symm
  apply Complex.ext
  · simp only [Cx.inner_re, Cx.map_apply_re, Cx.map_apply_im, hre]
  · simp only [Cx.inner_im, Cx.map_apply_re, Cx.map_apply_im, hre]

theorem cx_spaceOp_unitary (s : Fin 3 → ℝ) :
    star (Cx.map (spaceOp 𝔅 s)) * Cx.map (spaceOp 𝔅 s) = 1 ∧
      Cx.map (spaceOp 𝔅 s) * star (Cx.map (spaceOp 𝔅 s)) = 1 := by
  rw [star_cx_spaceOp]
  constructor
  · rw [← Cx.map_mul, spaceOp_neg_mul, Cx.map_one]
  · rw [← Cx.map_mul, spaceOp_mul_neg, Cx.map_one]

/-- **STATEMENT 4 (STRONG CONTINUITY OF `U(s)` ON `OSHilbert`)**: `s ↦ spaceOp 𝔅 s ψ` is
continuous for every vector `ψ : OSHilbert 𝔅.osData`. -/
theorem continuous_spaceOp_apply (ψ : OSHilbert 𝔅.osData) :
    Continuous (fun s : Fin 3 → ℝ ↦ spaceOp 𝔅 s ψ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have hlip : ∀ s : Fin 3 → ℝ, LipschitzWith 1 (spaceOp 𝔅 s) := fun s ↦ by
    refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← (spaceOp 𝔅 s).map_sub φ₁ φ₂,
      norm_spaceOp]
  have heq : Equicontinuous (fun (s : Fin 3 → ℝ) (φ : OSHilbert 𝔅.osData) ↦ spaceOp 𝔅 s φ) :=
    (LipschitzWith.uniformEquicontinuous _ 1 hlip).equicontinuous
  have hclosed : IsClosed {φ : OSHilbert 𝔅.osData |
      Tendsto (fun s : Fin 3 → ℝ ↦ spaceOp 𝔅 s φ) (𝓝 s₀) (𝓝 (spaceOp 𝔅 s₀ φ))} :=
    heq.isClosed_setOfPred_tendsto (spaceOp 𝔅 s₀).continuous
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change Tendsto (fun s : Fin 3 → ℝ ↦ spaceOp 𝔅 s (osEmbed 𝔅.osData x)) (𝓝 s₀)
      (𝓝 (spaceOp 𝔅 s₀ (osEmbed 𝔅.osData x)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) ?_
    have hsq : ∀ s : Fin 3 → ℝ,
        ‖spaceOp 𝔅 s (osEmbed 𝔅.osData x) - spaceOp 𝔅 s₀ (osEmbed 𝔅.osData x)‖ ^ 2 =
          2 * (𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G)) -
            𝔅.ev (boxRefl (spacePos s₀ x : BoxObs G) * boxSpaceTrans s (x : BoxObs G))) := by
      intro s
      rw [spaceOp_embed, spaceOp_embed, ← map_sub, osEmbed_norm_sq]
      have hss : 𝔅.osData.S (spacePos s x) (spacePos s x) =
          𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G)) := spacePos_form 𝔅 s x x
      have hs0 : 𝔅.osData.S (spacePos s₀ x) (spacePos s₀ x) =
          𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G)) := spacePos_form 𝔅 s₀ x x
      have hcross1 : 𝔅.osData.S (spacePos s x) (spacePos s₀ x) =
          𝔅.osData.S (spacePos s₀ x) (spacePos s x) := 𝔅.osData.S_symm _ _
      have hcross2 : 𝔅.osData.S (spacePos s₀ x) (spacePos s x) =
          𝔅.ev (boxRefl (spacePos s₀ x : BoxObs G) * boxSpaceTrans s (x : BoxObs G)) := rfl
      simp only [map_sub, LinearMap.sub_apply, hss, hs0, hcross1, hcross2]
      ring
    simp_rw [hsq]
    have hc := (𝔅.cont_space (x : BoxObs G) (boxRefl (spacePos s₀ x : BoxObs G))).tendsto s₀
    have hval : 𝔅.ev (boxRefl (spacePos s₀ x : BoxObs G) * boxSpaceTrans s₀ (x : BoxObs G)) =
        𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G)) := spacePos_form 𝔅 s₀ x x
    rw [hval] at hc
    have hdiff : Tendsto (fun s : Fin 3 → ℝ ↦
        2 * (𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G)) -
          𝔅.ev (boxRefl (spacePos s₀ x : BoxObs G) * boxSpaceTrans s (x : BoxObs G))))
        (𝓝 s₀) (𝓝 (2 * (𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G)) -
          𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G))))) :=
      ((tendsto_const_nhds (x := 𝔅.ev (boxRefl (x : BoxObs G) * (x : BoxObs G)))).sub hc).const_mul 2
    simpa using hdiff

theorem continuous_cx_spaceOp_apply (ψ : OSHilbertC 𝔅.osData) :
    Continuous (fun s : Fin 3 → ℝ ↦ Cx.map (spaceOp 𝔅 s) ψ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
    ((continuous_spaceOp_apply 𝔅 ψ.re).tendsto s₀)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
    ((continuous_spaceOp_apply 𝔅 ψ.im).tendsto s₀)
  have hsum : Tendsto (fun s : Fin 3 → ℝ ↦
      ‖spaceOp 𝔅 s ψ.re - spaceOp 𝔅 s₀ ψ.re‖ +
        ‖spaceOp 𝔅 s ψ.im - spaceOp 𝔅 s₀ ψ.im‖) (𝓝 s₀) (𝓝 0) := by
    simpa using h1.add h2
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun s ↦ Cx.norm_le_re_add_im (Cx.map (spaceOp 𝔅 s) ψ - Cx.map (spaceOp 𝔅 s₀) ψ)) hsum

/-- Time-zero continuity gives `osRealTime 𝔅.osData 0 = 1` and full unitarity of `osRealTime`. -/
theorem box_osRealTime_zero : osRealTime 𝔅.osData 0 = 1 := by
  refine osRealTime_zero 𝔅.osData fun x ↦ ?_
  have hc : Tendsto (fun ε : ℝ ↦ 𝔅.ev (boxRefl (x : BoxObs G) * boxTrans ε (x : BoxObs G)))
      (𝓝[>] (0 : ℝ)) (𝓝 (𝔅.ev (boxRefl (x : BoxObs G) * boxTrans 0 (x : BoxObs G)))) :=
    ((𝔅.cont_time (x : BoxObs G) (boxRefl (x : BoxObs G))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [boxTrans_zero] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 𝔅.ev (boxRefl (x : BoxObs G) * boxTrans ε (x : BoxObs G)) =
    𝔅.ev (boxRefl (x : BoxObs G) * ((𝔅.osData.shift ε x : boxPos G) : BoxObs G))
  rw [box_posShift_coe 𝔅 (Set.mem_Ioi.mp hε).le]

theorem box_osRealTime_unitary (t : ℝ) :
    star (osRealTime 𝔅.osData t) * osRealTime 𝔅.osData t = 1 ∧
      osRealTime 𝔅.osData t * star (osRealTime 𝔅.osData t) = 1 := by
  rw [osRealTime_star]
  exact ⟨by rw [← osRealTime_add, neg_add_cancel, box_osRealTime_zero],
    by rw [← osRealTime_add, add_neg_cancel, box_osRealTime_zero]⟩

end CarrierHilbert

/-! ### Concrete carriers: `boxSliceCarrier` (every `M ≠ 0`) and `boxVolCarrier` (infinite volume) -/

section ConcreteCarriers

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The finite-torus box carrier datum at base side `M`. -/
def boxSliceCarrier (ha : 0 < a_UV) : BoxCarrierDatum G a_UV ha where
  ev := boxSliceEv C β M ha
  ev_one := by rw [boxSliceEv_apply, map_one]; exact ev_one C β M ha
  ev_sq_nonneg := fun x ↦ by rw [boxSliceEv_apply, map_mul]; exact ev_sq_nonneg C β M ha _
  ev_refl := fun x ↦ by rw [boxSliceEv_apply, boxSliceEv_apply, toObs_boxRefl]; exact ev_refl C β M ha _
  ev_trans := fun t x ↦ by
    rw [boxSliceEv_apply, boxSliceEv_apply, toObs_boxTrans]
    exact ev_trans C β M ha t _
  ev_space := boxSliceEv_spaceTrans C β M ha
  rp := fun hx ↦ by
    rw [boxSliceEv_apply, map_mul, toObs_boxRefl]
    exact ev_rp C β M ha (toObs_mem_posAlg a_UV ha M hx)
  ev_le_of_bdd := abs_boxSliceEv_le_of_isBoxBounded C β M ha
  cont_space := continuous_boxSliceEv_spaceTrans C β M ha
  cont_time := continuous_boxSliceEv_boxTrans C β M ha

/-- **THE INFINITE-VOLUME BOX CARRIER DATUM** (built on `SliceVolumeDatum4D.volDatum`). -/
def boxVolCarrier (ha : 0 < a_UV) : BoxCarrierDatum G a_UV ha where
  ev := boxVolEv C β M ha
  ev_one := by rw [boxVolEv_apply, map_one]; exact evV_one C β M ha
  ev_sq_nonneg := fun x ↦ by rw [boxVolEv_apply, map_mul]; exact evV_sq_nonneg C β M ha _
  ev_refl := fun x ↦ by rw [boxVolEv_apply, boxVolEv_apply, toVObs_boxRefl]; exact evV_refl C β M ha _
  ev_trans := fun t x ↦ by
    rw [boxVolEv_apply, boxVolEv_apply, toVObs_boxTrans]
    exact evV_trans C β M ha t _
  ev_space := boxVolEv_spaceTrans C β M ha
  rp := fun hx ↦ by
    rw [boxVolEv_apply, map_mul, toVObs_boxRefl]
    exact evV_rp C β M ha (toVObs_mem_posV a_UV ha M hx)
  ev_le_of_bdd := abs_boxVolEv_le_of_isBoxBounded C β M ha
  cont_space := continuous_boxVolEv_spaceTrans C β M ha
  cont_time := continuous_boxVolEv_boxTrans C β M ha

/-- `TimeAxisDatum` of box observables at base side `M`. -/
abbrev boxSliceDatum (ha : 0 < a_UV) : TimeAxisDatum :=
  (boxSliceCarrier C β M ha).toTimeAxisDatum

/-- `TimeAxisDatum` of box observables in infinite spatial volume. -/
abbrev boxVolDatum (ha : 0 < a_UV) : TimeAxisDatum :=
  (boxVolCarrier C β M ha).toTimeAxisDatum

end ConcreteCarriers

/-! ## Part 5. Statement 5: Dyadic Slab Operators and Multi-Variable Spacetime Functions -/

section SlabAndFunctions

/-- Dyadic reflection sequence of a slab observable `z` (`T_r = 2^r δ`,
`W_{r+1} = τ_{T_r}(θ W_r · W_r)`). -/
def slabIterObs (𝔗 : TimeAxisDatum) (z : 𝔗.Obs) (δ : ℝ) : ℕ → 𝔗.Obs
  | 0 => z
  | r + 1 =>
      let W := slabIterObs 𝔗 z δ r
      𝔗.trans ((2 : ℝ) ^ r * δ) (𝔗.refl W * W)

lemma slabIterObs_pos_and_cap (𝔗 : TimeAxisDatum) {z : 𝔗.Obs} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : z ∈ 𝔗.Pos) (hcap : 𝔗.trans δ (𝔗.refl z) ∈ 𝔗.Pos) :
    ∀ r : ℕ, slabIterObs 𝔗 z δ r ∈ 𝔗.Pos ∧
      𝔗.trans ((2 : ℝ) ^ r * δ) (𝔗.refl (slabIterObs 𝔗 z δ r)) ∈ 𝔗.Pos
  | 0 => by simpa [slabIterObs] using ⟨hz, hcap⟩
  | r + 1 => by
    obtain ⟨hW, hWcap⟩ := slabIterObs_pos_and_cap 𝔗 hδ hz hcap r
    set W := slabIterObs 𝔗 z δ r
    set T : ℝ := (2 : ℝ) ^ r * δ
    have hT : 0 ≤ T := mul_nonneg (by positivity) hδ
    have hpos1 : 𝔗.trans T (𝔗.refl W * W) ∈ 𝔗.Pos := by
      rw [map_mul]
      exact 𝔗.Pos.mul_mem hWcap (𝔗.trans_pos T hT W hW)
    have hrefl : 𝔗.refl (𝔗.trans T (𝔗.refl W * W)) = 𝔗.trans (-T) (𝔗.refl W * W) := by
      rw [𝔗.refl_trans, map_mul, 𝔗.refl_refl, mul_comm]
    have hcap1 : 𝔗.trans ((2 : ℝ) ^ (r + 1) * δ) (𝔗.refl (𝔗.trans T (𝔗.refl W * W))) ∈ 𝔗.Pos := by
      rw [hrefl, ← 𝔗.trans_add]
      have hexp : (2 : ℝ) ^ (r + 1) * δ + -T = T := by
        show (2 : ℝ) ^ (r + 1) * δ + -((2 : ℝ) ^ r * δ) = (2 : ℝ) ^ r * δ
        rw [pow_succ]
        ring
      rw [hexp]
      exact hpos1
    exact ⟨hpos1, hcap1⟩

/-- **THE DYADIC ITERATED OS SLAB REFLECTION STEP** on any `TimeAxisDatum`. -/
lemma slabIterObs_dyadic_bound (𝔗 : TimeAxisDatum) {z : 𝔗.Obs} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : z ∈ 𝔗.Pos) (hcap : 𝔗.trans δ (𝔗.refl z) ∈ 𝔗.Pos) (y : 𝔗.Pos) :
    ∀ r : ℕ,
      (𝔗.toOSData.S
          ⟨z * 𝔗.trans δ (y : 𝔗.Obs),
            𝔗.Pos.mul_mem hz (𝔗.trans_pos δ hδ _ y.2)⟩
          ⟨z * 𝔗.trans δ (y : 𝔗.Obs),
            𝔗.Pos.mul_mem hz (𝔗.trans_pos δ hδ _ y.2)⟩) ^ (2 ^ r) ≤
        (𝔗.toOSData.S y y) ^ (2 ^ r - 1) *
          𝔗.toOSData.S
            ⟨slabIterObs 𝔗 z δ r * 𝔗.trans ((2 : ℝ) ^ r * δ) (y : 𝔗.Obs),
              𝔗.Pos.mul_mem (slabIterObs_pos_and_cap 𝔗 hδ hz hcap r).1
                (𝔗.trans_pos _ (mul_nonneg (by positivity) hδ) _ y.2)⟩
            ⟨slabIterObs 𝔗 z δ r * 𝔗.trans ((2 : ℝ) ^ r * δ) (y : 𝔗.Obs),
              𝔗.Pos.mul_mem (slabIterObs_pos_and_cap 𝔗 hδ hz hcap r).1
                (𝔗.trans_pos _ (mul_nonneg (by positivity) hδ) _ y.2)⟩ := by
  let X : ℕ → 𝔗.Pos := fun r ↦
    ⟨slabIterObs 𝔗 z δ r * 𝔗.trans ((2 : ℝ) ^ r * δ) (y : 𝔗.Obs),
      𝔗.Pos.mul_mem (slabIterObs_pos_and_cap 𝔗 hδ hz hcap r).1
        (𝔗.trans_pos _ (mul_nonneg (by positivity) hδ) _ y.2)⟩
  have hstep : ∀ r : ℕ, (𝔗.toOSData.S (X r) (X r)) ^ 2 ≤
      𝔗.toOSData.S y y * 𝔗.toOSData.S (X (r + 1)) (X (r + 1)) := by
    intro r
    set W := slabIterObs 𝔗 z δ r
    set T : ℝ := (2 : ℝ) ^ r * δ
    have hid : 𝔗.toOSData.S (X r) (X r) = 𝔗.toOSData.S (X (r + 1)) y := by
      show 𝔗.ev (𝔗.refl (W * 𝔗.trans T (y : 𝔗.Obs)) * (W * 𝔗.trans T (y : 𝔗.Obs))) =
        𝔗.ev (𝔗.refl (𝔗.trans T (𝔗.refl W * W) * 𝔗.trans ((2 : ℝ) ^ (r + 1) * δ) (y : 𝔗.Obs)) *
          (y : 𝔗.Obs))
      rw [← 𝔗.ev_trans (-T) (𝔗.refl (W * 𝔗.trans T (y : 𝔗.Obs)) * (W * 𝔗.trans T (y : 𝔗.Obs)))]
      congr 1
      have h1 : 𝔗.trans (-T) (𝔗.refl (W * 𝔗.trans T (y : 𝔗.Obs)) * (W * 𝔗.trans T (y : 𝔗.Obs))) =
          𝔗.trans (-T) (𝔗.refl W * W) * 𝔗.trans (-T + -T) (𝔗.refl (y : 𝔗.Obs)) *
            𝔗.trans (-T + T) (y : 𝔗.Obs) := by
        simp only [map_mul, 𝔗.refl_trans, ← 𝔗.trans_add]
        ring
      have h2 : 𝔗.refl (𝔗.trans T (𝔗.refl W * W)) = 𝔗.trans (-T) (𝔗.refl W * W) := by
        rw [𝔗.refl_trans, map_mul, 𝔗.refl_refl, mul_comm]
      have h3 : 𝔗.refl (𝔗.trans ((2 : ℝ) ^ (r + 1) * δ) (y : 𝔗.Obs)) =
          𝔗.trans (-T + -T) (𝔗.refl (y : 𝔗.Obs)) := by
        have hexp : -((2 : ℝ) ^ (r + 1) * δ) = -T + -T := by
          dsimp only [T]
          rw [pow_succ]
          ring
        rw [𝔗.refl_trans, hexp]
      rw [h1, neg_add_cancel, 𝔗.trans_zero, map_mul 𝔗.refl, h2, h3]
    rw [hid, mul_comm (𝔗.toOSData.S y y)]
    exact os_cauchy_schwarz 𝔗.toOSData (X (r + 1)) y
  intro r
  have hX0 : (⟨z * 𝔗.trans δ (y : 𝔗.Obs),
      𝔗.Pos.mul_mem hz (𝔗.trans_pos δ hδ _ y.2)⟩ : 𝔗.Pos) = X 0 := by
    apply Subtype.ext
    simp [X, slabIterObs]
  rw [hX0]
  change (𝔗.toOSData.S (X 0) (X 0)) ^ (2 ^ r) ≤
    (𝔗.toOSData.S y y) ^ (2 ^ r - 1) * 𝔗.toOSData.S (X r) (X r)
  induction r with
  | zero => simp
  | succ r ih =>
    have hnn : 0 ≤ (𝔗.toOSData.S (X 0) (X 0)) ^ (2 ^ r) :=
      pow_nonneg (𝔗.toOSData.S_nonneg _) _
    have hsq := pow_le_pow_left₀ hnn ih 2
    have hexp : (2 ^ r - 1) + (2 ^ r - 1) + 1 = 2 ^ (r + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    calc (𝔗.toOSData.S (X 0) (X 0)) ^ (2 ^ (r + 1))
        = ((𝔗.toOSData.S (X 0) (X 0)) ^ (2 ^ r)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ((𝔗.toOSData.S y y) ^ (2 ^ r - 1) * 𝔗.toOSData.S (X r) (X r)) ^ 2 := hsq
      _ = ((𝔗.toOSData.S y y) ^ (2 ^ r - 1)) ^ 2 * (𝔗.toOSData.S (X r) (X r)) ^ 2 :=
          mul_pow _ _ _
      _ ≤ ((𝔗.toOSData.S y y) ^ (2 ^ r - 1)) ^ 2 *
            (𝔗.toOSData.S y y * 𝔗.toOSData.S (X (r + 1)) (X (r + 1))) :=
          mul_le_mul_of_nonneg_left (hstep r) (sq_nonneg _)
      _ = (𝔗.toOSData.S y y) ^ ((2 ^ r - 1) + (2 ^ r - 1) + 1) *
            𝔗.toOSData.S (X (r + 1)) (X (r + 1)) := by
          rw [sq, ← pow_add, ← mul_assoc, ← pow_succ]
      _ = (𝔗.toOSData.S y y) ^ (2 ^ (r + 1) - 1) *
            𝔗.toOSData.S (X (r + 1)) (X (r + 1)) := by rw [hexp]

variable {G : Type} [Group G] [TopologicalSpace G] {a_UV : ℝ} {ha : 0 < a_UV}
  (𝔅 : BoxCarrierDatum G a_UV ha)

/-- Linear map `y ↦ z * boxTrans δ y` on `boxPos G` for `z ∈ boxSlab G δ` (`0 ≤ δ`). -/
def slabPos (z : BoxObs G) (δ : ℝ) (hδ : 0 ≤ δ) (hz : z ∈ boxSlab G δ) :
    boxPos G →ₗ[ℝ] boxPos G where
  toFun y := ⟨z * boxTrans δ (y : BoxObs G),
    (boxPos G).mul_mem (boxSlab_le_boxPos δ hz) (boxTrans_mem_boxPos hδ y.2)⟩
  map_add' y₁ y₂ := Subtype.ext (by
    change z * boxTrans δ ((y₁ : BoxObs G) + (y₂ : BoxObs G)) =
      z * boxTrans δ (y₁ : BoxObs G) + z * boxTrans δ (y₂ : BoxObs G)
    rw [map_add, mul_add])
  map_smul' c y := Subtype.ext (by
    change z * boxTrans δ (c • (y : BoxObs G)) = c • (z * boxTrans δ (y : BoxObs G))
    rw [map_smul, mul_smul_comm])

/-- Concrete dyadic reflection sequence on `BoxObs G` (avoiding `TimeAxisDatum.Obs` projection). -/
def boxSlabIter (z : BoxObs G) (δ : ℝ) : ℕ → BoxObs G
  | 0 => z
  | r + 1 =>
      let W := boxSlabIter z δ r
      boxTrans ((2 : ℝ) ^ r * δ) (boxRefl W * W)

lemma slabIterObs_eq_boxSlabIter (z : BoxObs G) (δ : ℝ) :
    ∀ r : ℕ, (slabIterObs 𝔅.toTimeAxisDatum z δ r : BoxObs G) = boxSlabIter z δ r
  | 0 => rfl
  | r + 1 => by
    have ih := slabIterObs_eq_boxSlabIter z δ r
    let W : BoxObs G := slabIterObs 𝔅.toTimeAxisDatum z δ r
    change boxTrans ((2 : ℝ) ^ r * δ) (boxRefl W * W) =
      boxTrans ((2 : ℝ) ^ r * δ) (boxRefl (boxSlabIter z δ r) * boxSlabIter z δ r)
    rw [show W = boxSlabIter z δ r from ih]

lemma isBoxBounded_boxSlabIter {z : BoxObs G} {Bz : ℝ} (hbz : IsBoxBounded a_UV ha z Bz)
    (δ : ℝ) :
    ∀ r : ℕ, IsBoxBounded a_UV ha (boxSlabIter z δ r) (Bz ^ (2 ^ r))
  | 0 => by simpa [boxSlabIter] using hbz
  | r + 1 => by
    have ih := isBoxBounded_boxSlabIter hbz δ r
    have hprod : IsBoxBounded a_UV ha
        (boxRefl (boxSlabIter z δ r) * boxSlabIter z δ r)
        (Bz ^ (2 ^ r) * Bz ^ (2 ^ r)) := ih.reflTime.mul ih
    have hexp : Bz ^ (2 ^ r) * Bz ^ (2 ^ r) = Bz ^ (2 ^ (r + 1)) := by
      rw [← pow_add, pow_succ]
      ring_nf
    rw [hexp] at hprod
    exact hprod.shiftTime ((2 : ℝ) ^ r * δ)

/-- **THE BOUNDED SLAB OPERATOR ESTIMATE ON `OSHilbert`**: for every `z ∈ boxSlab G δ` (`0 ≤ δ`)
with `IsBoxBounded a_UV ha z Bz`, `D.S (slabPos z δ y) (slabPos z δ y) ≤ Bz^2 * D.S y y`. -/
theorem slab_os_bound {z : BoxObs G} {δ : ℝ} (hδ : 0 ≤ δ) (hz : z ∈ boxSlab G δ) {Bz : ℝ}
    (hbz : IsBoxBounded a_UV ha z Bz) (y : boxPos G) :
    𝔅.osData.S (slabPos z δ hδ hz y) (slabPos z δ hδ hz y) ≤ Bz ^ 2 * 𝔅.osData.S y y := by
  have hz_pos := boxSlab_le_boxPos δ hz
  have hcap := boxSlab_refl_shift hz
  have hdy := slabIterObs_dyadic_bound 𝔅.toTimeAxisDatum hδ hz_pos hcap y
  rcases eq_or_lt_of_le (𝔅.osData.S_nonneg y) with hy0 | hypos
  · have h1 := hdy 1
    change (𝔅.osData.S (slabPos z δ hδ hz y) (slabPos z δ hδ hz y)) ^ (2 ^ 1) ≤
      (𝔅.osData.S y y) ^ (2 ^ 1 - 1) * _ at h1
    simp only [pow_one, Nat.reduceSub, ← hy0, zero_mul] at h1
    have h0 : 𝔅.osData.S (slabPos z δ hδ hz y) (slabPos z δ hδ hz y) = 0 :=
      le_antisymm (by nlinarith [𝔅.osData.S_nonneg (slabPos z δ hδ hz y)])
        (𝔅.osData.S_nonneg _)
    rw [h0, ← hy0, mul_zero]
  · rcases eq_or_lt_of_le hbz.1 with hBz0 | hBzpos
    · obtain ⟨By, hBy⟩ := exists_isBoxBounded ha (y : BoxObs G)
      have h0bdd : IsBoxBounded a_UV ha
          (boxRefl ((slabPos z δ hδ hz y : boxPos G) : BoxObs G) *
            ((slabPos z δ hδ hz y : boxPos G) : BoxObs G))
          ((Bz * By) * (Bz * By)) := by
        have hxy : IsBoxBounded a_UV ha ((slabPos z δ hδ hz y : boxPos G) : BoxObs G) (Bz * By) :=
          hbz.mul (hBy.shiftTime δ)
        exact hxy.reflTime.mul hxy
      have hev := 𝔅.ev_le_of_bdd h0bdd
      rw [← hBz0, zero_mul, zero_mul] at hev
      have h0 : 𝔅.osData.S (slabPos z δ hδ hz y) (slabPos z δ hδ hz y) = 0 :=
        le_antisymm (le_trans (le_abs_self _) hev) (𝔅.osData.S_nonneg _)
      rw [h0, ← hBz0]
      positivity
    · obtain ⟨By, hBy⟩ := exists_isBoxBounded ha (y : BoxObs G)
      have hBpos : 0 < Bz ^ 2 * 𝔅.osData.S y y := mul_pos (pow_pos hBzpos 2) hypos
      let C : ℝ := By ^ 2 / 𝔅.osData.S y y
      have hCnn : 0 ≤ C := div_nonneg (sq_nonneg By) hypos.le
      refine le_of_pow_two_pow_le_mul (𝔅.osData.S_nonneg _) hBpos hCnn fun r ↦ ?_
      have hr := hdy r
      have hWr : IsBoxBounded a_UV ha (boxSlabIter z δ r) (Bz ^ (2 ^ r)) :=
        isBoxBounded_boxSlabIter hbz δ r
      let Xr : BoxObs G :=
        boxSlabIter z δ r * boxTrans ((2 : ℝ) ^ r * δ) (y : BoxObs G)
      have hXr_eq : 𝔅.toTimeAxisDatum.toOSData.S
          ⟨slabIterObs 𝔅.toTimeAxisDatum z δ r *
              𝔅.toTimeAxisDatum.trans ((2 : ℝ) ^ r * δ) (y : BoxObs G),
            (𝔅.toTimeAxisDatum.Pos).mul_mem
              (slabIterObs_pos_and_cap 𝔅.toTimeAxisDatum hδ hz_pos hcap r).1
              (𝔅.toTimeAxisDatum.trans_pos _ (mul_nonneg (by positivity) hδ) _ y.2)⟩
          ⟨slabIterObs 𝔅.toTimeAxisDatum z δ r *
              𝔅.toTimeAxisDatum.trans ((2 : ℝ) ^ r * δ) (y : BoxObs G),
            (𝔅.toTimeAxisDatum.Pos).mul_mem
              (slabIterObs_pos_and_cap 𝔅.toTimeAxisDatum hδ hz_pos hcap r).1
              (𝔅.toTimeAxisDatum.trans_pos _ (mul_nonneg (by positivity) hδ) _ y.2)⟩ =
          𝔅.ev (boxRefl Xr * Xr) := by
        let W : BoxObs G := slabIterObs 𝔅.toTimeAxisDatum z δ r
        change 𝔅.ev (boxRefl (W * boxTrans ((2 : ℝ) ^ r * δ) (y : BoxObs G)) *
          (W * boxTrans ((2 : ℝ) ^ r * δ) (y : BoxObs G))) = 𝔅.ev (boxRefl Xr * Xr)
        rw [show W = boxSlabIter z δ r from slabIterObs_eq_boxSlabIter 𝔅 z δ r]
      have hXr : IsBoxBounded a_UV ha (boxRefl Xr * Xr)
          ((Bz ^ (2 ^ r) * By) * (Bz ^ (2 ^ r) * By)) := by
        have h1 : IsBoxBounded a_UV ha Xr (Bz ^ (2 ^ r) * By) :=
          hWr.mul (hBy.shiftTime _)
        exact h1.reflTime.mul h1
      have hSr : 𝔅.ev (boxRefl Xr * Xr) ≤ (Bz ^ 2) ^ (2 ^ r) * By ^ 2 := by
        have habs := (le_abs_self _).trans (𝔅.ev_le_of_bdd hXr)
        have heq : (Bz ^ (2 ^ r) * By) * (Bz ^ (2 ^ r) * By) = (Bz ^ 2) ^ (2 ^ r) * By ^ 2 := by
          rw [← pow_mul, mul_comm 2 (2 ^ r), pow_mul]
          ring
        rwa [heq] at habs
      have hsplit : (𝔅.osData.S y y) ^ (2 ^ r - 1) * ((Bz ^ 2) ^ (2 ^ r) * By ^ 2) =
          (Bz ^ 2 * 𝔅.osData.S y y) ^ (2 ^ r) * C := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hp : (𝔅.osData.S y y) ^ (2 ^ r) =
            (𝔅.osData.S y y) ^ (2 ^ r - 1) * 𝔅.osData.S y y := by
          rw [← pow_succ, Nat.sub_add_cancel h1]
        rw [mul_pow, hp]
        dsimp only [C]
        field_simp [hypos.ne']
      change (𝔅.osData.S (slabPos z δ hδ hz y) (slabPos z δ hδ hz y)) ^ (2 ^ r) ≤
        (𝔅.osData.S y y) ^ (2 ^ r - 1) * _ at hr
      rw [hXr_eq] at hr
      calc (𝔅.osData.S (slabPos z δ hδ hz y) (slabPos z δ hδ hz y)) ^ (2 ^ r)
          ≤ (𝔅.osData.S y y) ^ (2 ^ r - 1) * 𝔅.ev (boxRefl Xr * Xr) := hr
        _ ≤ (𝔅.osData.S y y) ^ (2 ^ r - 1) * ((Bz ^ 2) ^ (2 ^ r) * By ^ 2) :=
            mul_le_mul_of_nonneg_left hSr (pow_nonneg hypos.le _)
        _ = (Bz ^ 2 * 𝔅.osData.S y y) ^ (2 ^ r) * C := hsplit

/-- **BOUNDED SLAB OPERATOR `slabOp` ON `OSHilbert 𝔅.osData`** (`K_{z, δ} [y] = [z · τ_δ y]`). -/
def slabOp {z : BoxObs G} {δ : ℝ} (hδ : 0 ≤ δ) (hz : z ∈ boxSlab G δ) {Bz : ℝ}
    (hbz : IsBoxBounded a_UV ha z Bz) :
    OSHilbert 𝔅.osData →L[ℝ] OSHilbert 𝔅.osData :=
  osOp 𝔅.osData (slabPos z δ hδ hz) Bz hbz.1 (slab_os_bound 𝔅 hδ hz hbz)

theorem slabOp_embed {z : BoxObs G} {δ : ℝ} (hδ : 0 ≤ δ) (hz : z ∈ boxSlab G δ) {Bz : ℝ}
    (hbz : IsBoxBounded a_UV ha z Bz) (y : boxPos G) :
    slabOp 𝔅 hδ hz hbz (osEmbed 𝔅.osData y) = osEmbed 𝔅.osData (slabPos z δ hδ hz y) :=
  osOp_embed _ _ _ _ _ y

theorem norm_slabOp_le {z : BoxObs G} {δ : ℝ} (hδ : 0 ≤ δ) (hz : z ∈ boxSlab G δ) {Bz : ℝ}
    (hbz : IsBoxBounded a_UV ha z Bz) : ‖slabOp 𝔅 hδ hz hbz‖ ≤ Bz :=
  norm_osOp_le _ _ _ _ _

/-- **SPATIAL COVARIANCE OF `slabOp`**: `U(s) K_{z, δ} U(-s) = K_{boxSpaceTrans s z, δ}`. -/
theorem spaceOp_conj_slabOp (s : Fin 3 → ℝ) {z : BoxObs G} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : z ∈ boxSlab G δ) {Bz : ℝ} (hbz : IsBoxBounded a_UV ha z Bz) :
    spaceOp 𝔅 s * slabOp 𝔅 hδ hz hbz * spaceOp 𝔅 (-s) =
      slabOp 𝔅 hδ (boxSpaceTrans_mem_boxSlab δ s hz) (hbz.shiftSpace s) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun y ↦ ?_
    change spaceOp 𝔅 s (slabOp 𝔅 hδ hz hbz (spaceOp 𝔅 (-s) (osEmbed 𝔅.osData y))) =
      slabOp 𝔅 hδ (boxSpaceTrans_mem_boxSlab δ s hz) (hbz.shiftSpace s) (osEmbed 𝔅.osData y)
    rw [spaceOp_embed, slabOp_embed, spaceOp_embed, slabOp_embed]
    congr 1
    apply Subtype.ext
    show boxSpaceTrans s (z * boxTrans δ (boxSpaceTrans (-s) (y : BoxObs G))) =
      boxSpaceTrans s z * boxTrans δ (y : BoxObs G)
    rw [map_mul, ← boxSpaceTrans_boxTrans (-s) δ, boxSpaceTrans_cancel_neg]

/-! ### Two-point spacetime functions: holomorphy, joint continuity, covariance, positivity, uniqueness -/

/-- Two-point spacetime tube function `⟪[x], E(z) U(s) [y]⟫_ℂ` (`0 ≤ Re z`, `s ∈ ℝ³`). -/
def boxTwoPointTube (x y : boxPos G) (z : ℂ) (s : Fin 3 → ℝ) : ℂ :=
  ⟪Cx.ofReal (osEmbed 𝔅.osData x),
    osEvolve 𝔅.osData z (Cx.map (spaceOp 𝔅 s) (Cx.ofReal (osEmbed 𝔅.osData y)))⟫_ℂ

/-- Real-time Minkowski two-point spacetime function `⟪[x], U_t U(s) [y]⟫_ℂ`. -/
def boxTwoPointWightman (x y : boxPos G) (t : ℝ) (s : Fin 3 → ℝ) : ℂ :=
  boxTwoPointTube 𝔅 x y ⟨0, t⟩ s

theorem differentiableOn_boxTwoPointTube (x y : boxPos G) (s : Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ boxTwoPointTube 𝔅 x y z s) {z : ℂ | 0 < z.re} :=
  (innerSL ℂ (Cx.ofReal (osEmbed 𝔅.osData x))).differentiable.comp_differentiableOn
    ((differentiableOn_osEvolve 𝔅.osData).clm_apply
      (differentiableOn_const (Cx.map (spaceOp 𝔅 s) (Cx.ofReal (osEmbed 𝔅.osData y)))))

theorem continuousOn_boxTwoPointTube (x y : boxPos G) (s : Fin 3 → ℝ) :
    ContinuousOn (fun z : ℂ ↦ boxTwoPointTube 𝔅 x y z s) {z : ℂ | 0 ≤ z.re} :=
  (innerSL ℂ (Cx.ofReal (osEmbed 𝔅.osData x))).continuous.comp_continuousOn
    (continuousOn_osEvolve_apply 𝔅.osData (Cx.map (spaceOp 𝔅 s) (Cx.ofReal (osEmbed 𝔅.osData y))))

theorem continuousOn_boxTwoPointTube_joint (x y : boxPos G) :
    ContinuousOn (fun p : ℂ × (Fin 3 → ℝ) ↦ boxTwoPointTube 𝔅 x y p.1 p.2)
      ({z : ℂ | 0 ≤ z.re} ×ˢ Set.univ) := by
  have harg : ContinuousOn
      (fun p : ℂ × (Fin 3 → ℝ) ↦
        (p.1, Cx.map (spaceOp 𝔅 p.2) (Cx.ofReal (osEmbed 𝔅.osData y))))
      ({z : ℂ | 0 ≤ z.re} ×ˢ Set.univ) :=
    continuous_fst.continuousOn.prodMk
      ((continuous_cx_spaceOp_apply 𝔅 (Cx.ofReal (osEmbed 𝔅.osData y))).comp
        continuous_snd).continuousOn
  have hevo : ContinuousOn
      (fun q : ℂ × OSHilbertC 𝔅.osData ↦ osEvolve 𝔅.osData q.1 q.2)
      ({z : ℂ | 0 ≤ z.re} ×ˢ Set.univ) :=
    continuousOn_evo_apply₂ (osGen_nonneg 𝔅.osData) (osGen_norm_le 𝔅.osData)
  exact (innerSL ℂ (Cx.ofReal (osEmbed 𝔅.osData x))).continuous.comp_continuousOn
    (hevo.comp harg fun p hp ↦ ⟨hp.1, trivial⟩)

theorem boxTwoPointTube_euclidean (x y : boxPos G) {t : ℝ} (ht : 0 < t) (s : Fin 3 → ℝ) :
    boxTwoPointTube 𝔅 x y (t : ℂ) s =
      ((𝔅.ev (boxRefl (x : BoxObs G) * boxTrans t (boxSpaceTrans s (y : BoxObs G))) : ℝ) : ℂ) := by
  unfold boxTwoPointTube
  rw [osEvolve_ofReal 𝔅.osData ht, Cx.map_ofReal, Cx.map_ofReal, Cx.inner_ofReal,
    spaceOp_embed, osSemigroup_embed 𝔅.osData ht.le, osEmbed_inner]
  congr 1
  change 𝔅.ev (boxRefl (x : BoxObs G) *
      ((𝔅.osData.shift t (spacePos s y) : boxPos G) : BoxObs G)) = _
  rw [box_posShift_coe 𝔅 ht.le]
  rfl

theorem boxTwoPointTube_space_covariant (x y : boxPos G) (z : ℂ) (s s₀ : Fin 3 → ℝ) :
    boxTwoPointTube 𝔅 (spacePos s₀ x) y z (s + s₀) = boxTwoPointTube 𝔅 x y z s := by
  unfold boxTwoPointTube
  rw [← spaceOp_embed, ← Cx.map_ofReal, spaceOp_add]
  have hmul : Cx.map (spaceOp 𝔅 s * spaceOp 𝔅 s₀) =
      Cx.map (spaceOp 𝔅 s₀) * Cx.map (spaceOp 𝔅 s) := by
    rw [← spaceOp_add 𝔅 s s₀, add_comm s s₀, spaceOp_add 𝔅 s₀ s, Cx.map_mul]
  have hcomm : osEvolve 𝔅.osData z (Cx.map (spaceOp 𝔅 s * spaceOp 𝔅 s₀)
      (Cx.ofReal (osEmbed 𝔅.osData y))) =
      Cx.map (spaceOp 𝔅 s₀) (osEvolve 𝔅.osData z
        (Cx.map (spaceOp 𝔅 s) (Cx.ofReal (osEmbed 𝔅.osData y)))) := by
    by_cases hz : 0 ≤ z.re
    · have hc := spaceOp_commute_osEvolve 𝔅 s₀ hz
      rw [hmul]
      exact (congrArg (fun T : OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData ↦
        T (Cx.map (spaceOp 𝔅 s) (Cx.ofReal (osEmbed 𝔅.osData y)))) hc).symm
    · have hzpos : ¬ 0 < z.re := not_lt.mpr (le_of_not_ge hz)
      have hev : osEvolve 𝔅.osData z = osRealTime 𝔅.osData z.im := by
        unfold osEvolve evo osRealTime
        rw [ite_eq_right hzpos]
      rw [hev, hmul]
      have hc := spaceOp_commute_osRealTime 𝔅 s₀ z.im
      exact (congrArg (fun T : OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData ↦
        T (Cx.map (spaceOp 𝔅 s) (Cx.ofReal (osEmbed 𝔅.osData y)))) hc).symm
  rw [hcomm]
  set u := Cx.ofReal (osEmbed 𝔅.osData x)
  set v := osEvolve 𝔅.osData z (Cx.map (spaceOp 𝔅 s) (Cx.ofReal (osEmbed 𝔅.osData y)))
  have hadj : ⟪Cx.map (spaceOp 𝔅 s₀) u, Cx.map (spaceOp 𝔅 s₀) v⟫_ℂ =
      ⟪u, (ContinuousLinearMap.adjoint (Cx.map (spaceOp 𝔅 s₀)) * Cx.map (spaceOp 𝔅 s₀)) v⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right _ u (Cx.map (spaceOp 𝔅 s₀) v)).symm
  rw [hadj, ← ContinuousLinearMap.star_eq_adjoint, (cx_spaceOp_unitary 𝔅 s₀).1]
  rfl

/-- **MINKOWSKI POSITIVITY OF `boxTwoPointWightman`** in `(t, s) ∈ ℝ × ℝ³`. -/
theorem boxTwoPointWightman_posDef (x : boxPos G) (n : ℕ) (t : Fin n → ℝ)
    (s : Fin n → (Fin 3 → ℝ)) (ξ : Fin n → ℂ) :
    0 ≤ (∑ p : Fin n, ∑ q : Fin n,
      conj (ξ p) * ξ q * boxTwoPointWightman 𝔅 x x (t q - t p) (s q - s p)).re := by
  let φ : OSHilbertC 𝔅.osData := Cx.ofReal (osEmbed 𝔅.osData x)
  let V : Fin n → OSHilbertC 𝔅.osData :=
    fun p ↦ osRealTime 𝔅.osData (t p) (Cx.map (spaceOp 𝔅 (s p)) φ)
  have hterm : ∀ p q : Fin n,
      boxTwoPointWightman 𝔅 x x (t q - t p) (s q - s p) = ⟪V p, V q⟫_ℂ := by
    intro p q
    unfold boxTwoPointWightman boxTwoPointTube
    rw [osEvolve_imag]
    have hU : osRealTime 𝔅.osData (t q - t p) =
        star (osRealTime 𝔅.osData (t p)) * osRealTime 𝔅.osData (t q) := by
      rw [osRealTime_star, ← osRealTime_add, show -t p + t q = t q - t p by ring]
    have hS : Cx.map (spaceOp 𝔅 (s q - s p)) =
        star (Cx.map (spaceOp 𝔅 (s p))) * Cx.map (spaceOp 𝔅 (s q)) := by
      rw [star_cx_spaceOp, ← Cx.map_mul, ← spaceOp_add, show -s p + s q = s q - s p by abel]
    have hcomm := spaceOp_commute_osRealTime 𝔅 (-s p) (t q)
    have hprod : osRealTime 𝔅.osData (t q - t p)
        (Cx.map (spaceOp 𝔅 (s q - s p)) φ) =
        ContinuousLinearMap.adjoint (Cx.map (spaceOp 𝔅 (s p)))
          (ContinuousLinearMap.adjoint (osRealTime 𝔅.osData (t p)) (V q)) := by
      rw [hU, hS, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        star_cx_spaceOp, osRealTime_star]
      change osRealTime 𝔅.osData (-t p) (osRealTime 𝔅.osData (t q)
          (Cx.map (spaceOp 𝔅 (-s p)) (Cx.map (spaceOp 𝔅 (s q)) φ))) =
        Cx.map (spaceOp 𝔅 (-s p)) (osRealTime 𝔅.osData (-t p)
          (osRealTime 𝔅.osData (t q) (Cx.map (spaceOp 𝔅 (s q)) φ)))
      have hc1 : Cx.map (spaceOp 𝔅 (-s p)) (osRealTime 𝔅.osData (t q) (Cx.map (spaceOp 𝔅 (s q)) φ)) =
          osRealTime 𝔅.osData (t q) (Cx.map (spaceOp 𝔅 (-s p)) (Cx.map (spaceOp 𝔅 (s q)) φ)) :=
        congrArg (fun T : OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData ↦
          T (Cx.map (spaceOp 𝔅 (s q)) φ)) hcomm
      have hc2 : Cx.map (spaceOp 𝔅 (-s p))
          (osRealTime 𝔅.osData (-t p) (osRealTime 𝔅.osData (t q) (Cx.map (spaceOp 𝔅 (s q)) φ))) =
          osRealTime 𝔅.osData (-t p)
            (Cx.map (spaceOp 𝔅 (-s p)) (osRealTime 𝔅.osData (t q) (Cx.map (spaceOp 𝔅 (s q)) φ))) :=
        congrArg (fun T : OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData ↦
          T (osRealTime 𝔅.osData (t q) (Cx.map (spaceOp 𝔅 (s q)) φ)))
          (spaceOp_commute_osRealTime 𝔅 (-s p) (-t p))
      rw [← hc1, hc2]
    rw [hprod, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  have hsum : ∑ p : Fin n, ∑ q : Fin n,
      conj (ξ p) * ξ q * boxTwoPointWightman 𝔅 x x (t q - t p) (s q - s p) =
      ⟪∑ p : Fin n, ξ p • V p, ∑ q : Fin n, ξ q • V q⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, hterm p q, mul_assoc]
  rw [hsum]
  exact inner_self_nonneg (𝕜 := ℂ) (x := ∑ p : Fin n, ξ p • V p)

/-- One-variable holomorphic uniqueness on the closed right half-plane `{z : ℂ | 0 ≤ z.re}`. -/
theorem eq_on_closed_right_half_of_ofReal {F H : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hH : DifferentiableOn ℂ H {z : ℂ | 0 < z.re})
    (hHc : ContinuousOn H {z : ℂ | 0 ≤ z.re})
    (hEucl : ∀ t : ℝ, 0 < t → F (t : ℂ) = H (t : ℂ))
    {z : ℂ} (hz : 0 ≤ z.re) : F z = H z := by
  have hopen : ∀ w : ℂ, 0 < w.re → F w = H w := fun w hw ↦
    eq_of_eq_ofReal_of_differentiableOn hF hH hEucl hw
  let seq : ℕ → ℂ := fun n ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at h0
    have h1 := (tendsto_const_nhds (x := z)).add h0
    rwa [add_zero] at h1
  have hmem : ∀ n : ℕ, 0 < (seq n).re := fun n ↦ by
    show 0 < (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hwithin : Tendsto seq atTop (𝓝[{w : ℂ | 0 ≤ w.re}] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
      (Filter.Eventually.of_forall fun n ↦ (hmem n).le)
  have hL := (hFc z hz).tendsto.comp hwithin
  have hR := (hHc z hz).tendsto.comp hwithin
  have heq : F ∘ seq = H ∘ seq := funext fun n ↦ hopen (seq n) (hmem n)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- **UNIQUENESS OF `boxTwoPointTube`** on `{z | 0 ≤ z.re} × ℝ³` from its Euclidean values. -/
theorem boxTwoPointTube_unique (x y : boxPos G) {F : ℂ → (Fin 3 → ℝ) → ℂ}
    (hF : ∀ s, DifferentiableOn ℂ (fun z ↦ F z s) {z : ℂ | 0 < z.re})
    (hFc : ∀ s, ContinuousOn (fun z ↦ F z s) {z : ℂ | 0 ≤ z.re})
    (hEucl : ∀ (t : ℝ), 0 < t → ∀ s : Fin 3 → ℝ,
      F (t : ℂ) s =
        ((𝔅.ev (boxRefl (x : BoxObs G) * boxTrans t (boxSpaceTrans s (y : BoxObs G))) : ℝ) : ℂ))
    {z : ℂ} (hz : 0 ≤ z.re) (s : Fin 3 → ℝ) :
    F z s = boxTwoPointTube 𝔅 x y z s :=
  eq_on_closed_right_half_of_ofReal (hF s) (hFc s)
    (differentiableOn_boxTwoPointTube 𝔅 x y s)
    (continuousOn_boxTwoPointTube 𝔅 x y s)
    (fun t ht ↦ by rw [hEucl t ht s, boxTwoPointTube_euclidean 𝔅 x y ht s]) hz

/-! ### Multi-variable (`m`-point) spacetime functions via `slabOp` -/

/-- Nested positive-time observable produced by `m` slab insertions `(z_j, δ_j, s_j)` separated by
Euclidean time steps `t_j ≥ 0`. -/
def nestSlab : ∀ (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (hz : ∀ j, z j ∈ boxSlab G (δ j)) (s : Fin m → (Fin 3 → ℝ)) (t : Fin m → ℝ),
    boxPos G → boxPos G
  | 0, _, _, _, _, _, _, y => y
  | m + 1, z, δ, hδ, hz, s, t, y =>
      𝔅.toTimeAxisDatum.posShift (t 0)
        (slabPos (boxSpaceTrans (s 0) (z 0)) (δ 0) (hδ 0)
          (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
          (nestSlab m (fun j ↦ z j.succ) (fun j ↦ δ j.succ) (fun j ↦ hδ j.succ)
            (fun j ↦ hz j.succ) (fun j ↦ s j.succ) (fun j ↦ t j.succ) y))

/-- **STATEMENT 5 (`boxMultiTube`)**: the `m`-point complex-time / spatial-position tube function
of slab observables `(z_j, δ_j)` between the vacuum states. -/
def boxMultiTube (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j))
    (ζ : Fin m → ℂ) (s : Fin m → (Fin 3 → ℝ)) : ℂ :=
  osTube 𝔅.osData m
    (fun j ↦ slabOp 𝔅 (hδ j) (boxSpaceTrans_mem_boxSlab (δ j) (s j) (hz j))
      ((hbz j).shiftSpace (s j)))
    (osVacuum 𝔅.osData) (osVacuum 𝔅.osData) ζ

/-- **STATEMENT 5 (`boxMultiWightman`)**: the `m`-point real-time Wightman spacetime function. -/
def boxMultiWightman (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j))
    (t : Fin m → ℝ) (s : Fin m → (Fin 3 → ℝ)) : ℂ :=
  osWightman 𝔅.osData m
    (fun j ↦ slabOp 𝔅 (hδ j) (boxSpaceTrans_mem_boxSlab (δ j) (s j) (hz j))
      ((hbz j).shiftSpace (s j)))
    (osVacuum 𝔅.osData) (osVacuum 𝔅.osData) t

theorem differentiableOn_boxMultiTube (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j)) (s : Fin m → (Fin 3 → ℝ)) :
    DifferentiableOn ℂ (fun ζ ↦ boxMultiTube 𝔅 m z δ hδ hz Bz hbz ζ s)
      {ζ : Fin m → ℂ | ∀ j, 0 < (ζ j).re} :=
  differentiableOn_osTube 𝔅.osData m _ _ _

theorem continuousOn_boxMultiTube (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j)) (s : Fin m → (Fin 3 → ℝ)) :
    ContinuousOn (fun ζ ↦ boxMultiTube 𝔅 m z δ hδ hz Bz hbz ζ s)
      {ζ : Fin m → ℂ | ∀ j, 0 ≤ (ζ j).re} :=
  continuousOn_osTube 𝔅.osData m _ _ _

theorem tendsto_boxMultiTube_boxMultiWightman (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j)) (t : Fin m → ℝ)
    (s : Fin m → (Fin 3 → ℝ)) :
    Tendsto (fun ε : ℝ ↦ boxMultiTube 𝔅 m z δ hδ hz Bz hbz (fun j ↦ ⟨ε, t j⟩) s)
      (𝓝[>] (0 : ℝ)) (𝓝 (boxMultiWightman 𝔅 m z δ hδ hz Bz hbz t s)) :=
  tendsto_osTube_osWightman 𝔅.osData m _ _ _ t

lemma osMultiStepChain_slab :
    ∀ (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ) (hδ : ∀ j, 0 ≤ δ j)
      (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
      (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j))
      (s : Fin m → (Fin 3 → ℝ)) (t : Fin m → ℝ), (∀ j, 0 ≤ t j) → ∀ y : boxPos G,
      MultiPointOSWightman.osMultiStepChain 𝔅.osData m
        (fun j ↦ slabOp 𝔅 (hδ j) (boxSpaceTrans_mem_boxSlab (δ j) (s j) (hz j))
          ((hbz j).shiftSpace (s j))) t (osEmbed 𝔅.osData y) =
        osEmbed 𝔅.osData (nestSlab 𝔅 m z δ hδ hz s t y)
  | 0, _, _, _, _, _, _, _, _, _, y => rfl
  | m + 1, z, δ, hδ, hz, Bz, hbz, s, t, ht, y => by
    have ih := osMultiStepChain_slab m (fun j ↦ z j.succ) (fun j ↦ δ j.succ)
      (fun j ↦ hδ j.succ) (fun j ↦ hz j.succ) (fun j ↦ Bz j.succ) (fun j ↦ hbz j.succ)
      (fun j ↦ s j.succ) (fun j ↦ t j.succ) (fun j ↦ ht j.succ) y
    show osSemigroup 𝔅.osData (t 0)
      (slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
        ((hbz 0).shiftSpace (s 0))
        (MultiPointOSWightman.osMultiStepChain 𝔅.osData m _ (fun j ↦ t j.succ)
          (osEmbed 𝔅.osData y))) = _
    rw [ih, slabOp_embed, osSemigroup_embed 𝔅.osData (ht 0)]
    rfl

/-- **EUCLIDEAN VALUES OF `boxMultiTube`**: at positive real times `t_j > 0`, `boxMultiTube` is
the exact continuum expectation of the nested shifted observables. -/
theorem boxMultiTube_euclidean (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j))
    (t : Fin m → ℝ) (ht : ∀ j, 0 < t j) (s : Fin m → (Fin 3 → ℝ)) :
    boxMultiTube 𝔅 m z δ hδ hz Bz hbz (fun j ↦ (t j : ℂ)) s =
      ((𝔅.ev ((nestSlab 𝔅 m z δ hδ hz s t 1 : boxPos G) : BoxObs G) : ℝ) : ℂ) := by
  unfold boxMultiTube
  rw [osTube_ofReal 𝔅.osData m _ _ _ t ht]
  congr 1
  show ⟪osEmbed 𝔅.osData 1, MultiPointOSWightman.osMultiStepChain 𝔅.osData m _ t
    (osEmbed 𝔅.osData 1)⟫_ℝ = _
  rw [osMultiStepChain_slab 𝔅 m z δ hδ hz Bz hbz s t (fun j ↦ (ht j).le) 1, osEmbed_inner]
  show 𝔅.ev (boxRefl (1 : BoxObs G) * ((nestSlab 𝔅 m z δ hδ hz s t 1 : boxPos G) : BoxObs G)) = _
  rw [map_one, one_mul]

lemma chain_conj_spaceOp (s₀ : Fin 3 → ℝ) :
    ∀ (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ) (hδ : ∀ j, 0 ≤ δ j)
      (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
      (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j))
      (s : Fin m → (Fin 3 → ℝ)) (ζ : Fin m → ℂ), (∀ j, 0 ≤ (ζ j).re) →
      ∀ ψ : OSHilbertC 𝔅.osData,
      OSRealTime.chain (osGen 𝔅.osData) m
        (fun j ↦ Cx.map (slabOp 𝔅 (hδ j)
          (boxSpaceTrans_mem_boxSlab (δ j) (s j + s₀) (hz j))
          ((hbz j).shiftSpace (s j + s₀)))) ζ (Cx.map (spaceOp 𝔅 s₀) ψ) =
        Cx.map (spaceOp 𝔅 s₀)
          (OSRealTime.chain (osGen 𝔅.osData) m
            (fun j ↦ Cx.map (slabOp 𝔅 (hδ j)
              (boxSpaceTrans_mem_boxSlab (δ j) (s j) (hz j))
              ((hbz j).shiftSpace (s j)))) ζ ψ)
  | 0, _, _, _, _, _, _, _, _, _, ψ => rfl
  | m + 1, z, δ, hδ, hz, Bz, hbz, s, ζ, hζ, ψ => by
    have ih := chain_conj_spaceOp s₀ m (fun j ↦ z j.succ) (fun j ↦ δ j.succ)
      (fun j ↦ hδ j.succ) (fun j ↦ hz j.succ) (fun j ↦ Bz j.succ) (fun j ↦ hbz j.succ)
      (fun j ↦ s j.succ) (fun j ↦ ζ j.succ) (fun j ↦ hζ j.succ) ψ
    have hconj : slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0 + s₀) (hz 0))
        ((hbz 0).shiftSpace (s 0 + s₀)) * spaceOp 𝔅 s₀ =
        spaceOp 𝔅 s₀ * slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
          ((hbz 0).shiftSpace (s 0)) := by
      have hc := spaceOp_conj_slabOp 𝔅 s₀ (hδ 0)
        (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0)) ((hbz 0).shiftSpace (s 0))
      have heq_op : slabOp 𝔅 (hδ 0)
          (boxSpaceTrans_mem_boxSlab (δ 0) s₀ (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0)))
          (((hbz 0).shiftSpace (s 0)).shiftSpace s₀) =
          slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0 + s₀) (hz 0))
            ((hbz 0).shiftSpace (s 0 + s₀)) := by
        refine ContinuousLinearMap.ext fun φ ↦ ?_
        induction φ using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
        | ih q =>
          refine Quotient.inductionOn' q fun y ↦ ?_
          change slabOp 𝔅 _ _ _ (osEmbed 𝔅.osData y) = slabOp 𝔅 _ _ _ (osEmbed 𝔅.osData y)
          rw [slabOp_embed, slabOp_embed]
          congr 1
          apply Subtype.ext
          show boxSpaceTrans s₀ (boxSpaceTrans (s 0) (z 0)) * boxTrans (δ 0) (y : BoxObs G) =
            boxSpaceTrans (s 0 + s₀) (z 0) * boxTrans (δ 0) (y : BoxObs G)
          rw [← boxSpaceTrans_add, add_comm s₀ (s 0)]
      rw [heq_op] at hc
      calc slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0 + s₀) (hz 0))
            ((hbz 0).shiftSpace (s 0 + s₀)) * spaceOp 𝔅 s₀
          = (spaceOp 𝔅 s₀ * slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
              ((hbz 0).shiftSpace (s 0)) * spaceOp 𝔅 (-s₀)) * spaceOp 𝔅 s₀ := by rw [hc]
        _ = spaceOp 𝔅 s₀ * slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
              ((hbz 0).shiftSpace (s 0)) * (spaceOp 𝔅 (-s₀) * spaceOp 𝔅 s₀) := by
              rw [mul_assoc]
        _ = spaceOp 𝔅 s₀ * slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
              ((hbz 0).shiftSpace (s 0)) := by rw [spaceOp_neg_mul, mul_one]
    let opsS : Fin m → OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData :=
      fun j ↦ Cx.map (slabOp 𝔅 (hδ j.succ)
        (boxSpaceTrans_mem_boxSlab (δ j.succ) (s j.succ + s₀) (hz j.succ))
        ((hbz j.succ).shiftSpace (s j.succ + s₀)))
    let ops0 : Fin m → OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData :=
      fun j ↦ Cx.map (slabOp 𝔅 (hδ j.succ)
        (boxSpaceTrans_mem_boxSlab (δ j.succ) (s j.succ) (hz j.succ))
        ((hbz j.succ).shiftSpace (s j.succ)))
    show evo (osGen 𝔅.osData) (ζ 0)
      (Cx.map (slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0 + s₀) (hz 0))
        ((hbz 0).shiftSpace (s 0 + s₀)))
        (OSRealTime.chain (osGen 𝔅.osData) m opsS (fun j ↦ ζ j.succ) (Cx.map (spaceOp 𝔅 s₀) ψ))) =
      Cx.map (spaceOp 𝔅 s₀)
        (evo (osGen 𝔅.osData) (ζ 0)
          (Cx.map (slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
            ((hbz 0).shiftSpace (s 0)))
            (OSRealTime.chain (osGen 𝔅.osData) m ops0 (fun j ↦ ζ j.succ) ψ)))
    rw [show OSRealTime.chain (osGen 𝔅.osData) m opsS (fun j ↦ ζ j.succ) (Cx.map (spaceOp 𝔅 s₀) ψ) =
        Cx.map (spaceOp 𝔅 s₀) (OSRealTime.chain (osGen 𝔅.osData) m ops0 (fun j ↦ ζ j.succ) ψ) from ih]
    have h1 : Cx.map (slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0 + s₀) (hz 0))
          ((hbz 0).shiftSpace (s 0 + s₀)))
        (Cx.map (spaceOp 𝔅 s₀)
          (OSRealTime.chain (osGen 𝔅.osData) m ops0 (fun j ↦ ζ j.succ) ψ)) =
        Cx.map (spaceOp 𝔅 s₀)
          (Cx.map (slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
            ((hbz 0).shiftSpace (s 0)))
            (OSRealTime.chain (osGen 𝔅.osData) m ops0 (fun j ↦ ζ j.succ) ψ)) := by
      have hm := congrArg Cx.map hconj
      rw [Cx.map_mul, Cx.map_mul] at hm
      exact congrArg (fun T : OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData ↦
        T (OSRealTime.chain (osGen 𝔅.osData) m ops0 (fun j ↦ ζ j.succ) ψ)) hm
    rw [h1]
    have hev := spaceOp_commute_osEvolve 𝔅 s₀ (hζ 0)
    exact (congrArg (fun T : OSHilbertC 𝔅.osData →L[ℂ] OSHilbertC 𝔅.osData ↦
      T (Cx.map (slabOp 𝔅 (hδ 0) (boxSpaceTrans_mem_boxSlab (δ 0) (s 0) (hz 0))
        ((hbz 0).shiftSpace (s 0)))
        (OSRealTime.chain (osGen 𝔅.osData) m ops0 (fun j ↦ ζ j.succ) ψ))) hev).symm

/-- **SPATIAL TRANSLATION INVARIANCE OF `boxMultiTube` IN ALL `m` VARIABLES.** -/
theorem boxMultiTube_space_shift (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j))
    {ζ : Fin m → ℂ} (hζ : ∀ j, 0 ≤ (ζ j).re) (s : Fin m → (Fin 3 → ℝ)) (s₀ : Fin 3 → ℝ) :
    boxMultiTube 𝔅 m z δ hδ hz Bz hbz ζ (fun j ↦ s j + s₀) =
      boxMultiTube 𝔅 m z δ hδ hz Bz hbz ζ s := by
  unfold boxMultiTube osTube
  have hvac : Cx.ofReal (osVacuum 𝔅.osData) =
      Cx.map (spaceOp 𝔅 s₀) (Cx.ofReal (osVacuum 𝔅.osData)) := by
    rw [Cx.map_ofReal, spaceOp_vacuum]
  conv_lhs => rw [hvac]
  rw [chain_conj_spaceOp 𝔅 s₀ m z δ hδ hz Bz hbz s ζ hζ (Cx.ofReal (osVacuum 𝔅.osData))]
  set u := Cx.ofReal (osVacuum 𝔅.osData)
  set v := OSRealTime.chain (osGen 𝔅.osData) m _ ζ u
  have hadj : ⟪Cx.map (spaceOp 𝔅 s₀) u, Cx.map (spaceOp 𝔅 s₀) v⟫_ℂ =
      ⟪u, (ContinuousLinearMap.adjoint (Cx.map (spaceOp 𝔅 s₀)) * Cx.map (spaceOp 𝔅 s₀)) v⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right _ u (Cx.map (spaceOp 𝔅 s₀) v)).symm
  rw [hadj, ← ContinuousLinearMap.star_eq_adjoint, (cx_spaceOp_unitary 𝔅 s₀).1]
  rfl

theorem boxMultiWightman_space_shift (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j))
    (t : Fin m → ℝ) (s : Fin m → (Fin 3 → ℝ)) (s₀ : Fin 3 → ℝ) :
    boxMultiWightman 𝔅 m z δ hδ hz Bz hbz t (fun j ↦ s j + s₀) =
      boxMultiWightman 𝔅 m z δ hδ hz Bz hbz t s :=
  boxMultiTube_space_shift 𝔅 m z δ hδ hz Bz hbz (fun _ ↦ le_rfl) s s₀

/-- **`m`-VARIABLE HOLOMORPHIC UNIQUENESS ON THE CLOSED TUBE** (`Re ζ_j ≥ 0`). -/
theorem eq_on_closed_tube_of_euclidean (m : ℕ) {F H : (Fin m → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F {ζ | ∀ j, 0 < (ζ j).re})
    (hFc : ContinuousOn F {ζ | ∀ j, 0 ≤ (ζ j).re})
    (hH : DifferentiableOn ℂ H {ζ | ∀ j, 0 < (ζ j).re})
    (hHc : ContinuousOn H {ζ | ∀ j, 0 ≤ (ζ j).re})
    (hEucl : ∀ t : Fin m → ℝ, (∀ j, 0 < t j) → F (fun j ↦ (t j : ℂ)) = H (fun j ↦ (t j : ℂ)))
    {ζ : Fin m → ℂ} (hζ : ∀ j, 0 ≤ (ζ j).re) : F ζ = H ζ := by
  have hopen_k : ∀ k : ℕ, k ≤ m → ∀ u : Fin m → ℂ, (∀ j, 0 < (u j).re) →
      (∀ j : Fin m, k ≤ j.val → (u j).im = 0) → F u = H u := by
    intro k
    induction k with
    | zero =>
      intro _ u hu him
      have hreal : u = fun j ↦ ((u j).re : ℂ) := by
        funext j
        apply Complex.ext
        · simp
        · simp [him j (Nat.zero_le _)]
      rw [hreal]
      exact hEucl (fun j ↦ (u j).re) hu
    | succ k ih =>
      intro hk u hu him
      have hkm : k < m := Nat.lt_of_succ_le hk
      let idx : Fin m := ⟨k, hkm⟩
      let upd : ℂ → (Fin m → ℂ) := fun w ↦
        (fun j ↦ if j = idx then 0 else u j) + w • (fun j ↦ if j = idx then (1 : ℂ) else 0)
      have hupd_eq : ∀ w : ℂ, upd w = Function.update u idx w := by
        intro w
        funext j
        by_cases hj : j = idx
        · subst hj; simp [upd]
        · simp [upd, hj]
      have hupd_diff : Differentiable ℂ upd :=
        (differentiable_id.smul_const _).const_add _
      have hmaps : Set.MapsTo upd {w : ℂ | 0 < w.re} {v : Fin m → ℂ | ∀ j, 0 < (v j).re} := by
        intro w hw j
        rw [hupd_eq]
        by_cases hj : j = idx
        · subst hj; simpa using hw
        · simpa [hj] using hu j
      have hf1 : DifferentiableOn ℂ (F ∘ upd) {w : ℂ | 0 < w.re} :=
        hF.comp hupd_diff.differentiableOn hmaps
      have hg1 : DifferentiableOn ℂ (H ∘ upd) {w : ℂ | 0 < w.re} :=
        hH.comp hupd_diff.differentiableOn hmaps
      have hreal_step : ∀ t : ℝ, 0 < t → (F ∘ upd) (t : ℂ) = (H ∘ upd) (t : ℂ) := by
        intro t ht
        apply ih (Nat.le_of_lt hkm) (upd (t : ℂ)) (hmaps ht)
        intro j hj
        rw [hupd_eq]
        by_cases hji : j = idx
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          have hne : j.val ≠ k := fun hval ↦ hji (Fin.ext hval)
          exact him j (by omega)
      have hval := eq_of_eq_ofReal_of_differentiableOn hf1 hg1 hreal_step (hu idx)
      have hself : upd (u idx) = u := by rw [hupd_eq, Function.update_eq_self]
      simpa only [Function.comp_apply, hself] using hval
  have hopen : ∀ u : Fin m → ℂ, (∀ j, 0 < (u j).re) → F u = H u := fun u hu ↦
    hopen_k m le_rfl u hu (fun j hj ↦ absurd hj (Nat.not_le_of_lt j.isLt))
  let seq : ℕ → (Fin m → ℂ) := fun n j ↦ ζ j + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq : Tendsto seq atTop (𝓝 ζ) := by
    rw [tendsto_pi_nhds]
    intro j
    have hc : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at hc
    have h1 := (tendsto_const_nhds (x := ζ j)).add hc
    rwa [add_zero] at h1
  have hmem : ∀ n : ℕ, ∀ j : Fin m, 0 < (seq n j).re := fun n j ↦ by
    show 0 < (ζ j + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hζ j]
  have hwithin : Tendsto seq atTop (𝓝[{v : Fin m → ℂ | ∀ j, 0 ≤ (v j).re}] ζ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
      (Filter.Eventually.of_forall fun n j ↦ (hmem n j).le)
  have hL := (hFc ζ hζ).tendsto.comp hwithin
  have hR := (hHc ζ hζ).tendsto.comp hwithin
  have heq : F ∘ seq = H ∘ seq := funext fun n ↦ hopen (seq n) (hmem n)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- **STATEMENT 5 (UNIQUENESS OF `boxMultiTube` IN ALL `m` VARIABLES)**: `boxMultiTube` (and hence
its real-time boundary value `boxMultiWightman`) is uniquely determined on `{ζ | ∀ j, 0 ≤ Re ζ_j}`
by its values at positive Euclidean times. -/
theorem boxMultiTube_unique (m : ℕ) (z : Fin m → BoxObs G) (δ : Fin m → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (hz : ∀ j, z j ∈ boxSlab G (δ j)) (Bz : Fin m → ℝ)
    (hbz : ∀ j, IsBoxBounded a_UV ha (z j) (Bz j)) (s : Fin m → (Fin 3 → ℝ))
    {F : (Fin m → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F {ζ | ∀ j, 0 < (ζ j).re})
    (hFc : ContinuousOn F {ζ | ∀ j, 0 ≤ (ζ j).re})
    (hEucl : ∀ t : Fin m → ℝ, (∀ j, 0 < t j) →
      F (fun j ↦ (t j : ℂ)) =
        ((𝔅.ev ((nestSlab 𝔅 m z δ hδ hz s t 1 : boxPos G) : BoxObs G) : ℝ) : ℂ))
    {ζ : Fin m → ℂ} (hζ : ∀ j, 0 ≤ (ζ j).re) :
    F ζ = boxMultiTube 𝔅 m z δ hδ hz Bz hbz ζ s :=
  eq_on_closed_tube_of_euclidean m hF hFc
    (differentiableOn_boxMultiTube 𝔅 m z δ hδ hz Bz hbz s)
    (continuousOn_boxMultiTube 𝔅 m z δ hδ hz Bz hbz s)
    (fun t ht ↦ by rw [hEucl t ht, boxMultiTube_euclidean 𝔅 m z δ hδ hz Bz hbz t ht s]) hζ

end SlabAndFunctions

/-! ## Part 6. Statement 6: Mass Gap Inheritance and SU(2) Along `lastColdSchedule M` -/

section MassGapAndSU2

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

local instance instNeZeroTwoPowMul (r N : ℕ) [NeZero N] : NeZero (2 ^ r * N) :=
  ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne N)⟩

/-- If the rungs of the base `M` are cold along `β`, `boxSliceCarrier` at every volume level `2^r M`
has the mass gap `(13/80)/(M a_UV)`. -/
theorem boxSliceDatum_gap (ha : 0 < a_UV) (r : ℕ)
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1 / 80) :
    OSHasMassGap (boxSliceCarrier C β (2 ^ r * M) ha).osData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  have hsrc := slice_gap_every_volume C β M ha r hcold
  refine gap_of_contraction (boxSliceDatum C β (2 ^ r * M) ha) hsrc.1 fun x hx t ht ↦ ?_
  let x' : BoxObs G := x
  have hx' : x' ∈ boxPos G := hx
  have hc : |ev C β (2 ^ r * M) ha (reflAlg (toObs a_UV ha (2 ^ r * M) x') *
        transAlg t (toObs a_UV ha (2 ^ r * M) x')) -
      (ev C β (2 ^ r * M) ha (toObs a_UV ha (2 ^ r * M) x')) ^ 2| ≤
      (ev C β (2 ^ r * M) ha (reflAlg (toObs a_UV ha (2 ^ r * M) x') *
          toObs a_UV ha (2 ^ r * M) x') -
        (ev C β (2 ^ r * M) ha (toObs a_UV ha (2 ^ r * M) x')) ^ 2) *
      Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t) :=
    contraction_of_gap (sliceDatum C β (2 ^ r * M) ha) hsrc
      (toObs_mem_posAlg a_UV ha (2 ^ r * M) hx') ht
  change |boxSliceEv C β (2 ^ r * M) ha (boxRefl x' * boxTrans t x') -
      (boxSliceEv C β (2 ^ r * M) ha x') ^ 2| ≤
    (boxSliceEv C β (2 ^ r * M) ha (boxRefl x' * x') -
      (boxSliceEv C β (2 ^ r * M) ha x') ^ 2) *
      Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t)
  rw [boxSliceEv_apply, boxSliceEv_apply, boxSliceEv_apply,
    map_mul (toObs a_UV ha (2 ^ r * M)), map_mul (toObs a_UV ha (2 ^ r * M)),
    toObs_boxRefl, toObs_boxTrans]
  exact hc

/-- If the rungs of the base `M` are cold along `β`, the infinite-volume carrier `boxVolCarrier` has
the mass gap `(13/80)/(M a_UV)`. -/
theorem boxVolDatum_gap (ha : 0 < a_UV)
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1 / 80) :
    OSHasMassGap (boxVolCarrier C β M ha).osData ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  have hsrc := volDatum_gap C β M ha hcold
  refine gap_of_contraction (boxVolDatum C β M ha) hsrc.1 fun x hx t ht ↦ ?_
  let x' : BoxObs G := x
  have hx' : x' ∈ boxPos G := hx
  have hc : |evV C β M ha (reflV (toVObs a_UV ha M x') * transV t (toVObs a_UV ha M x')) -
      (evV C β M ha (toVObs a_UV ha M x')) ^ 2| ≤
      (evV C β M ha (reflV (toVObs a_UV ha M x') * toVObs a_UV ha M x') -
        (evV C β M ha (toVObs a_UV ha M x')) ^ 2) *
      Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t) :=
    contraction_of_gap (volDatum C β M ha) hsrc (toVObs_mem_posV a_UV ha M hx') ht
  change |boxVolEv C β M ha (boxRefl x' * boxTrans t x') - (boxVolEv C β M ha x') ^ 2| ≤
    (boxVolEv C β M ha (boxRefl x' * x') - (boxVolEv C β M ha x') ^ 2) *
      Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t)
  rw [boxVolEv_apply, boxVolEv_apply, boxVolEv_apply,
    map_mul (toVObs a_UV ha M), map_mul (toVObs a_UV ha M),
    toVObs_boxRefl, toVObs_boxTrans]
  exact hc

/-- **STATEMENT 6 (FINITE TORUS `2^r M`, UNCONDITIONAL FOR SU(2))**: along `lastColdSchedule M`,
`boxSliceCarrier` has the mass gap `(13/80)/(M a_UV)`. -/
theorem su2_boxSliceDatum_hasMassGap (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) (r : ℕ) :
    OSHasMassGap (boxSliceCarrier su2GaugeCarrier (lastColdSchedule M) (2 ^ r * M) ha).osData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  boxSliceDatum_gap su2GaugeCarrier (lastColdSchedule M) M ha r
    (fun m ↦ cold_along_lastColdSchedule (NeZero.pos M) m)

/-- **STATEMENT 6 (INFINITE SPATIAL VOLUME, UNCONDITIONAL FOR SU(2))**: along `lastColdSchedule M`,
`boxVolCarrier` has the mass gap `(13/80)/(M a_UV)`. -/
theorem su2_boxVolDatum_hasMassGap (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (boxVolCarrier su2GaugeCarrier (lastColdSchedule M) M ha).osData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  boxVolDatum_gap su2GaugeCarrier (lastColdSchedule M) M ha
    (fun m ↦ cold_along_lastColdSchedule (NeZero.pos M) m)

/-- General Hilbert/spacetime package for any `BoxCarrierDatum` with a mass gap `Δ`. -/
theorem boxCarrier_capstone {G' : Type} [Group G'] [TopologicalSpace G'] {a : ℝ} {ha : 0 < a}
    (𝔅 : BoxCarrierDatum G' a ha) {Δ : ℝ} (hgap : OSHasMassGap 𝔅.osData Δ) :
    OSHasMassGap 𝔅.osData Δ ∧
    osRealTime 𝔅.osData 0 = 1 ∧
    (∀ s s' : Fin 3 → ℝ, spaceOp 𝔅 (s + s') = spaceOp 𝔅 s * spaceOp 𝔅 s') ∧
    (∀ ψ : OSHilbert 𝔅.osData, Continuous (fun s : Fin 3 → ℝ ↦ spaceOp 𝔅 s ψ)) ∧
    (∀ (s : Fin 3 → ℝ) (t : ℝ),
      Cx.map (spaceOp 𝔅 s) * osRealTime 𝔅.osData t =
        osRealTime 𝔅.osData t * Cx.map (spaceOp 𝔅 s)) ∧
    (∀ {ψ : OSHilbertC 𝔅.osData}, ⟪osVacuumC 𝔅.osData, ψ⟫_ℂ = 0 →
      ∀ {z : ℂ}, 0 < z.re → ‖osEvolve 𝔅.osData z ψ‖ ≤ Real.exp (-Δ * z.re) * ‖ψ‖) :=
  ⟨hgap, box_osRealTime_zero 𝔅, spaceOp_add 𝔅, continuous_spaceOp_apply 𝔅,
    spaceOp_commute_osRealTime 𝔅, fun {_} hψ {_} hz ↦
      norm_osEvolve_apply_le_of_gap 𝔅.osData (fun {_} ht φ hφ ↦ (hgap.2.1 ht φ hφ).1) hψ hz⟩

/-- **STATEMENT 6 CAPSTONE FOR SU(2) IN INFINITE SPATIAL VOLUME** (`boxVolCarrier` along
`lastColdSchedule M`): mass gap `(13/80)/(M a_UV)`, unitary real-time evolution, strongly
continuous unitary `ℝ³` space-translation group fixing the vacuum and commuting with real and
complex time evolution, and exponential tube contraction on the vacuum's orthogonal complement. -/
theorem su2_boxVolDatum_capstone (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    let 𝔅 := boxVolCarrier su2GaugeCarrier (lastColdSchedule M) M ha
    let Δ : ℝ := (13 / 80 : ℝ) / ((M : ℝ) * a_UV)
    OSHasMassGap 𝔅.osData Δ ∧
    osRealTime 𝔅.osData 0 = 1 ∧
    (∀ s s' : Fin 3 → ℝ, spaceOp 𝔅 (s + s') = spaceOp 𝔅 s * spaceOp 𝔅 s') ∧
    (∀ ψ : OSHilbert 𝔅.osData, Continuous (fun s : Fin 3 → ℝ ↦ spaceOp 𝔅 s ψ)) ∧
    (∀ (s : Fin 3 → ℝ) (t : ℝ),
      Cx.map (spaceOp 𝔅 s) * osRealTime 𝔅.osData t =
        osRealTime 𝔅.osData t * Cx.map (spaceOp 𝔅 s)) ∧
    (∀ {ψ : OSHilbertC 𝔅.osData}, ⟪osVacuumC 𝔅.osData, ψ⟫_ℂ = 0 →
      ∀ {z : ℂ}, 0 < z.re → ‖osEvolve 𝔅.osData z ψ‖ ≤ Real.exp (-Δ * z.re) * ‖ψ‖) :=
  boxCarrier_capstone (boxVolCarrier su2GaugeCarrier (lastColdSchedule M) M ha)
    (su2_boxVolDatum_hasMassGap M ha)

/-- **THE ZERO-SCHEDULE CONTROL ON `boxVolCarrier`**: along `β ≡ 0`, `boxVolCarrier` satisfies the
same gap statement while carrying zero connected correlation across every positive time `t > 0`. -/
theorem su2_boxVolDatum_trivial_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (boxVolCarrier su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha).osData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      ∀ {x : BoxObs SU2Group}, x ∈ boxPos SU2Group → ∀ {t : ℝ}, 0 < t →
        boxVolEv su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (boxRefl x * boxTrans t x) =
          (boxVolEv su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x) ^ 2 := by
  refine ⟨boxVolDatum_gap su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha
    (fun m ↦ by rw [swapDefect4D_beta_zero]; norm_num), fun {x} hx {t} ht ↦ ?_⟩
  rw [boxVolEv_apply, boxVolEv_apply, map_mul, toVObs_boxRefl, toVObs_boxTrans]
  exact su2_volDatum_trivial_zero_schedule M ha (toVObs_mem_posV a_UV ha M hx) ht

end MassGapAndSU2

end

end Aperanton.SliceBoxFields4D

#print axioms Aperanton.SliceBoxFields4D.spatialPlaqFamily
#print axioms Aperanton.SliceBoxFields4D.rectBox_same_sliceSym
#print axioms Aperanton.SliceBoxFields4D.rectBox_shifted_ne
#print axioms Aperanton.SliceBoxFields4D.no_obs_map_shifts_boxes
#print axioms Aperanton.SliceBoxFields4D.toObs_period
#print axioms Aperanton.SliceBoxFields4D.boxSliceEv_spaceTrans
#print axioms Aperanton.SliceBoxFields4D.boxVolEv_spaceTrans
#print axioms Aperanton.SliceBoxFields4D.continuous_boxSliceEv_spaceTrans
#print axioms Aperanton.SliceBoxFields4D.continuous_boxVolEv_spaceTrans
#print axioms Aperanton.SliceBoxFields4D.continuous_spaceOp_apply
#print axioms Aperanton.SliceBoxFields4D.slab_os_bound
#print axioms Aperanton.SliceBoxFields4D.spaceOp_conj_slabOp
#print axioms Aperanton.SliceBoxFields4D.boxTwoPointWightman_posDef
#print axioms Aperanton.SliceBoxFields4D.boxTwoPointTube_unique
#print axioms Aperanton.SliceBoxFields4D.boxMultiTube_euclidean
#print axioms Aperanton.SliceBoxFields4D.boxMultiTube_space_shift
#print axioms Aperanton.SliceBoxFields4D.boxMultiTube_unique
#print axioms Aperanton.SliceBoxFields4D.su2_boxSliceDatum_hasMassGap
#print axioms Aperanton.SliceBoxFields4D.su2_boxVolDatum_hasMassGap
#print axioms Aperanton.SliceBoxFields4D.su2_boxVolDatum_capstone
#print axioms Aperanton.SliceBoxFields4D.su2_boxVolDatum_trivial_zero_schedule
