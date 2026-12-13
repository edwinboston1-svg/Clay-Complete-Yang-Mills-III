/-
  Aperanton/SwapDefectEverySide.lean -- ΠΑΝΠΛΕΥΡΟΝ (`panpleuron`): THE SWAP DEFECT AT EVERY SIDE.

  Serves: `DOCS/III-PANPLEURON-THE-SWAP-DEFECT-AT-EVERY-SIDE.md`.

  WHAT IT PROVES.  Four dimensions; every compact group `G`; every continuous unitary
  representation `R`; every real coupling `β`; `A = swapDefect4D G (charPlaq G R)`.
    1. `swapDefect4D_side_comparison`:  `m^3 * A β N ≤ 22 * N^3 * A β m`   for `0 < m ≤ N`.
    2. `swapDefect4D_le_176`:           `A β N ≤ 176 * A β m`              for `m ≤ N ≤ 2 m`.
    3. `cold_all_sides`:  `A β n ≤ 1/80` and `64 n ≤ N` give `A β N ≤ 1/80`: EVERY side, where the
       doubling law of `InterfaceICrit` reaches the sides `2^k n` only.
       `hot_of_hot_larger_side` is its contrapositive; `carrier_side_comparison`,
       `carrier_cold_all_sides`, `su2_cold_all_sides` are the same for a gauge carrier and for
       the SU(2) carrier of the crown.
    4. `cold_every_side_strong_coupling`:  `15360 dim β ≤ 1` and `64 ≤ N` give `A β N ≤ 1/80`;
       for the SU(2) carrier of the crown (`su2_cold_every_side_strong_coupling`,
       `su2_cold_side_clause_bounded_band`): every `β ≤ 1/30720` and every `N ≥ 64`.

  HOW.  In each of the four directions the logarithm of the partition function, as a function `F`
  of that side, obeys three laws (`BoxLaws`):
      norm :  a * F(a') ≤ a' * F(a)                    (a ≤ a')
      exch :  F(n+p) + F(n+r) ≤ F(n) + F(n+p+r)
      mult :  k * F(2a) ≤ F(k a) + k * F(a).
  At a truncation degree they are read off `Z = λ₀^a Σ_i q_i^a`, `0 ≤ q_i ≤ 1` (the positive
  semidefinite transfer matrix `gramSlice`); they are volume-neutral, so the limit of
  `tendsto_polyPartition4D` keeps them (`axis_ineqs`).  With the symmetry of the axes
  (`wilsonPartition4D_perm_axes`) they give `side_comparison_abstract`: the defect does not
  increase in its own side, a transverse side `b → b'` costs at most the factor `b'/b`, and the
  eight dyadic defects that three such steps leave are at most `1, 1, 1, 1, 3, 3, 3, 9` times
  `A β m`.  The tools are classical (transfer-matrix positivity, log-convexity of power sums):
  `W = 0`, no novelty is claimed.

  WHAT IT REFUSES.  These are laws at ONE coupling, of the same kind as the doubling law.  They
  hold for every compact group (`ℤ₂`, `Q₈`, `U(1)`, in every phase); so they cannot say, and do not
  say, how the cold side moves with `β`.  The band of item 4 is BOUNDED.  The cold-side envelope
  (every `β ≥ β₀` and every `N ≥ M exp(c (β - β₀))`) is NOT proved here and no term of
  `ContinuumRungBridge4D.ColdWithARate` is constructed.  The crossover is open.

  The Lipschitz bound of the defect in the coupling is not repeated here: it is
  `Aperanton.Psychrotes.swapDefect4D_lipschitz` of `ColdSetStructure4D.lean`.

  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.W9TheoremW
import Aperanton.NonPerturbativeCrossoverBase
import Aperanton.ClayYangMillsDefs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

open Finset Filter Topology MeasureTheory

namespace Aperanton.SwapDefectEverySide

open Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## 1. Power sums of non-negative numbers -/

/-- Two-point exchange inequality: `(x^p - y^p)(x^r - y^r) ≥ 0`. -/
theorem pow_exchange_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n p r : ℕ) :
    x ^ (n + p) * y ^ (n + r) + y ^ (n + p) * x ^ (n + r) ≤
      x ^ n * y ^ (n + p + r) + y ^ n * x ^ (n + p + r) := by
  have hprod : 0 ≤ (x ^ p - y ^ p) * (x ^ r - y ^ r) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ hx h p)) (sub_nonpos.mpr (pow_le_pow_left₀ hx h r))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ hy h p)) (sub_nonneg.mpr (pow_le_pow_left₀ hy h r))
  have hxy : 0 ≤ x ^ n * y ^ n := mul_nonneg (pow_nonneg hx n) (pow_nonneg hy n)
  have hmul := mul_nonneg hxy hprod
  simp only [pow_add]
  nlinarith [hmul]

/-- Exchange inequality for power sums: `w(n+p) w(n+r) ≤ w(n) w(n+p+r)`. -/
theorem powerSum_exchange {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (n p r : ℕ) :
    (∑ i, q i ^ (n + p)) * (∑ i, q i ^ (n + r)) ≤
      (∑ i, q i ^ n) * (∑ i, q i ^ (n + p + r)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hL : (∑ i, ∑ j, q i ^ (n + p) * q j ^ (n + r)) =
      ∑ i, ∑ j, q j ^ (n + p) * q i ^ (n + r) := Finset.sum_comm
  have hR : (∑ i, ∑ j, q i ^ n * q j ^ (n + p + r)) =
      ∑ i, ∑ j, q j ^ n * q i ^ (n + p + r) := Finset.sum_comm
  have h2 : (∑ i, ∑ j, q i ^ (n + p) * q j ^ (n + r)) +
      (∑ i, ∑ j, q j ^ (n + p) * q i ^ (n + r)) ≤
      (∑ i, ∑ j, q i ^ n * q j ^ (n + p + r)) + (∑ i, ∑ j, q j ^ n * q i ^ (n + p + r)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ pow_exchange_two (hq i) (hq j) n p r
  linarith

/-- The logarithm of a normalised power sum (`0 ≤ q ≤ 1`, one `q` equal to `1`) is non-negative,
antitone, and obeys the exchange law. -/
theorem log_powerSum_structure {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) (i₀ : ι) (hi₀ : q i₀ = 1) :
    (∀ n : ℕ, 1 ≤ ∑ i, q i ^ n) ∧
    (∀ n n' : ℕ, n ≤ n' → Real.log (∑ i, q i ^ n') ≤ Real.log (∑ i, q i ^ n)) ∧
    (∀ n p r : ℕ, Real.log (∑ i, q i ^ (n + p)) + Real.log (∑ i, q i ^ (n + r)) ≤
        Real.log (∑ i, q i ^ n) + Real.log (∑ i, q i ^ (n + p + r))) := by
  have hge : ∀ n : ℕ, 1 ≤ ∑ i, q i ^ n := by
    intro n
    have h1 : q i₀ ^ n ≤ ∑ i, q i ^ n :=
      Finset.single_le_sum (f := fun i ↦ q i ^ n) (fun i _ ↦ pow_nonneg (hq0 i) n)
        (Finset.mem_univ i₀)
    rw [hi₀, one_pow] at h1
    exact h1
  have hpos : ∀ n : ℕ, 0 < ∑ i, q i ^ n := fun n ↦ lt_of_lt_of_le one_pos (hge n)
  refine ⟨hge, ?_, ?_⟩
  · intro n n' hnn'
    refine Real.log_le_log (hpos n') ?_
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_of_le_one (hq0 i) (hq1 i) hnn'
  · intro n p r
    have h := Real.log_le_log (mul_pos (hpos (n + p)) (hpos (n + r)))
      (powerSum_exchange q hq0 n p r)
    rwa [Real.log_mul (hpos _).ne' (hpos _).ne', Real.log_mul (hpos _).ne' (hpos _).ne'] at h

/-! ## 2. The abstract side comparison -/

section Abstract

/-- The laws of a box free energy `F a b c d` (the logarithm of a partition function on the
periodic box of sides `a, b, c, d`) used by the side comparison: full symmetry under permutations
of the sides, and three laws in the first side. -/
structure BoxLaws (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  s01 : ∀ a b c d : ℕ, F a b c d = F b a c d
  s12 : ∀ a b c d : ℕ, F a b c d = F a c b d
  s23 : ∀ a b c d : ℕ, F a b c d = F a b d c
  norm : ∀ a a' b c d : ℕ, 0 < a → a ≤ a' → (a : ℝ) * F a' b c d ≤ (a' : ℝ) * F a b c d
  exch : ∀ n p r b c d : ℕ, 0 < n →
    F (n + p) b c d + F (n + r) b c d ≤ F n b c d + F (n + p + r) b c d
  mult : ∀ a k b c d : ℕ, 0 < a → 0 < k →
    (k : ℝ) * F (2 * a) b c d ≤ F (k * a) b c d + (k : ℝ) * F a b c d

/-- The doubling defect in the first side: `2 F(a; b, c, d) - F(2a; b, c, d)`. -/
def dfc (F : ℕ → ℕ → ℕ → ℕ → ℝ) (a b c d : ℕ) : ℝ := 2 * F a b c d - F (2 * a) b c d

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem dfc_nonneg (h : BoxLaws F) {a : ℕ} (ha : 0 < a) (b c d : ℕ) : 0 ≤ dfc F a b c d := by
  have h1 := h.norm a (2 * a) b c d ha (by omega)
  have har : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  unfold dfc
  push_cast at h1
  have h2 : (a : ℝ) * 0 ≤ (a : ℝ) * (2 * F a b c d - F (2 * a) b c d) := by nlinarith [h1]
  exact le_of_mul_le_mul_left h2 har

/-- The defect does not increase when its own side grows. -/
theorem dfc_anti (h : BoxLaws F) {a a' : ℕ} (ha : 0 < a) (haa' : a ≤ a') (b c d : ℕ) :
    dfc F a' b c d ≤ dfc F a b c d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le haa'
  have h1 := h.exch a t a b c d ha
  have h2 := h.exch a t (a + t) b c d ha
  have e1 : a + a = 2 * a := by ring
  have e2 : a + t + a = a + (a + t) := by ring
  have e3 : a + t + (a + t) = 2 * (a + t) := by ring
  rw [e1, e2] at h1
  rw [e3] at h2
  unfold dfc
  linarith

theorem dfc_s12 (h : BoxLaws F) (a b c d : ℕ) : dfc F a b c d = dfc F a c b d := by
  unfold dfc
  rw [h.s12 a b c d, h.s12 (2 * a) b c d]

theorem dfc_s23 (h : BoxLaws F) (a b c d : ℕ) : dfc F a b c d = dfc F a b d c := by
  unfold dfc
  rw [h.s23 a b c d, h.s23 (2 * a) b c d]

theorem norm1 (h : BoxLaws F) (a : ℕ) {b b' : ℕ} (hb : 0 < b) (hbb' : b ≤ b') (c d : ℕ) :
    (b : ℝ) * F a b' c d ≤ (b' : ℝ) * F a b c d := by
  rw [h.s01 a b' c d, h.s01 a b c d]
  exact h.norm b b' a c d hb hbb'

theorem mult1 (h : BoxLaws F) (a : ℕ) {b k : ℕ} (hb : 0 < b) (hk : 0 < k) (c d : ℕ) :
    (k : ℝ) * F a (2 * b) c d ≤ F a (k * b) c d + (k : ℝ) * F a b c d := by
  rw [h.s01 a (2 * b) c d, h.s01 a (k * b) c d, h.s01 a b c d]
  exact h.mult b k a c d hb hk

/-- Doubling one transverse side: `D(a; 2b, c, d) ≤ 2 D(a; b, c, d) + D(b; 2a, c, d)`. -/
theorem dfc_double_transverse (h : BoxLaws F) (a : ℕ) {b : ℕ} (hb : 0 < b) (c d : ℕ) :
    dfc F a (2 * b) c d ≤ 2 * dfc F a b c d + dfc F b (2 * a) c d := by
  have hnn := dfc_nonneg h hb a c d
  unfold dfc at hnn ⊢
  rw [h.s01 b a c d, h.s01 (2 * b) a c d] at hnn
  rw [h.s01 b (2 * a) c d, h.s01 (2 * b) (2 * a) c d]
  linarith

/-- Enlarging one transverse side from `b` to any `b' ≥ b` costs at most the factor `b'/b`:
`b * D(a; b', c, d) ≤ b' * (D(a; b, c, d) + D(b; 2a, c, d))`. -/
theorem dfc_transverse_growth (h : BoxLaws F) (a : ℕ) {b b' : ℕ} (hb : 0 < b) (hbb' : b ≤ b')
    (c d : ℕ) :
    (b : ℝ) * dfc F a b' c d ≤ (b' : ℝ) * (dfc F a b c d + dfc F b (2 * a) c d) := by
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb'
  have hb'r : (0 : ℝ) < b' := Nat.cast_pos.mpr hb'
  have hα := norm1 h a hb hbb' c d
  have hm := mult1 h (2 * a) hb hb' c d
  have hle : b' ≤ b' * b := Nat.le_mul_of_pos_right b' hb
  have hn := norm1 h (2 * a) hb' hle c d
  have hn' : F (2 * a) (b' * b) c d ≤ (b : ℝ) * F (2 * a) b' c d := by
    have h3 : (b' : ℝ) * F (2 * a) (b' * b) c d ≤ (b' : ℝ) * ((b : ℝ) * F (2 * a) b' c d) := by
      push_cast at hn
      linarith
    exact le_of_mul_le_mul_left h3 hb'r
  unfold dfc
  rw [h.s01 b (2 * a) c d, h.s01 (2 * b) (2 * a) c d]
  nlinarith [hα, hm, hn']

/-- **THE SIDE COMPARISON, ABSTRACT FORM.**  For `0 < m ≤ N`:
`m^3 * D(N; 2N, 2N, 2N) ≤ 22 * N^3 * D(m; 2m, 2m, 2m)`. -/
theorem side_comparison_abstract (h : BoxLaws F) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (m : ℝ) ^ 3 * dfc F N (2 * N) (2 * N) (2 * N) ≤
      22 * (N : ℝ) ^ 3 * dfc F m (2 * m) (2 * m) (2 * m) := by
  have hN : 0 < N := lt_of_lt_of_le hm hmN
  have h2m : 0 < 2 * m := by omega
  have h22 : 2 * m ≤ 2 * N := by omega
  have ha₀nn : 0 ≤ dfc F m (2 * m) (2 * m) (2 * m) := dfc_nonneg h hm _ _ _
  -- the table of the dyadic boxes
  have hc1 : dfc F (2 * m) (2 * m) (2 * m) (2 * m) ≤ dfc F m (2 * m) (2 * m) (2 * m) :=
    dfc_anti h hm (by omega) _ _ _
  have hΦ2 : dfc F m (2 * (2 * m)) (2 * m) (2 * m) ≤ 3 * dfc F m (2 * m) (2 * m) (2 * m) := by
    have h1 := dfc_double_transverse h m h2m (2 * m) (2 * m)
    linarith
  have hc2 : dfc F (2 * m) (2 * (2 * m)) (2 * m) (2 * m) ≤
      3 * dfc F m (2 * m) (2 * m) (2 * m) :=
    le_trans (dfc_anti h hm (by omega) _ _ _) hΦ2
  have hΦ3 : dfc F m (2 * (2 * m)) (2 * (2 * m)) (2 * m) ≤
      9 * dfc F m (2 * m) (2 * m) (2 * m) := by
    have h1 := dfc_double_transverse h m h2m (2 * (2 * m)) (2 * m)
    rw [dfc_s12 h m (2 * m) (2 * (2 * m)) (2 * m),
      dfc_s12 h (2 * m) (2 * m) (2 * (2 * m)) (2 * m)] at h1
    linarith
  have hc3 : dfc F (2 * m) (2 * (2 * m)) (2 * (2 * m)) (2 * m) ≤
      9 * dfc F m (2 * m) (2 * m) (2 * m) :=
    le_trans (dfc_anti h hm (by omega) _ _ _) hΦ3
  -- the time direction
  have hT : dfc F N (2 * N) (2 * N) (2 * N) ≤ dfc F m (2 * N) (2 * N) (2 * N) :=
    dfc_anti h hm hmN _ _ _
  -- the symmetries used
  have eX1 : dfc F m (2 * m) (2 * N) (2 * N) = dfc F m (2 * N) (2 * m) (2 * N) :=
    dfc_s12 h _ _ _ _
  have eX3 : dfc F m (2 * m) (2 * m) (2 * N) = dfc F m (2 * N) (2 * m) (2 * m) :=
    (dfc_s23 h m (2 * m) (2 * m) (2 * N)).trans (dfc_s12 h m (2 * m) (2 * N) (2 * m))
  have eX2 : dfc F (2 * m) (2 * m) (2 * N) (2 * N) = dfc F (2 * m) (2 * N) (2 * m) (2 * N) :=
    dfc_s12 h _ _ _ _
  have eX4 : dfc F (2 * m) (2 * m) (2 * m) (2 * N) = dfc F (2 * m) (2 * N) (2 * m) (2 * m) :=
    (dfc_s23 h (2 * m) (2 * m) (2 * m) (2 * N)).trans (dfc_s12 h (2 * m) (2 * m) (2 * N) (2 * m))
  have eX5 : dfc F (2 * m) (2 * (2 * m)) (2 * m) (2 * N) =
      dfc F (2 * m) (2 * N) (2 * (2 * m)) (2 * m) :=
    (dfc_s23 h (2 * m) (2 * (2 * m)) (2 * m) (2 * N)).trans
      (dfc_s12 h (2 * m) (2 * (2 * m)) (2 * N) (2 * m))
  have eC2 : dfc F (2 * m) (2 * m) (2 * (2 * m)) (2 * m) =
      dfc F (2 * m) (2 * (2 * m)) (2 * m) (2 * m) := dfc_s12 h _ _ _ _
  -- the six growth steps
  have g0 := dfc_transverse_growth h m h2m h22 (2 * N) (2 * N)
  have g1 := dfc_transverse_growth h m h2m h22 (2 * m) (2 * N)
  have g3 := dfc_transverse_growth h m h2m h22 (2 * m) (2 * m)
  have g2 := dfc_transverse_growth h (2 * m) h2m h22 (2 * m) (2 * N)
  have g4 := dfc_transverse_growth h (2 * m) h2m h22 (2 * m) (2 * m)
  have g5 := dfc_transverse_growth h (2 * m) h2m h22 (2 * (2 * m)) (2 * m)
  rw [← eX1] at g1
  rw [← eX3] at g3
  rw [← eX2] at g2
  rw [← eX4] at g4
  rw [← eX5, eC2] at g5
  have hM2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have hN2 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [hM2, hN2] at g0 g1 g2 g3 g4 g5
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have e0 := mul_le_mul_of_nonneg_left g0 (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ)) ^ 2)
  have e1 := mul_le_mul_of_nonneg_left (add_le_add g1 g2)
    (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ)) * (2 * (N : ℝ)))
  have e2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add g3 (add_le_add g4 g4)) g5)
    (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ 2)
  have e3 := mul_le_mul_of_nonneg_left
    (by linarith :
      (dfc F m (2 * m) (2 * m) (2 * m) + dfc F (2 * m) (2 * m) (2 * m) (2 * m)) +
        ((dfc F (2 * m) (2 * m) (2 * m) (2 * m) + dfc F (2 * m) (2 * (2 * m)) (2 * m) (2 * m)) +
          (dfc F (2 * m) (2 * m) (2 * m) (2 * m) + dfc F (2 * m) (2 * (2 * m)) (2 * m) (2 * m))) +
        (dfc F (2 * m) (2 * (2 * m)) (2 * m) (2 * m) +
          dfc F (2 * m) (2 * (2 * m)) (2 * (2 * m)) (2 * m)) ≤
      22 * dfc F m (2 * m) (2 * m) (2 * m))
    (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ 3)
  have e4 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)
  nlinarith [e0, e1, e2, e3, e4]

end Abstract

/-! ## 3. The transfer structure of one direction, at every truncation degree -/

section Concrete

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- At every truncation degree `K`, the logarithm of the truncated partition function on
`cons4 (n+1) M` is `(n+1) ℓ + ω (n+1)` with `ω ≥ 0`, antitone, and obeying the exchange law. -/
theorem poly_log_structure {dim : ℕ} (R : ContUnitaryRep G dim) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    ∃ (ℓ : ℝ) (ω : ℕ → ℝ),
      (∀ n : ℕ, Real.log (polyPartition4D G R β K (cons4 (n + 1) M)) =
        ((n : ℝ) + 1) * ℓ + ω (n + 1)) ∧
      (∀ n : ℕ, 0 ≤ ω n) ∧
      (∀ n n' : ℕ, n ≤ n' → ω n' ≤ ω n) ∧
      (∀ n p r : ℕ, ω (n + p) + ω (n + r) ≤ ω n + ω (n + p + r)) := by
  classical
  set T := gramSlice G M R β (K := K)
  set hT := gramSlice_isHermitian G M R β (K := K)
  have htr1 : 1 ≤ (T ^ 1).trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 M)
    rwa [polyPartition4D_eq_trace_pow G R hβ 0 M] at h1
  rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT 1] at htr1
  simp only [pow_one] at htr1
  have hne_univ : (Finset.univ : Finset (SliceMode M dim K)).Nonempty :=
    ⟨fun _ ↦ default, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hT.eigenvalues hne_univ
  have hlam0_pos : 0 < hT.eigenvalues i₀ := by
    by_contra hle
    have hle' : hT.eigenvalues i₀ ≤ 0 := not_lt.mp hle
    have hsum_le : ∑ i : SliceMode M dim K, hT.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hi₀_max i (Finset.mem_univ i)) hle'
    linarith
  have hne : hT.eigenvalues i₀ ≠ 0 := hlam0_pos.ne'
  have hq0 : ∀ i, 0 ≤ hT.eigenvalues i / hT.eigenvalues i₀ := fun i ↦
    div_nonneg (gramSlice_eigenvalues_nonneg G M R β i) hlam0_pos.le
  have hq1 : ∀ i, hT.eigenvalues i / hT.eigenvalues i₀ ≤ 1 := fun i ↦
    (div_le_one hlam0_pos).mpr (hi₀_max i (Finset.mem_univ i))
  have hqi0 : hT.eigenvalues i₀ / hT.eigenvalues i₀ = 1 := div_self hne
  obtain ⟨hge, hanti, hexch⟩ := log_powerSum_structure
    (fun i ↦ hT.eigenvalues i / hT.eigenvalues i₀) hq0 hq1 i₀ hqi0
  have hZ : ∀ n : ℕ, polyPartition4D G R β K (cons4 (n + 1) M) =
      hT.eigenvalues i₀ ^ (n + 1) *
        ∑ i, (hT.eigenvalues i / hT.eigenvalues i₀) ^ (n + 1) := by
    intro n
    rw [polyPartition4D_eq_trace_pow G R hβ n M,
      Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT (n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow]
    field_simp
  refine ⟨Real.log (hT.eigenvalues i₀),
    fun n ↦ Real.log (∑ i, (hT.eigenvalues i / hT.eigenvalues i₀) ^ n), ?_, ?_, ?_, ?_⟩
  · intro n
    have hpos : 0 < ∑ i, (hT.eigenvalues i / hT.eigenvalues i₀) ^ (n + 1) :=
      lt_of_lt_of_le one_pos (hge (n + 1))
    rw [hZ n, Real.log_mul (pow_ne_zero _ hne) hpos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
  · intro n
    exact Real.log_nonneg (hge n)
  · exact hanti
  · exact hexch

/-- The constant per unit of the first side that the truncation adds to `log Z`. -/
def plaqConst (M : Fin 3 → ℕ) (β : ℝ) (dim : ℕ) : ℝ :=
  (6 * ∏ a, (M a : ℝ)) * (β * ((dim : ℝ) + 1))

theorem tendsto_log_poly {dim : ℕ} (R : ContUnitaryRep G dim) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n : ℕ) :
    Tendsto (fun K : ℕ ↦ Real.log (polyPartition4D G R β K (cons4 (n + 1) M))) atTop
      (𝓝 (((n : ℝ) + 1) * plaqConst M β dim +
        Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 (n + 1) M)))) := by
  have hZpos := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (n + 1) M)
  have ht := tendsto_polyPartition4D G R hβ (cons4 (n + 1) M)
  have hcardN : Fintype.card (Plaquette4D (cons4 (n + 1) M)) = 6 * ((n + 1) * ∏ a, M a) := by
    rw [card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
  have hc : (Fintype.card (Plaquette4D (cons4 (n + 1) M)) : ℝ) * (β * ((dim : ℝ) + 1)) =
      ((n : ℝ) + 1) * plaqConst M β dim := by
    rw [hcardN]
    unfold plaqConst
    push_cast
    ring
  rw [hc] at ht
  have hlog := (Real.continuousAt_log
    (mul_pos (Real.exp_pos (((n : ℝ) + 1) * plaqConst M β dim)) hZpos).ne').tendsto.comp ht
  rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at hlog
  exact hlog

/-- `log Z` on the box `cons4 n M`, total in `n` (zero at `n = 0`). -/
def axisLog {dim : ℕ} (R : ContUnitaryRep G dim) (β : ℝ) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (n : ℕ) : ℝ :=
  if h : 0 < n then
    haveI : NeZero n := ⟨h.ne'⟩
    Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 n M))
  else 0

omit [T2Space G] [SecondCountableTopology G] in
theorem axisLog_succ {dim : ℕ} (R : ContUnitaryRep G dim) (β : ℝ) (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] (n : ℕ) :
    axisLog G R β M (n + 1) =
      Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 (n + 1) M)) := by
  unfold axisLog
  rw [dite_eq_left (Nat.succ_pos n)]

/-- **The three laws of one direction, exact.** -/
theorem axis_ineqs {dim : ℕ} (R : ContUnitaryRep G dim) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    (∀ b b' : ℕ, 0 < b → b ≤ b' →
      (b : ℝ) * axisLog G R β M b' ≤ (b' : ℝ) * axisLog G R β M b) ∧
    (∀ n p r : ℕ, 0 < n → axisLog G R β M (n + p) + axisLog G R β M (n + r) ≤
        axisLog G R β M n + axisLog G R β M (n + p + r)) ∧
    (∀ a k : ℕ, 0 < a → 0 < k → (k : ℝ) * axisLog G R β M (2 * a) ≤
        axisLog G R β M (k * a) + (k : ℝ) * axisLog G R β M a) := by
  classical
  choose ℓ ω hlog hω0 hωanti hωex using fun K : ℕ ↦ poly_log_structure G R hβ K M
  have hlim : ∀ n : ℕ, 0 < n → Tendsto (fun K : ℕ ↦ (n : ℝ) * ℓ K + ω K n) atTop
      (𝓝 ((n : ℝ) * plaqConst M β dim + axisLog G R β M n)) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ht := tendsto_log_poly G R hβ M m
    have h2 : Tendsto (fun K : ℕ ↦ ((m : ℝ) + 1) * ℓ K + ω K (m + 1)) atTop
        (𝓝 (((m : ℝ) + 1) * plaqConst M β dim +
          Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 (m + 1) M)))) :=
      ht.congr (fun K ↦ hlog K m)
    rw [axisLog_succ, Nat.cast_add, Nat.cast_one]
    exact h2
  refine ⟨?_, ?_, ?_⟩
  · intro b b' hb hbb'
    have hb' : 0 < b' := lt_of_lt_of_le hb hbb'
    have hfin : ∀ K : ℕ, (b : ℝ) * ((b' : ℝ) * ℓ K + ω K b') ≤
        (b' : ℝ) * ((b : ℝ) * ℓ K + ω K b) := by
      intro K
      have h1 : ω K b' ≤ ω K b := hωanti K b b' hbb'
      have h2 : 0 ≤ ω K b := hω0 K b
      have hbr : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hbb'r : (b : ℝ) ≤ b' := Nat.cast_le.mpr hbb'
      nlinarith [mul_le_mul_of_nonneg_left h1 hbr, mul_le_mul_of_nonneg_right hbb'r h2]
    have hL := (hlim b' hb').const_mul (b : ℝ)
    have hR := (hlim b hb).const_mul (b' : ℝ)
    have hle := le_of_tendsto_of_tendsto' hL hR hfin
    nlinarith [hle]
  · intro n p r hn
    have hfin : ∀ K : ℕ,
        (((n + p : ℕ) : ℝ) * ℓ K + ω K (n + p)) + (((n + r : ℕ) : ℝ) * ℓ K + ω K (n + r)) ≤
        ((n : ℝ) * ℓ K + ω K n) + (((n + p + r : ℕ) : ℝ) * ℓ K + ω K (n + p + r)) := by
      intro K
      have h1 := hωex K n p r
      push_cast
      linarith
    have hL := (hlim (n + p) (by omega)).add (hlim (n + r) (by omega))
    have hR := (hlim n hn).add (hlim (n + p + r) (by omega))
    have hle := le_of_tendsto_of_tendsto' hL hR hfin
    push_cast at hle
    linarith
  · intro a k ha hk
    have h2a : 0 < 2 * a := by omega
    have hka : 0 < k * a := Nat.mul_pos hk ha
    have hfin : ∀ K : ℕ, (k : ℝ) * (((2 * a : ℕ) : ℝ) * ℓ K + ω K (2 * a)) ≤
        (((k * a : ℕ) : ℝ) * ℓ K + ω K (k * a)) + (k : ℝ) * ((a : ℝ) * ℓ K + ω K a) := by
      intro K
      have h1 : ω K (2 * a) ≤ ω K a := hωanti K a (2 * a) (by omega)
      have h2 : 0 ≤ ω K (k * a) := hω0 K (k * a)
      have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 hkr]
    have hL := (hlim (2 * a) h2a).const_mul (k : ℝ)
    have hR := (hlim (k * a) hka).add ((hlim a ha).const_mul (k : ℝ))
    have hle := le_of_tendsto_of_tendsto' hL hR hfin
    push_cast at hle
    nlinarith [hle]

/-! ## 4. The box free energy with four explicit sides -/

theorem neZero_vec4 {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∀ μ : Fin 4, NeZero ((![a, b, c, d] : Fin 4 → ℕ) μ) := by
  intro μ
  fin_cases μ
  · exact ⟨ha.ne'⟩
  · exact ⟨hb.ne'⟩
  · exact ⟨hc.ne'⟩
  · exact ⟨hd.ne'⟩

theorem neZero_vec3 {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∀ μ : Fin 3, NeZero ((![b, c, d] : Fin 3 → ℕ) μ) := by
  intro μ
  fin_cases μ
  · exact ⟨hb.ne'⟩
  · exact ⟨hc.ne'⟩
  · exact ⟨hd.ne'⟩

/-- `log Z` on the periodic box of sides `a, b, c, d`; zero when a side is zero. -/
def boxLog (s : G → ℝ) (β : ℝ) (a b c d : ℕ) : ℝ :=
  if h : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d then
    haveI := neZero_vec4 h.1 h.2.1 h.2.2.1 h.2.2.2
    Real.log (wilsonPartition4D G s β ![a, b, c, d])
  else 0

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLog_pos (s : G → ℝ) (β : ℝ) {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    haveI := neZero_vec4 ha hb hc hd
    boxLog G s β a b c d = Real.log (wilsonPartition4D G s β ![a, b, c, d]) := by
  unfold boxLog
  rw [dite_eq_left ⟨ha, hb, hc, hd⟩]

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLog_of_not (s : G → ℝ) (β : ℝ) {a b c d : ℕ}
    (h : ¬ (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)) : boxLog G s β a b c d = 0 := by
  unfold boxLog
  rw [dite_eq_right h]

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLog_perm {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (σ : Equiv.Perm (Fin 4)) {a b c d a' b' c' d' : ℕ}
    (heq : (![a', b', c', d'] : Fin 4 → ℕ) = ![a, b, c, d] ∘ σ)
    (hiff : (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) ↔ (0 < a' ∧ 0 < b' ∧ 0 < c' ∧ 0 < d')) :
    boxLog G s β a b c d = boxLog G s β a' b' c' d' := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d
  · have h' := hiff.mp h
    have i1 := neZero_vec4 h.1 h.2.1 h.2.2.1 h.2.2.2
    have i2 := neZero_vec4 h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
    have i3 : ∀ μ, NeZero ((![a, b, c, d] ∘ σ) μ) := fun μ ↦ i1 (σ μ)
    rw [boxLog_pos G s β h.1 h.2.1 h.2.2.1 h.2.2.2, boxLog_pos G s β h'.1 h'.2.1 h'.2.2.1 h'.2.2.2]
    congr 1
    have hp := wilsonPartition4D_perm_axes G hs_inv β ![a, b, c, d] σ
    exact ((wilsonPartition4D_congr_sides G heq).trans hp).symm
  · have h' : ¬ (0 < a' ∧ 0 < b' ∧ 0 < c' ∧ 0 < d') := fun h' ↦ h (hiff.mpr h')
    rw [boxLog_of_not G s β h, boxLog_of_not G s β h']

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLog_swap01 {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (a b c d : ℕ) :
    boxLog G s β a b c d = boxLog G s β b a c d :=
  boxLog_perm G hs_inv β (Equiv.swap (0 : Fin 4) 1)
    (by ext μ; fin_cases μ <;> rfl) (by tauto)

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLog_swap12 {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (a b c d : ℕ) :
    boxLog G s β a b c d = boxLog G s β a c b d :=
  boxLog_perm G hs_inv β (Equiv.swap (1 : Fin 4) 2)
    (by ext μ; fin_cases μ <;> rfl) (by tauto)

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLog_swap23 {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (a b c d : ℕ) :
    boxLog G s β a b c d = boxLog G s β a b d c :=
  boxLog_perm G hs_inv β (Equiv.swap (2 : Fin 4) 3)
    (by ext μ; fin_cases μ <;> rfl) (by tauto)

omit [T2Space G] [SecondCountableTopology G] in
theorem boxLog_eq_axisLog {dim : ℕ} (R : ContUnitaryRep G dim) (β : ℝ) (a : ℕ) {b c d : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    haveI := neZero_vec3 hb hc hd
    boxLog G (charPlaq G R) β a b c d = axisLog G R β ![b, c, d] a := by
  have := neZero_vec3 hb hc hd
  by_cases ha : 0 < a
  · have := neZero_vec4 ha hb hc hd
    have : NeZero a := ⟨ha.ne'⟩
    rw [boxLog_pos G _ β ha hb hc hd]
    unfold axisLog
    rw [dite_eq_left ha]
    congr 1
  · unfold axisLog
    rw [boxLog_of_not G _ β (fun h ↦ ha h.1), dite_eq_right ha]

/-- The box free energy of the Wilson weight `charPlaq G R` at `β ≥ 0` obeys the box laws. -/
theorem boxLaws_boxLog {dim : ℕ} (R : ContUnitaryRep G dim) {β : ℝ} (hβ : 0 ≤ β) :
    BoxLaws (boxLog G (charPlaq G R) β) where
  s01 := boxLog_swap01 G (charPlaq_inv G R) β
  s12 := boxLog_swap12 G (charPlaq_inv G R) β
  s23 := boxLog_swap23 G (charPlaq_inv G R) β
  norm := by
    intro a a' b c d ha haa'
    by_cases hpos : 0 < b ∧ 0 < c ∧ 0 < d
    · obtain ⟨hb, hc, hd⟩ := hpos
      have := neZero_vec3 hb hc hd
      rw [boxLog_eq_axisLog G R β a' hb hc hd, boxLog_eq_axisLog G R β a hb hc hd]
      exact (axis_ineqs G R hβ ![b, c, d]).1 a a' ha haa'
    · rw [boxLog_of_not G _ β (fun h ↦ hpos h.2), boxLog_of_not G _ β (fun h ↦ hpos h.2)]
      simp
  exch := by
    intro n p r b c d hn
    by_cases hpos : 0 < b ∧ 0 < c ∧ 0 < d
    · obtain ⟨hb, hc, hd⟩ := hpos
      have := neZero_vec3 hb hc hd
      rw [boxLog_eq_axisLog G R β (n + p) hb hc hd, boxLog_eq_axisLog G R β (n + r) hb hc hd,
        boxLog_eq_axisLog G R β n hb hc hd, boxLog_eq_axisLog G R β (n + p + r) hb hc hd]
      exact (axis_ineqs G R hβ ![b, c, d]).2.1 n p r hn
    · rw [boxLog_of_not G _ β (fun h ↦ hpos h.2), boxLog_of_not G _ β (fun h ↦ hpos h.2),
        boxLog_of_not G _ β (fun h ↦ hpos h.2), boxLog_of_not G _ β (fun h ↦ hpos h.2)]
  mult := by
    intro a k b c d ha hk
    by_cases hpos : 0 < b ∧ 0 < c ∧ 0 < d
    · obtain ⟨hb, hc, hd⟩ := hpos
      have := neZero_vec3 hb hc hd
      rw [boxLog_eq_axisLog G R β (2 * a) hb hc hd, boxLog_eq_axisLog G R β (k * a) hb hc hd,
        boxLog_eq_axisLog G R β a hb hc hd]
      exact (axis_ineqs G R hβ ![b, c, d]).2.2 a k ha hk
    · rw [boxLog_of_not G _ β (fun h ↦ hpos h.2), boxLog_of_not G _ β (fun h ↦ hpos h.2),
        boxLog_of_not G _ β (fun h ↦ hpos h.2)]
      simp

/-! ## 5. The swap defect at every side -/

omit [T2Space G] [SecondCountableTopology G] in
theorem swapDefect4D_eq_zero_of_nonpos (s : G → ℝ) {β : ℝ} (hβ : β ≤ 0) (L : ℕ) :
    swapDefect4D G s β L = 0 := by
  have h : swapDefect4D G s β L = swapDefect4D G s 0 L := by
    simp only [swapDefect4D, max_eq_right hβ, max_self]
  rw [h, swapDefect4D_beta_zero]

omit [T2Space G] [SecondCountableTopology G] in
theorem swapDefect4D_eq_dfc (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    swapDefect4D G s β N = dfc (boxLog G s β) N (2 * N) (2 * N) (2 * N) := by
  have h2 : 0 < 2 * N := by omega
  unfold dfc
  rw [swapDefect4D_of_nonneg G s hβ hN, boxLog_pos G s β hN h2 h2 h2,
    boxLog_pos G s β h2 h2 h2 h2]
  rfl

/-- **THE SIDE COMPARISON.**  For every compact group, every continuous unitary representation,
every coupling and all sides `0 < m ≤ N`:  `m^3 A(β; N) ≤ 22 N^3 A(β; m)`. -/
theorem swapDefect4D_side_comparison {dim : ℕ} (R : ContUnitaryRep G dim) (β : ℝ) {m N : ℕ}
    (hm : 0 < m) (hmN : m ≤ N) :
    (m : ℝ) ^ 3 * swapDefect4D G (charPlaq G R) β N ≤
      22 * (N : ℝ) ^ 3 * swapDefect4D G (charPlaq G R) β m := by
  rcases le_total β 0 with hβ | hβ
  · rw [swapDefect4D_eq_zero_of_nonpos G _ hβ N, swapDefect4D_eq_zero_of_nonpos G _ hβ m]
    simp
  · rw [swapDefect4D_eq_dfc G _ hβ (lt_of_lt_of_le hm hmN), swapDefect4D_eq_dfc G _ hβ hm]
    exact side_comparison_abstract (boxLaws_boxLog G R hβ) hm hmN

/-- Between a side and its double the defect grows by at most the factor `176`. -/
theorem swapDefect4D_le_176 {dim : ℕ} (R : ContUnitaryRep G dim) (β : ℝ) {m N : ℕ}
    (hm : 0 < m) (hmN : m ≤ N) (hN2 : N ≤ 2 * m) :
    swapDefect4D G (charPlaq G R) β N ≤ 176 * swapDefect4D G (charPlaq G R) β m := by
  have h := swapDefect4D_side_comparison G R β hm hmN
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β m :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β m
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hNr : (N : ℝ) ≤ 2 * m := by exact_mod_cast hN2
  have hN3 : (N : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ 3 := by
    have h3 : (N : ℝ) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNr 3
    nlinarith [h3]
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have h2 : (m : ℝ) ^ 3 * swapDefect4D G (charPlaq G R) β N ≤
      (m : ℝ) ^ 3 * (176 * swapDefect4D G (charPlaq G R) β m) := by
    nlinarith [mul_le_mul_of_nonneg_right hN3 hA0]
  exact le_of_mul_le_mul_left h2 hm3

/-! ## 6. Every side from one cold box -/

/-- A dyadic bracket of `N` over the base `n`. -/
theorem exists_dyadic_bracket {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    ∃ k : ℕ, 2 ^ k * n ≤ N ∧ N < 2 ^ (k + 1) * n := by
  classical
  have hlt : ∀ j : ℕ, j < 2 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      omega
  have hex : ∃ k : ℕ, N < 2 ^ (k + 1) * n := by
    refine ⟨N, ?_⟩
    have h1 := hlt (N + 1)
    have h3 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * n := Nat.le_mul_of_pos_right _ hn
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    simpa using hN
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    have he : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hpos
    rw [he] at hmin
    exact Nat.le_of_not_lt hmin

/-- The bars `a_k` of Theorem W do not increase. -/
theorem aW_anti (j : ℕ) : ∀ k : ℕ, j ≤ k → W9Walk.aW k ≤ W9Walk.aW j := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h0 := W9Walk.aW_nonneg k
    have h1 := W9Walk.aW_le_bar k
    have hs := W9Walk.aW_succ k
    have hstep : W9Walk.aW (k + 1) ≤ W9Walk.aW k := by
      rw [hs]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    linarith

theorem aW_six_bound : 176 * W9Walk.aW 6 ≤ 1 / 80 := by
  rw [W9Walk.aW_closed]
  norm_num

/-- **EVERY SIDE FROM ONE COLD BOX.**  A box at the bar `1/80` at the side `n` has EVERY side
`N ≥ 64 n` at the bar, at the same coupling. -/
theorem cold_all_sides {dim : ℕ} (R : ContUnitaryRep G dim) (β : ℝ) {n : ℕ} (hn : 0 < n)
    (hcold : swapDefect4D G (charPlaq G R) β n ≤ 1 / 80) {N : ℕ} (hN : 64 * n ≤ N) :
    swapDefect4D G (charPlaq G R) β N ≤ 1 / 80 := by
  have IC := interfaceICrit_swapDefect4D_char G R
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic_bracket hn (by omega : n ≤ N)
  have hk6 : 6 ≤ k := by
    by_contra hlt
    have hk5 : k + 1 ≤ 6 := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hk5
    have hmul : 2 ^ (k + 1) * n ≤ 2 ^ 6 * n := Nat.mul_le_mul_right n hpow
    omega
  have hmpos : 0 < 2 ^ k * n := Nat.mul_pos (pow_pos (by norm_num) k) hn
  have hN2 : N ≤ 2 * (2 ^ k * n) := by
    have e : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
    omega
  have hAm : swapDefect4D G (charPlaq G R) β (2 ^ k * n) ≤ W9Walk.aW k :=
    W9Walk.lemma_W1 IC β n hcold k
  have h176 := swapDefect4D_le_176 G R β hmpos hk1 hN2
  have h6 := aW_anti 6 k hk6
  have hb := aW_six_bound
  linarith

/-- A box above the bar forces every side `n` with `64 n ≤ N` above the bar, at the same coupling
(the contrapositive of `cold_all_sides`). -/
theorem hot_of_hot_larger_side {dim : ℕ} (R : ContUnitaryRep G dim) (β : ℝ) {n N : ℕ}
    (hn : 0 < n) (hN : 64 * n ≤ N) (hhot : 1 / 80 < swapDefect4D G (charPlaq G R) β N) :
    1 / 80 < swapDefect4D G (charPlaq G R) β n := by
  by_contra h
  exact absurd (cold_all_sides G R β hn (not_lt.mp h) hN) (not_le.mpr hhot)

/-- The side comparison for the plaquette weight of a gauge carrier. -/
theorem carrier_side_comparison {dim : ℕ} (C : CompactNonAbelianGaugeCarrier G dim) (β : ℝ)
    {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (m : ℝ) ^ 3 * swapDefect4D G C.wilsonPlaq β N ≤
      22 * (N : ℝ) ^ 3 * swapDefect4D G C.wilsonPlaq β m :=
  swapDefect4D_side_comparison G C.rep β hm hmN

/-- Every side from one cold box, for the plaquette weight of a gauge carrier. -/
theorem carrier_cold_all_sides {dim : ℕ} (C : CompactNonAbelianGaugeCarrier G dim) (β : ℝ)
    {n : ℕ} (hn : 0 < n) (hcold : swapDefect4D G C.wilsonPlaq β n ≤ 1 / 80) {N : ℕ}
    (hN : 64 * n ≤ N) :
    swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 :=
  cold_all_sides G C.rep β hn hcold hN

/-- **THE ENVELOPE'S CLAUSE ON A BOUNDED BAND.**  At every coupling with `15360 dim β ≤ 1` every
side `N ≥ 64` is at the bar: the trivial bound `A β 1 ≤ 192 dim β` at the side one, then
`cold_all_sides`.  The band is bounded: this is not the envelope. -/
theorem cold_every_side_strong_coupling {dim : ℕ} (R : ContUnitaryRep G dim)
    {β : ℝ} (hβ : 15360 * (dim : ℝ) * β ≤ 1) {N : ℕ} (hN : 64 ≤ N) :
    swapDefect4D G (charPlaq G R) β N ≤ 1 / 80 := by
  have hcold1 : swapDefect4D G (charPlaq G R) β 1 ≤ 1 / 80 := by
    rcases le_or_gt β 0 with h0 | h0
    · rw [swapDefect4D_eq_zero_of_nonpos G _ h0]
      norm_num
    · have hub := (NonPerturbativeCrossoverBase.swapDefect4D_strong_upper_bound G R h0.le
        (by norm_num : 0 < 1)).2
      push_cast at hub
      nlinarith [hub, hβ]
  exact cold_all_sides G R β (by norm_num) hcold1 (by omega)

end Concrete

/-! ## 7. The SU(2) carrier of the crown: every side, and the clause on a bounded band -/

section SU2

open Aperanton.ClayYangMillsDefs

/-- Every side from one cold box, for the SU(2) carrier of the crown, at the same coupling. -/
theorem su2_cold_all_sides (β : ℝ) {n : ℕ} (hn : 0 < n)
    (hcold : swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β n ≤
      1 / 80) {N : ℕ} (hN : 64 * n ≤ N) :
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤ 1 / 80 :=
  cold_all_sides SU2Group su2FundRep β hn hcold hN

/-- **THE ENVELOPE'S CLAUSE FOR SU(2), ON A BOUNDED BAND OF COUPLINGS**: for the carrier of the
crown, every `β ≤ 1/30720` and every side `N ≥ 64`:
`swapDefect4D SU2Group C.wilsonPlaq β N ≤ 1/80`.  The band is bounded: this is NOT the cold-side
envelope and gives no term of `ColdWithARate`. -/
theorem su2_cold_every_side_strong_coupling {β : ℝ} (hβ : β ≤ 1 / 30720) {N : ℕ}
    (hN : 64 ≤ N) :
    swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤ 1 / 80 := by
  have h := cold_every_side_strong_coupling SU2Group su2FundRep (β := β)
    (by push_cast; linarith) hN
  exact h

/-- The same in the shape of the envelope's clause: a side `M` and a band `β ≤ β₁`. -/
theorem su2_cold_side_clause_bounded_band :
    ∃ (M : ℕ) (β₁ : ℝ), 0 < M ∧ 0 < β₁ ∧ ∀ (β : ℝ) (N : ℕ), β ≤ β₁ → M ≤ N →
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤ 1 / 80 :=
  ⟨64, 1 / 30720, by norm_num, by norm_num,
    fun _ _ hβ hN ↦ su2_cold_every_side_strong_coupling hβ hN⟩

end SU2

end

end Aperanton.SwapDefectEverySide

#print axioms Aperanton.SwapDefectEverySide.side_comparison_abstract
#print axioms Aperanton.SwapDefectEverySide.axis_ineqs
#print axioms Aperanton.SwapDefectEverySide.boxLaws_boxLog
#print axioms Aperanton.SwapDefectEverySide.swapDefect4D_side_comparison
#print axioms Aperanton.SwapDefectEverySide.swapDefect4D_le_176
#print axioms Aperanton.SwapDefectEverySide.cold_all_sides
#print axioms Aperanton.SwapDefectEverySide.hot_of_hot_larger_side
#print axioms Aperanton.SwapDefectEverySide.carrier_side_comparison
#print axioms Aperanton.SwapDefectEverySide.carrier_cold_all_sides
#print axioms Aperanton.SwapDefectEverySide.cold_every_side_strong_coupling
#print axioms Aperanton.SwapDefectEverySide.su2_cold_all_sides
#print axioms Aperanton.SwapDefectEverySide.su2_cold_every_side_strong_coupling
#print axioms Aperanton.SwapDefectEverySide.su2_cold_side_clause_bounded_band
