/-
  Aperanton/UnboundedColdCouplings4D.lean -- (UNB), THE ONE LINE AN OUTSIDE READING ASKED OF THE
  CROSSOVER, AGAINST THE KERNEL: ITS EQUIVALENT FORMS, ITS OPEN SET, ITS INDEPENDENCE OF THE TWELVE
  LAWS.

  The page: DOCS/III-LAST-COLD-RATE-CONTROL-TWELVE-LAWS-OF-THE-KERNEL-DO-NOT-GIVE-THE-RATE.md,
  section 8 (staked before this module, commit c0a75026af); stakes U1 to U6.

  `UnboundedCold A`: for every `B` there are a coupling `β ≥ B` and a side `N > 0` with
  `A β N ≤ 1/80`.

  U1.  `cold_from_some_side_on_of_unbounded` (every gauge carrier; the outside reading's statement
       and body as it wrote them): from (UNB), a box cold to `1/700` at every side from some side
       on, at couplings as large as asked.
  U2.  `unboundedCold_iff_tendsto_lastColdOf` (every compact connected simple group): (UNB) holds
       iff the last cold coupling tends to `+∞` along all sides.
  U3.  `unboundedCold_iff_tendsto_lastColdScheduleOf`: the same iff the schedule of one base side
       tends to `+∞`, the limit the header of `SliceBoxFields4D.lean` says the unconditional
       schedule lacks.
  U4.  `isOpen_coldCouplingsOf`: the couplings at which some box is cold form an open set.
  U5.  `unboundedCold_of_coldWithARate`: a cold schedule with a rate gives (UNB).
  U6.  `control_not_unboundedCold`, `unboundedCold_independent_of_softLaws`: the twelve laws of
       `LastColdRateControl` neither give nor exclude (UNB).  Not new in substance (the page's
       sections 3 and 7); here it is a theorem about (UNB).
  Q14–Q20 (section 9.7, staked 2026-11-16 17:07 EST): `actrl`, `analyticProfile`, `analyticControl`,
       `softLaws_analyticControl`, `analyticAt_analyticControl` (analytic at every `β > 0`,
       including `β = 1`), `abs_analyticControl_sub_le_192`, `strictMonoOn_analyticControl`,
       `unboundedCold_independent_of_softLaws_and_analytic`, and `sqrtAnalyticModel` — closing
       section 7's open item on an analytic control in the kernel.

  THE FORM OF THE THEOREMS.  Each theorem here takes (UNB) as its hypothesis, or states an        
  equivalence, an open set, or an independence (`analyticControl` and `analyticProfile` are      
  real-analytic model functions).  (UNB) is concluded from the zeros of the partition         
  functions in the modules of roots 1331, 1333.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LastColdRateControl
import Aperanton.SimpleLieMatrixReduction4D
import Aperanton.SwapDefectAnalytic4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.style.maxHeartbeats false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
set_option maxHeartbeats 800000

namespace Aperanton.UnboundedCold

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement

/-- **(UNB)** for a defect function: cold boxes at couplings as large as asked. -/
def UnboundedCold (A : ℝ → ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ A β N ≤ 1 / 80

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **U1, the outside reading's theorem, its statement and its body as written.** -/
theorem cold_from_some_side_on_of_unbounded {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hU : ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) :
    ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → swapDefect4D G C.wilsonPlaq β M ≤ 1 / 700 := by
  intro B
  obtain ⟨β, hβ, N, hN, h⟩ := hU B
  exact ⟨β, hβ, 32 * N, fun M hM => (carrier_far C β hN h hM).2⟩

end Carrier

/-- the rungs outgrow their index -/
lemma le_thirteen_pow (m : ℕ) : m ≤ 13 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 0 < 13 ^ k := pow_pos (by norm_num) k
    rw [pow_succ]
    omega

lemma le_rungN {M : ℕ} (hM : 0 < M) (m : ℕ) : m ≤ rungN M m := by
  unfold rungN
  exact (le_thirteen_pow m).trans (le_mul_of_one_le_right (Nat.zero_le _) hM)

lemma tendsto_rungN {M : ℕ} (hM : 0 < M) : Tendsto (fun m : ℕ ↦ rungN M m) atTop atTop :=
  tendsto_atTop_mono (le_rungN hM) tendsto_id

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **U2.** (UNB) for the Wilson defect of `G` holds iff the last cold coupling tends to `+∞`
along all sides: one cold box at `β` makes every side from `32 N` on cold at `β`. -/
theorem unboundedCold_iff_tendsto_lastColdOf :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      Tendsto (lastColdOf G L) atTop atTop := by
  constructor
  · intro hU
    refine tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨β, hβB, N, hN, hcold⟩ := hU B
    refine eventually_atTop.mpr ⟨32 * N, fun M hM ↦ ?_⟩
    exact hβB.trans ((le_lastColdOf G L hN hcold).trans (lastColdOf_le_far G L hN hM))
  · intro ht B
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp ht B)
    exact ⟨lastColdOf G L (N₀ + 1), hN₀ (N₀ + 1) (Nat.le_succ N₀), N₀ + 1, Nat.succ_pos N₀,
      lastColdOf_mem G L (Nat.succ_pos N₀)⟩

/-- **U3.** The same along the rungs `13^m M` of one base side: (UNB) holds iff the schedule
`lastColdScheduleOf G L M` tends to `+∞`. -/
theorem unboundedCold_iff_tendsto_lastColdScheduleOf {M : ℕ} (hM : 0 < M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  constructor
  · intro hU
    exact ((unboundedCold_iff_tendsto_lastColdOf G L).mp hU).comp (tendsto_rungN hM)
  · intro ht B
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (tendsto_atTop.mp ht B)
    exact ⟨lastColdScheduleOf G L M m₀, hm₀ m₀ le_rfl, rungN M m₀, rungN_pos hM m₀,
      lastColdOf_mem G L (rungN_pos hM m₀)⟩

/-- **U4.** The couplings at which some box is cold form an open set: a box cold at `(β, N)`
makes the side `32 N` cold to `1/700 < 1/80`, and the defect of that side is continuous in the
coupling. -/
theorem isOpen_coldCouplingsOf :
    IsOpen {β : ℝ | ∃ N : ℕ, 0 < N ∧ swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80} := by
  rw [isOpen_iff_mem_nhds]
  rintro β ⟨N, hN, h⟩
  have hfar := (carrier_far L.carrier β hN h (le_refl (32 * N))).2
  have hopen : IsOpen {b : ℝ | swapDefect4D G L.carrier.wilsonPlaq b (32 * N) < 1 / 80} :=
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq _)
      continuous_const
  have hlt : swapDefect4D G L.carrier.wilsonPlaq β (32 * N) < 1 / 80 := by linarith
  exact Filter.mem_of_superset (hopen.mem_nhds hlt) fun b hb ↦ ⟨32 * N, by omega, le_of_lt hb⟩

end Simple

/-- **U5.** A cold schedule with a rate gives (UNB). -/
theorem unboundedCold_of_coldWithARate {A : ℝ → ℕ → ℝ} (c : ColdWithARate A) :
    UnboundedCold A := by
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt ((B - c.β_lo) / c.δ)
  have h1 : B - c.β_lo < (m : ℝ) * c.δ := (div_lt_iff₀ c.hδ).mp hm
  exact ⟨c.β_cold m, by linarith [c.hβ_lin m], rungN c.M m, rungN_pos c.hM m, c.hcold m⟩

open Aperanton.LastColdRateControl in
/-- **U6.** The control has no cold box at any coupling from one on, so it fails (UNB). -/
theorem control_not_unboundedCold : ¬ UnboundedCold control := by
  intro h
  obtain ⟨β, hβ, N, hN, hc⟩ := h 1
  have := control_hot_of_one_le hβ hN
  linarith

open Aperanton.LastColdRateControl in
/-- **U6.** The twelve laws of `LastColdRateControl` neither give nor exclude (UNB): the control
has them and not (UNB), the profile of scale `logScale` has them and (UNB). -/
theorem unboundedCold_independent_of_softLaws :
    (∃ A : ℝ → ℕ → ℝ, SoftLaws A ∧ ¬ UnboundedCold A) ∧
      (∃ A : ℝ → ℕ → ℝ, SoftLaws A ∧ UnboundedCold A) :=
  ⟨⟨control, softLaws_control, control_not_unboundedCold⟩,
    ⟨profile logScale, softLaws_profile one_le_logScale logScale_mono,
      logProfile_rate.elim unboundedCold_of_coldWithARate⟩⟩

/-! ## Q14–Q20 (section 9.7): Real-Analytic Lee–Yang Circle-Pinching Control (`analyticControl`) -/

noncomputable section AnalyticControl

open Aperanton.LastColdRateControl

private lemma psi_ge_half_local {t : ℝ} (h0 : 0 ≤ t) : t / 2 ≤ SwapDefectSpine.psi t := by
  unfold SwapDefectSpine.psi
  have hs1 : Real.sqrt (1 - t ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg t]⟩
  exact div_le_div_of_nonneg_left h0 (by linarith [Real.sqrt_nonneg (1 - t ^ 2)]) (by linarith)

private lemma b_sharp_ge_sq_local {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ Real.log 2) :
    y ^ 2 / 4 ≤ SwapDefectSpine.B_sharp y := by
  have he0 : 0 ≤ Real.exp y - 1 := by linarith [Real.one_le_exp h0]
  have hey : y ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  have he1 : Real.exp y - 1 ≤ 1 := by
    have h := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have hp := psi_ge_half_local he0
  have hp1 := SwapDefectSpine.psi_le_one he0 he1
  have hp0 := SwapDefectSpine.psi_nonneg he0
  set p : ℝ := SwapDefectSpine.psi (Real.exp y - 1)
  have hyp : y / 2 ≤ p := by linarith
  have hsq : y ^ 2 / 4 ≤ p ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyp) h0, sq_nonneg (p - y / 2)]
  have hz1 : p ^ 2 ≤ 1 := by nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
  have hz0 : 0 ≤ p ^ 2 := sq_nonneg p
  have hpos : (0 : ℝ) < 1 + p ^ 2 := by linarith
  have hb : 1 - (1 + p ^ 2)⁻¹ ≤ Real.log (1 + p ^ 2) := Real.one_sub_inv_le_log_of_pos hpos
  have hc : (1 + p ^ 2)⁻¹ ≤ 1 - p ^ 2 / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz1)]
  have hB : SwapDefectSpine.B_sharp y = 2 * Real.log (1 + p ^ 2) := rfl
  rw [hB]
  linarith

private lemma q0_ge_eight_local {x : ℝ} (h0 : 0 ≤ x) : 8 * x ≤ SwapDefectChain.q0_4d x := by
  have b1 := SwapDefectSpine.B_sharp_nonneg x
  have b2 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d x)
  have b3 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d x)
  have e2 : SwapDefectChain.q2_2d x = 2 * x + SwapDefectSpine.B_sharp x := rfl
  have eF2 : SwapDefectChain.F_2d_sharp x =
      2 * SwapDefectSpine.B_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d x) := rfl
  have e1 : SwapDefectChain.q1_3d x =
      2 * SwapDefectChain.q2_2d x + SwapDefectChain.F_2d_sharp x := rfl
  have eF3 : SwapDefectChain.F_3d_sharp x =
      2 * SwapDefectChain.F_2d_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d x) := rfl
  have e0 : SwapDefectChain.q0_4d x =
      2 * SwapDefectChain.q1_3d x + SwapDefectChain.F_3d_sharp x := rfl
  linarith

private lemma f_sharp_ge_sixteen_sq_local {x : ℝ} (h0 : 0 ≤ x)
    (hq : SwapDefectChain.q0_4d x ≤ Real.log 2) :
    16 * x ^ 2 ≤ SwapDefectSpine.F_4d_sharp x := by
  have h8 := q0_ge_eight_local h0
  have h80 : (0 : ℝ) ≤ 8 * x := by linarith
  have hmono := SwapDefectSpine.B_sharp_mono h80 h8 hq
  have hsq := b_sharp_ge_sq_local h80 (h8.trans hq)
  have b1 := SwapDefectSpine.B_sharp_nonneg x
  have b2 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q2_2d x)
  have b3 := SwapDefectSpine.B_sharp_nonneg (SwapDefectChain.q1_3d x)
  have eF2 : SwapDefectChain.F_2d_sharp x =
      2 * SwapDefectSpine.B_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d x) := rfl
  have eF3 : SwapDefectChain.F_3d_sharp x =
      2 * SwapDefectChain.F_2d_sharp x + SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d x) := rfl
  have e := SwapDefectChain.F_4d_sharp_eq_step x
  have h64 : (8 * x) ^ 2 / 4 = 16 * x ^ 2 := by ring
  linarith

/-- Base real-analytic model kernel `actrl u N := (1/2) * log(1 + u^(2N))` (`N ≥ 1`, `0` at `N = 0`).
    Because `2 * N` is even, `1 + u^(2N) ≥ 1 > 0` globally on `ℝ`, with Lee–Yang zeros on `|z| = 1`
    pinching the real axis at `u = 1` as `N → ∞` without breaking real-analyticity at any finite `N`. -/
def actrl (u : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else (1 / 2 : ℝ) * Real.log (1 + u ^ (2 * N))

/-- **Q19a (`analyticProfile`):** Rescaled real-analytic profile `actrl (max β 0 / σ N) N`. -/
def analyticProfile (σ : ℕ → ℝ) (β : ℝ) (N : ℕ) : ℝ :=
  actrl (max β 0 / σ N) N

/-- **Q14 (`analyticControl`):** The constant-scale (`σ ≡ 1`) real-analytic Lee–Yang control. -/
def analyticControl (β : ℝ) (N : ℕ) : ℝ :=
  analyticProfile (fun _ ↦ 1) β N

lemma one_add_even_pow_ge_one (u : ℝ) (N : ℕ) : 1 ≤ 1 + u ^ (2 * N) := by
  have hev : u ^ (2 * N) = (u ^ N) ^ 2 := by rw [mul_comm, pow_mul]
  linarith [sq_nonneg (u ^ N)]

lemma one_add_even_pow_pos (u : ℝ) (N : ℕ) : 0 < 1 + u ^ (2 * N) :=
  lt_of_lt_of_le zero_lt_one (one_add_even_pow_ge_one u N)

lemma actrl_zero_left (N : ℕ) : actrl 0 N = 0 := by
  unfold actrl
  split_ifs with hN
  · rfl
  · have h2N : 2 * N ≠ 0 := by omega
    rw [zero_pow h2N, add_zero, Real.log_one, mul_zero]

lemma actrl_zero_right (u : ℝ) : actrl u 0 = 0 := rfl

lemma actrl_of_pos (u : ℝ) {N : ℕ} (hN : 0 < N) :
    actrl u N = (1 / 2 : ℝ) * Real.log (1 + u ^ (2 * N)) := by
  unfold actrl
  simp [hN.ne']

lemma actrl_le_of_pow_le {u : ℝ} {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hpow : u ^ (2 * N) ≤ u ^ (2 * M)) : actrl u N ≤ actrl u M := by
  rw [actrl_of_pos u hN, actrl_of_pos u hM]
  have hlog : Real.log (1 + u ^ (2 * N)) ≤ Real.log (1 + u ^ (2 * M)) :=
    Real.log_le_log (one_add_even_pow_pos u N) (by linarith)
  linarith

lemma actrl_nonneg (u : ℝ) (N : ℕ) : 0 ≤ actrl u N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact le_rfl
  · rw [actrl_of_pos u hN]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (one_add_even_pow_ge_one u N))

lemma actrl_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (N : ℕ) : actrl u N ≤ actrl v N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact le_rfl
  · rw [actrl_of_pos u hN, actrl_of_pos v hN]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.log_le_log (one_add_even_pow_pos u N) (by linarith [pow_le_pow_left₀ hu huv (2 * N)])

lemma hasDerivAt_actrl (u : ℝ) {N : ℕ} (hN : 0 < N) :
    HasDerivAt (fun x : ℝ ↦ actrl x N)
      ((N : ℝ) * u ^ (2 * N - 1) / (1 + u ^ (2 * N))) u := by
  have heq : (fun x : ℝ ↦ actrl x N) = fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + x ^ (2 * N)) :=
    funext fun x ↦ actrl_of_pos x hN
  rw [heq]
  have hd_pow : HasDerivAt (fun x : ℝ ↦ 1 + x ^ (2 * N))
      (((2 * N : ℕ) : ℝ) * u ^ (2 * N - 1)) u :=
    (hasDerivAt_pow (2 * N) u).const_add 1
  have hd_log := (hd_pow.log (one_add_even_pow_pos u N).ne').const_mul (1 / 2 : ℝ)
  convert hd_log using 1
  push_cast
  ring

lemma deriv_actrl_le {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * u ^ (2 * N - 1) / (1 + u ^ (2 * N)) ≤ (N : ℝ) := by
  rw [div_le_iff₀ (one_add_even_pow_pos u N)]
  have hpow : u ^ (2 * N - 1) ≤ 1 + u ^ (2 * N) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have h1 : u ^ (2 * N - 1) ≤ 1 := pow_le_one₀ hu hu1
      linarith [pow_nonneg hu (2 * N)]
    · have h1 : u ^ (2 * N - 1) ≤ u ^ (2 * N) := pow_le_pow_right₀ hu1.le (by omega)
      linarith
  nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]

lemma abs_actrl_sub_le_nat {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (N : ℕ) :
    |actrl v N - actrl u N| ≤ (N : ℝ) * |v - u| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [actrl_zero_right]
  · have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → actrl b N - actrl a N ≤ (N : ℝ) * (b - a) := by
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hcont : ContinuousOn (fun x : ℝ ↦ actrl x N) (Set.Icc a b) :=
          fun x _ ↦ (hasDerivAt_actrl x hN).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ actrl x N)
          (fun x : ℝ ↦ (N : ℝ) * x ^ (2 * N - 1) / (1 + x ^ (2 * N))) hlt hcont
          (fun x _ ↦ hasDerivAt_actrl x hN)
        have hc0 : 0 ≤ c := ha.trans hc.1.le
        have hd_le := deriv_actrl_le hc0 hN
        have hba_pos : 0 < b - a := sub_pos.mpr hlt
        rw [eq_div_iff hba_pos.ne'] at hslope
        rw [← hslope]
        exact mul_le_mul_of_nonneg_right hd_le hba_pos.le
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr (actrl_mono hu huv N)),
        abs_of_nonneg (sub_nonneg.mpr huv)]
      exact key hu huv
    · rw [abs_sub_comm, abs_sub_comm v u,
        abs_of_nonneg (sub_nonneg.mpr (actrl_mono hv hvu N)),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact key hv hvu

lemma nat_le_pow_four (N : ℕ) : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ h1
    nlinarith

lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  exact (Real.log_le_log (by linarith) h1).trans_eq (Real.log_exp x)

lemma actrl_lin {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : 0 < N) :
    actrl u N ≤ 384 * (N : ℝ) ^ 4 * u := by
  have h1 := abs_actrl_sub_le_nat (le_refl (0 : ℝ)) hu N
  rw [actrl_zero_left, sub_zero, sub_zero, abs_of_nonneg (actrl_nonneg u N), abs_of_nonneg hu] at h1
  have hN4 := nat_le_pow_four N
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ 4 := by positivity
  nlinarith

lemma actrl_sq {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : 0 < N) :
    actrl u N ≤ 9216 * (N : ℝ) ^ 8 * u ^ 2 := by
  have hN8 : (1 : ℝ) ≤ (N : ℝ) ^ 8 := one_le_pow₀ (Nat.one_le_cast.mpr hN)
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [actrl_of_pos u hN]
    have hlog := log_one_add_le_self (pow_nonneg hu (2 * N))
    have hpow : u ^ (2 * N) ≤ u ^ 2 := pow_le_pow_of_le_one hu hu1 (by omega)
    nlinarith [sq_nonneg u]
  · have h1 := abs_actrl_sub_le_nat (le_refl (0 : ℝ)) hu N
    rw [actrl_zero_left, sub_zero, sub_zero, abs_of_nonneg (actrl_nonneg u N), abs_of_nonneg hu] at h1
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    have hN4 := nat_le_pow_four N
    have hN4_le_8 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 8 :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) (by omega)
    have hNu : (N : ℝ) * u ≤ (N : ℝ) ^ 8 * u ^ 2 := by
      calc (N : ℝ) * u ≤ (N : ℝ) ^ 8 * u := mul_le_mul_of_nonneg_right (hN4.trans hN4_le_8) hu
        _ ≤ (N : ℝ) ^ 8 * u ^ 2 := mul_le_mul_of_nonneg_left hu_sq (by positivity)
    nlinarith [sq_nonneg u]

lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1mt : 0 < 1 - t := by linarith
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne'] at hmul
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hcmp : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := hmul.trans hquad
  have hexp : Real.exp t ≤ 1 + 2 * t := le_of_mul_le_mul_left hcmp h1mt
  linarith

lemma actrl_doub_eight (u : ℝ) (N : ℕ) (ha : actrl u N ≤ 1 / 4) :
    actrl u (2 * N) ≤ 8 * (actrl u N) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [actrl_zero_right]
  · set a := actrl u N
    have ha0 : 0 ≤ a := actrl_nonneg u N
    have h2a_eq : 2 * a = Real.log (1 + u ^ (2 * N)) := by
      dsimp [a]
      rw [actrl_of_pos u hN]
      ring
    have hexp : u ^ (2 * N) = Real.exp (2 * a) - 1 := by
      rw [h2a_eq, Real.exp_log (one_add_even_pow_pos u N)]
      ring
    have hu2N_le : u ^ (2 * N) ≤ 4 * a := by
      rw [hexp]
      have := exp_sub_one_le_two_mul (by linarith) (by linarith : 2 * a ≤ 1 / 2)
      linarith
    have hu2N_nn : 0 ≤ u ^ (2 * N) := by linarith [one_add_even_pow_ge_one u N]
    rw [actrl_of_pos u (by omega : 0 < 2 * N)]
    have hpow4 : u ^ (2 * (2 * N)) = (u ^ (2 * N)) ^ 2 := by
      have : 2 * (2 * N) = (2 * N) * 2 := by ring
      rw [this, pow_mul]
    rw [hpow4]
    have hlog := log_one_add_le_self (sq_nonneg (u ^ (2 * N)))
    have hsq_le : (u ^ (2 * N)) ^ 2 ≤ 16 * a ^ 2 := by
      nlinarith [mul_nonneg hu2N_nn (sub_nonneg.mpr hu2N_le), sq_nonneg (4 * a - u ^ (2 * N))]
    linarith

lemma one_add_pow_le_pow_one_add {y : ℝ} (hy : 0 ≤ y) :
    ∀ k : ℕ, 1 ≤ k → 1 + y ^ k ≤ (1 + y) ^ k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := one_add_pow_le_pow_one_add hy (k + 1) (by omega)
    rw [pow_succ (1 + y) (k + 1), pow_succ y (k + 1)]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + y)
    have hexp : (1 + y ^ (k + 1)) * (1 + y) = 1 + y + y ^ (k + 1) + y ^ (k + 1) * y := by ring
    rw [hexp] at hmul
    have hyk : 0 ≤ y ^ (k + 1) := pow_nonneg hy (k + 1)
    linarith

lemma actrl_mul_le (u : ℝ) (N k : ℕ) : actrl u (k * N) ≤ (k : ℝ) * actrl u N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [actrl_zero_right]
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [actrl_zero_right]
    · rw [actrl_of_pos u (Nat.mul_pos hk hN), actrl_of_pos u hN]
      have hy : 0 ≤ u ^ (2 * N) := by linarith [one_add_even_pow_ge_one u N]
      have hpow : u ^ (2 * (k * N)) = (u ^ (2 * N)) ^ k := by
        have : 2 * (k * N) = (2 * N) * k := by ring
        rw [this, pow_mul]
      rw [hpow]
      have hbin := one_add_pow_le_pow_one_add hy k hk
      have hlog := (Real.log_le_log (by positivity) hbin).trans_eq (Real.log_pow (1 + u ^ (2 * N)) k)
      nlinarith

lemma log_two_gt_div_forty : (1 / 40 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have h := exp_sub_one_le_two_mul (by norm_num : (0 : ℝ) ≤ 1 / 40) (by norm_num : (1 / 40 : ℝ) ≤ 1 / 2)
  linarith

lemma actrl_gt_bar_of_one_le {u : ℝ} (hu : 1 ≤ u) {N : ℕ} (hN : 0 < N) :
    1 / 80 < actrl u N := by
  have h1 : actrl 1 N ≤ actrl u N := actrl_mono zero_le_one hu N
  have hval : actrl 1 N = (1 / 2 : ℝ) * Real.log 2 := by
    rw [actrl_of_pos 1 hN, one_pow]
    norm_num
  linarith [log_two_gt_div_forty]

lemma actrl_crude {u : ℝ} (hu : 0 ≤ u) {L M : ℕ} (hL : 0 < L) (hLM : L ≤ M) (hM2 : M ≤ 2 * L) :
    actrl u M ≤ 17 * actrl u L := by
  have h0 : 0 ≤ actrl u L := actrl_nonneg u L
  have hM_pos : 0 < M := lt_of_lt_of_le hL hLM
  rcases le_or_gt u 1 with hu1 | hu1
  · have hle := actrl_le_of_pow_le hM_pos hL (pow_le_pow_of_le_one hu hu1 (by omega))
    linarith
  · have hle2L := actrl_le_of_pow_le hM_pos (by omega : 0 < 2 * L)
      (pow_le_pow_right₀ hu1.le (by omega))
    have hmul := actrl_mul_le u L 2
    push_cast at hmul
    linarith

lemma actrl_sharp {u : ℝ} (hu : 0 ≤ u) {L M : ℕ} (hL : 0 < L) (h3 : 3 * L ≤ 2 * M)
    (hA : actrl u L ≤ 41 / 10000) :
    actrl u M ≤ (21 / 10 : ℝ) * actrl u L := by
  have hLM : L ≤ M := by omega
  have hM_pos : 0 < M := lt_of_lt_of_le hL hLM
  have h0 : 0 ≤ actrl u L := actrl_nonneg u L
  rcases le_or_gt u 1 with hu1 | hu1
  · have hle := actrl_le_of_pow_le hM_pos hL (pow_le_pow_of_le_one hu hu1 (by omega))
    linarith
  · exfalso
    have hgt := actrl_gt_bar_of_one_le hu1.le hL
    linarith

lemma actrl_side {u : ℝ} (hu : 0 ≤ u) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (m : ℝ) ^ 3 * actrl u N ≤ 22 * (N : ℝ) ^ 3 * actrl u m := by
  have ha0 : 0 ≤ actrl u m := actrl_nonneg u m
  have hN_pos : 0 < N := lt_of_lt_of_le hm hmN
  have hm_le_N : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
  have hm3_le : (m : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_N 3
  rcases le_or_gt u 1 with hu1 | hu1
  · have hle := actrl_le_of_pow_le hN_pos hm (pow_le_pow_of_le_one hu hu1 (by omega))
    have h1 : (m : ℝ) ^ 3 * actrl u N ≤ (m : ℝ) ^ 3 * actrl u m :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : (m : ℝ) ^ 3 * actrl u m ≤ (N : ℝ) ^ 3 * actrl u m :=
      mul_le_mul_of_nonneg_right hm3_le ha0
    have hN3_nn : (0 : ℝ) ≤ (N : ℝ) ^ 3 * actrl u m := by positivity
    linarith
  · set k : ℕ := N / m + 1
    have hk_gt : N < k * m := by
      dsimp [k]
      rw [add_mul, one_mul, mul_comm (N / m) m]
      have hmod := Nat.div_add_mod N m
      have hlt := Nat.mod_lt N hm
      omega
    have hkm_le : k * m ≤ 2 * N := by
      dsimp [k]
      rw [add_mul, one_mul]
      have hd := Nat.div_mul_le_self N m
      omega
    have hle_km := actrl_le_of_pow_le hN_pos (by omega : 0 < k * m)
      (pow_le_pow_right₀ hu1.le (by omega))
    have hmul_k := hle_km.trans (actrl_mul_le u m k)
    have hstep1 : (m : ℝ) ^ 3 * actrl u N ≤ (m : ℝ) ^ 2 * ((k : ℝ) * (m : ℝ)) * actrl u m := by
      calc (m : ℝ) ^ 3 * actrl u N
          ≤ (m : ℝ) ^ 3 * ((k : ℝ) * actrl u m) := mul_le_mul_of_nonneg_left hmul_k (by positivity)
        _ = (m : ℝ) ^ 2 * ((k : ℝ) * (m : ℝ)) * actrl u m := by ring
    have hkm_real : (k : ℝ) * (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hkm_le
    have hm2_le : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_N 2
    have hprod : (m : ℝ) ^ 2 * ((k : ℝ) * (m : ℝ)) ≤ 2 * (N : ℝ) ^ 3 := by
      calc (m : ℝ) ^ 2 * ((k : ℝ) * (m : ℝ))
          ≤ (N : ℝ) ^ 2 * (2 * (N : ℝ)) :=
            mul_le_mul hm2_le hkm_real (by positivity) (by positivity)
        _ = 2 * (N : ℝ) ^ 3 := by ring
    have hstep2 : (m : ℝ) ^ 2 * ((k : ℝ) * (m : ℝ)) * actrl u m ≤ 2 * (N : ℝ) ^ 3 * actrl u m :=
      mul_le_mul_of_nonneg_right hprod ha0
    have hN3_nn : (0 : ℝ) ≤ (N : ℝ) ^ 3 * actrl u m := by positivity
    linarith

lemma sqrt_le_exp_actrl {u : ℝ} (hu : 0 ≤ u) {L : ℕ} (hL : 0 < L) :
    Real.sqrt u ≤ Real.exp (actrl u L) := by
  rw [actrl_of_pos u hL]
  have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log (1 + u ^ (2 * L)))) ^ 2 = 1 + u ^ (2 * L) := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + u ^ (2 * L))) =
      Real.log (1 + u ^ (2 * L)) by push_cast; ring, Real.exp_log (one_add_even_pow_pos u L)]
  have hu_le : u ≤ 1 + u ^ (2 * L) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · linarith [pow_nonneg hu (2 * L)]
    · have hpow : u ^ 1 ≤ u ^ (2 * L) := pow_le_pow_right₀ hu1.le (by omega)
      rw [pow_one] at hpow
      linarith
  exact Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, by linarith⟩

/-- **Q19b (`softLaws_analyticProfile`):** For every nondecreasing scale `σ ≥ 1`, `analyticProfile σ`
    satisfies all twelve `SoftLaws` of `LastColdRateControl`. -/
theorem softLaws_analyticProfile {σ : ℕ → ℝ} (hσ1 : ∀ N : ℕ, 1 ≤ σ N) (hσm : Monotone σ) :
    SoftLaws (analyticProfile σ) where
  icrit :=
    { hA_nonneg := fun β N ↦ actrl_nonneg _ N
      hdoub := fun β N hcold ↦ by
        have hanti : max β 0 / σ (2 * N) ≤ max β 0 / σ N :=
          div_le_div_of_nonneg_left (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 N))
            (hσm (by omega))
        have h1 : analyticProfile σ β (2 * N) ≤ actrl (max β 0 / σ N) (2 * N) :=
          actrl_mono (div_nonneg (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 (2 * N))).le)
            hanti (2 * N)
        have h2 := actrl_doub_eight (max β 0 / σ N) N (by change analyticProfile σ β N ≤ 1 / 4; linarith)
        have hsq : 0 ≤ (actrl (max β 0 / σ N) N) ^ 2 := sq_nonneg _
        change analyticProfile σ β (2 * N) ≤ 68 * (actrl (max β 0 / σ N) N) ^ 2
        linarith }
  enl :=
    { crude := fun β L M hL hLM hM2 _ ↦ by
        have hanti : max β 0 / σ M ≤ max β 0 / σ L :=
          div_le_div_of_nonneg_left (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 L)) (hσm hLM)
        have h1 : analyticProfile σ β M ≤ actrl (max β 0 / σ L) M :=
          actrl_mono (div_nonneg (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 M)).le) hanti M
        exact h1.trans (actrl_crude (div_nonneg (le_max_right β 0)
          (lt_of_lt_of_le one_pos (hσ1 L)).le) hL hLM hM2)
      sharp := fun β L M hL h3 _hM2 hA ↦ by
        have hLM : L ≤ M := by omega
        have hanti : max β 0 / σ M ≤ max β 0 / σ L :=
          div_le_div_of_nonneg_left (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 L)) (hσm hLM)
        have h1 : analyticProfile σ β M ≤ actrl (max β 0 / σ L) M :=
          actrl_mono (div_nonneg (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 M)).le) hanti M
        exact h1.trans (actrl_sharp (div_nonneg (le_max_right β 0)
          (lt_of_lt_of_le one_pos (hσ1 L)).le) hL h3 hA) }
  side := fun β m N hm hmN ↦ by
    have hanti : max β 0 / σ N ≤ max β 0 / σ m :=
      div_le_div_of_nonneg_left (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 m)) (hσm hmN)
    have h1 : analyticProfile σ β N ≤ actrl (max β 0 / σ m) N :=
      actrl_mono (div_nonneg (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 N)).le) hanti N
    have hm3 : (m : ℝ) ^ 3 * analyticProfile σ β N ≤ (m : ℝ) ^ 3 * actrl (max β 0 / σ m) N :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    exact hm3.trans (actrl_side (div_nonneg (le_max_right β 0)
      (lt_of_lt_of_le one_pos (hσ1 m)).le) hm hmN)
  lip := fun β β' N ↦ by
    unfold analyticProfile
    have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
    have h1 := abs_actrl_sub_le_nat (div_nonneg (le_max_right β 0) hσN.le)
      (div_nonneg (le_max_right β' 0) hσN.le) N
    have h2 : |max β' 0 / σ N - max β 0 / σ N| ≤ |β' - β| := by
      rw [← sub_div, abs_div, abs_of_pos hσN]
      exact (div_le_self (abs_nonneg _) (hσ1 N)).trans (abs_max_sub_max_le_abs β' β 0)
    have hN4 := nat_le_pow_four N
    calc |actrl (max β' 0 / σ N) N - actrl (max β 0 / σ N) N|
        ≤ (N : ℝ) * |β' - β| := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
      _ ≤ 384 * (N : ℝ) ^ 4 * |β' - β| :=
          mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 4 by positivity])
            (abs_nonneg _)
  lin := fun β N hβ hN ↦ by
    unfold analyticProfile
    rw [max_eq_left hβ]
    have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
    have hu : β / σ N ≤ β := div_le_self hβ (hσ1 N)
    exact (actrl_lin (div_nonneg hβ hσN.le) hN).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  sq := fun β N hβ hN ↦ by
    unfold analyticProfile
    rw [max_eq_left hβ]
    have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
    have hu : β / σ N ≤ β := div_le_self hβ (hσ1 N)
    have hsq : (β / σ N) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (div_nonneg hβ hσN.le) hu 2
    exact (actrl_sq (div_nonneg hβ hσN.le) hN).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))
  clamp := fun β N ↦ by
    unfold analyticProfile
    rw [max_eq_left (le_max_right β 0)]
  zero := fun N ↦ by
    unfold analyticProfile
    rw [max_self, zero_div, actrl_zero_left]
  side_zero := fun β ↦ actrl_zero_right _
  hot := fun L hL ↦ by
    have hσL : 0 < σ L := lt_of_lt_of_le one_pos (hσ1 L)
    refine ⟨Real.sqrt (1 / σ L), Real.sqrt_pos.mpr (by positivity), fun β hβ ↦ ?_⟩
    have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
    unfold analyticProfile
    rw [max_eq_left hβ0]
    have e : Real.sqrt (1 / σ L) * Real.sqrt β = Real.sqrt (β / σ L) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / σ L) β, one_div, inv_mul_eq_div]
    rw [e]
    exact sqrt_le_exp_actrl (div_nonneg hβ0 hσL.le) hL
  double75 := fun β N h ↦ by
    have hanti : max β 0 / σ (2 * N) ≤ max β 0 / σ N :=
      div_le_div_of_nonneg_left (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 N)) (hσm (by omega))
    have h1 : analyticProfile σ β (2 * N) ≤ actrl (max β 0 / σ N) (2 * N) :=
      actrl_mono (div_nonneg (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 (2 * N))).le)
        hanti (2 * N)
    have h2 := actrl_doub_eight (max β 0 / σ N) N (by change analyticProfile σ β N ≤ 1 / 4; linarith)
    have h0 : 0 ≤ actrl (max β 0 / σ N) N := actrl_nonneg _ N
    have h' : actrl (max β 0 / σ N) N ≤ 1 / 75 := h
    have hsq : (actrl (max β 0 / σ N) N) ^ 2 ≤ 1 / 5625 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h')]
    linarith
  sharp_doub := fun β N hq ↦ by
    have h0 : 0 ≤ actrl (max β 0 / σ N) N := actrl_nonneg _ N
    have hq' : SwapDefectChain.q0_4d (actrl (max β 0 / σ N) N) ≤ Real.log 2 := hq
    have h8 := q0_ge_eight_local h0
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have ha_le : actrl (max β 0 / σ N) N ≤ 1 / 4 := by linarith
    have hF := f_sharp_ge_sixteen_sq_local h0 hq'
    have hanti : max β 0 / σ (2 * N) ≤ max β 0 / σ N :=
      div_le_div_of_nonneg_left (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 N)) (hσm (by omega))
    have h1 : analyticProfile σ β (2 * N) ≤ actrl (max β 0 / σ N) (2 * N) :=
      actrl_mono (div_nonneg (le_max_right β 0) (lt_of_lt_of_le one_pos (hσ1 (2 * N))).le)
        hanti (2 * N)
    have h2 := actrl_doub_eight (max β 0 / σ N) N ha_le
    have hsq0 : 0 ≤ (actrl (max β 0 / σ N) N) ^ 2 := sq_nonneg _
    change analyticProfile σ β (2 * N) ≤ SwapDefectSpine.F_4d_sharp (actrl (max β 0 / σ N) N)
    linarith

/-- **Q17 (`softLaws_analyticControl`):** `analyticControl` satisfies all twelve `SoftLaws`. -/
theorem softLaws_analyticControl : SoftLaws analyticControl :=
  softLaws_analyticProfile (fun _ ↦ le_rfl) monotone_const

/-- **Q19c (`analyticAt_analyticProfile`):** For every `σ ≥ 1` and every `β > 0` (including `β = 1`),
    `b ↦ analyticProfile σ b N` is real-analytic at `β`. -/
theorem analyticAt_analyticProfile {σ : ℕ → ℝ} (hσ1 : ∀ N : ℕ, 1 ≤ σ N) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) :
    AnalyticAt ℝ (fun b : ℝ ↦ analyticProfile σ b N) β := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have heq : (fun b : ℝ ↦ analyticProfile σ b 0) = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [heq]
    exact analyticAt_const
  · have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
    let g : ℝ → ℝ := fun b ↦ (1 / 2 : ℝ) * Real.log (1 + (b * (σ N)⁻¹) ^ (2 * N))
    have hg_an : AnalyticAt ℝ g β := by
      have hlin : AnalyticAt ℝ (fun b : ℝ ↦ b * (σ N)⁻¹) β := analyticAt_id.mul analyticAt_const
      have hpoly : AnalyticAt ℝ (fun b : ℝ ↦ 1 + (b * (σ N)⁻¹) ^ (2 * N)) β :=
        analyticAt_const.add (hlin.pow (2 * N))
      exact analyticAt_const.mul (hpoly.log (one_add_even_pow_pos (β * (σ N)⁻¹) N))
    refine hg_an.congr ?_
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    change g b = actrl (max b 0 / σ N) N
    rw [actrl_of_pos _ hN, max_eq_left (le_of_lt hb), div_eq_mul_inv b (σ N)]

/-- **Q15 (`analyticAt_analyticControl`):** `b ↦ analyticControl b N` is real-analytic at every
    `β > 0` (including `β = 1`). -/
theorem analyticAt_analyticControl {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    AnalyticAt ℝ (fun b : ℝ ↦ analyticControl b N) β :=
  analyticAt_analyticProfile (fun _ ↦ le_rfl) hβ N

/-- **Q19d (`abs_analyticProfile_sub_le_192`):** Lane A15's `192 N⁴` Lipschitz bound on `ℝ`. -/
theorem abs_analyticProfile_sub_le_192 {σ : ℕ → ℝ} (hσ1 : ∀ N : ℕ, 1 ≤ σ N) (β β' : ℝ) (N : ℕ) :
    |analyticProfile σ β' N - analyticProfile σ β N| ≤ 192 * (N : ℝ) ^ 4 * |β' - β| := by
  unfold analyticProfile
  have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
  have h1 := abs_actrl_sub_le_nat (div_nonneg (le_max_right β 0) hσN.le)
    (div_nonneg (le_max_right β' 0) hσN.le) N
  have h2 : |max β' 0 / σ N - max β 0 / σ N| ≤ |β' - β| := by
    rw [← sub_div, abs_div, abs_of_pos hσN]
    exact (div_le_self (abs_nonneg _) (hσ1 N)).trans (abs_max_sub_max_le_abs β' β 0)
  have hN4 := nat_le_pow_four N
  calc |actrl (max β' 0 / σ N) N - actrl (max β 0 / σ N) N|
      ≤ (N : ℝ) * |β' - β| := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
    _ ≤ 192 * (N : ℝ) ^ 4 * |β' - β| :=
        mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 4 by positivity])
          (abs_nonneg _)

/-- **Q16a (`abs_analyticControl_sub_le_192`):** Global `192 N⁴` Lipschitz bound on `analyticControl`. -/
theorem abs_analyticControl_sub_le_192 (β β' : ℝ) (N : ℕ) :
    |analyticControl β' N - analyticControl β N| ≤ 192 * (N : ℝ) ^ 4 * |β' - β| :=
  abs_analyticProfile_sub_le_192 (fun _ ↦ le_rfl) β β' N

/-- **Q16b (`hasDerivAt_analyticProfile_pos`):** Strictly positive coupling derivative at every `β > 0, N > 0`. -/
theorem hasDerivAt_analyticProfile_pos {σ : ℕ → ℝ} (hσ1 : ∀ N : ℕ, 1 ≤ σ N) {β : ℝ} (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) :
    ∃ d' : ℝ, 0 < d' ∧ HasDerivAt (fun b : ℝ ↦ analyticProfile σ b N) d' β := by
  have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
  set u := β * (σ N)⁻¹
  have hu : 0 < u := mul_pos hβ (inv_pos.mpr hσN)
  set d₀ : ℝ := (N : ℝ) * u ^ (2 * N - 1) / (1 + u ^ (2 * N)) * (σ N)⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd₀_pos : 0 < d₀ := by
    dsimp [d₀]
    exact mul_pos (div_pos (mul_pos hNpos (pow_pos hu _)) (one_add_even_pow_pos u N))
      (inv_pos.mpr hσN)
  refine ⟨d₀, hd₀_pos, ?_⟩
  have hlin : HasDerivAt (fun b : ℝ ↦ b * (σ N)⁻¹) (1 * (σ N)⁻¹) β :=
    (hasDerivAt_id β).mul_const (σ N)⁻¹
  have hpow : HasDerivAt (fun b : ℝ ↦ 1 + (b * (σ N)⁻¹) ^ (2 * N))
      ((((2 * N : ℕ) : ℝ) * u ^ (2 * N - 1)) * (1 * (σ N)⁻¹)) β :=
    (hlin.pow (2 * N)).const_add 1
  have hlog := (hpow.log (one_add_even_pow_pos u N).ne').const_mul (1 / 2 : ℝ)
  have hcomp : HasDerivAt (fun b : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + (b * (σ N)⁻¹) ^ (2 * N))) d₀ β := by
    convert hlog using 1
    dsimp [d₀]
    push_cast
    ring
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ] with b hb
  unfold analyticProfile
  rw [actrl_of_pos _ hN, max_eq_left (le_of_lt hb), div_eq_mul_inv b (σ N)]

theorem hasDerivAt_analyticControl_pos {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    ∃ d' : ℝ, 0 < d' ∧ HasDerivAt (fun b : ℝ ↦ analyticControl b N) d' β :=
  hasDerivAt_analyticProfile_pos (fun _ ↦ le_rfl) hβ hN

/-- **Q16c (`strictMonoOn_analyticProfile`):** Strict monotonicity on `(0, +∞)` at every `N > 0`. -/
theorem strictMonoOn_analyticProfile {σ : ℕ → ℝ} (hσ1 : ∀ N : ℕ, 1 ≤ σ N) {N : ℕ} (hN : 0 < N) :
    StrictMonoOn (fun b : ℝ ↦ analyticProfile σ b N) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  dsimp [analyticProfile]
  rw [max_eq_left ha0.le, max_eq_left hb0.le, actrl_of_pos _ hN, actrl_of_pos _ hN]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  have hdiv_lt : a / σ N < b / σ N := div_lt_div_of_pos_right hab hσN
  have hpow_lt : (a / σ N) ^ (2 * N) < (b / σ N) ^ (2 * N) :=
    pow_lt_pow_left₀ hdiv_lt (div_nonneg ha0.le hσN.le) (by omega)
  exact Real.log_lt_log (one_add_even_pow_pos _ N) (by linarith)

theorem strictMonoOn_analyticControl {N : ℕ} (hN : 0 < N) :
    StrictMonoOn (fun b : ℝ ↦ analyticControl b N) (Set.Ioi 0) :=
  strictMonoOn_analyticProfile (fun _ ↦ le_rfl) hN

theorem analyticControl_level_subsingleton {N : ℕ} (hN : 0 < N) (c : ℝ) :
    {β : ℝ | 0 < β ∧ analyticControl β N = c}.Subsingleton := by
  intro a ha b hb
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have := strictMonoOn_analyticControl hN ha.1 hb.1 hlt
    linarith [ha.2, hb.2]
  · rfl
  · exfalso
    have := strictMonoOn_analyticControl hN hb.1 ha.1 hgt
    linarith [ha.2, hb.2]

/-- **Q18 (`analyticControl_not_unboundedCold` & `analyticControl_no_rate`):** Every `β ≥ 1` and
    `N > 0` has `analyticControl β N > 1 / 80`, so `analyticControl` violates `(UNB)` and `ColdWithARate`. -/
theorem analyticControl_hot_of_one_le {β : ℝ} (hβ : 1 ≤ β) {N : ℕ} (hN : 0 < N) :
    1 / 80 < analyticControl β N := by
  unfold analyticControl analyticProfile
  rw [max_eq_left (le_trans zero_le_one hβ), div_one]
  exact actrl_gt_bar_of_one_le hβ hN

theorem analyticControl_not_unboundedCold : ¬ UnboundedCold analyticControl := by
  intro hU
  obtain ⟨β, hβ, N, hN, hcold⟩ := hU 1
  exact not_lt_of_ge hcold (analyticControl_hot_of_one_le hβ hN)

theorem analyticControl_no_rate : IsEmpty (ColdWithARate analyticControl) :=
  ⟨fun c ↦ analyticControl_not_unboundedCold (unboundedCold_of_coldWithARate c)⟩

lemma analyticProfile_cold_of_le {σ : ℕ → ℝ} (hσ1 : ∀ N : ℕ, 1 ≤ σ N) {β : ℝ} {N : ℕ}
    (hN : 0 < N) (hβ : β ≤ σ N / 80) :
    analyticProfile σ β N ≤ 1 / 80 := by
  have hσN : 0 < σ N := lt_of_lt_of_le one_pos (hσ1 N)
  unfold analyticProfile
  have hu : max β 0 / σ N ≤ 1 / 80 := by
    rw [div_le_iff₀ hσN]
    have hm : max β 0 ≤ σ N / 80 := max_le hβ (by positivity)
    linarith
  have hu0 : 0 ≤ max β 0 / σ N := div_nonneg (le_max_right β 0) hσN.le
  rw [actrl_of_pos _ hN]
  have hpow : (max β 0 / σ N) ^ (2 * N) ≤ (1 / 80 : ℝ) ^ 2 := by
    have h1 : (max β 0 / σ N) ^ (2 * N) ≤ (1 / 80 : ℝ) ^ (2 * N) :=
      pow_le_pow_left₀ hu0 hu (2 * N)
    have h2 : (1 / 80 : ℝ) ^ (2 * N) ≤ (1 / 80 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact h1.trans h2
  have hlog := log_one_add_le_self (pow_nonneg hu0 (2 * N))
  linarith

/-- **Q19e (`logAnalyticProfile_rate` & `logAnalyticProfile_unboundedCold`):** `analyticProfile logScale`
    inhabits `ColdWithARate` and `UnboundedCold`. -/
theorem logAnalyticProfile_rate : Nonempty (ColdWithARate (analyticProfile logScale)) := by
  refine ⟨{
    M := 1
    hM := one_pos
    β_lo := 1 / 80
    δ := 1 / 80
    hδ := by norm_num
    β_cold := fun m ↦ logScale (rungN 1 m) / 80
    hβ_lin := fun m ↦ ?_
    hcold := fun m ↦ analyticProfile_cold_of_le one_le_logScale (rungN_pos one_pos m) le_rfl }⟩
  have hlog : Nat.log 13 (rungN 1 m) = m := by
    unfold rungN
    rw [mul_one]
    exact Nat.log_pow (by norm_num) m
  unfold logScale
  rw [hlog]
  linarith

theorem logAnalyticProfile_unboundedCold : UnboundedCold (analyticProfile logScale) := by
  obtain ⟨c⟩ := logAnalyticProfile_rate
  exact unboundedCold_of_coldWithARate c

/-- **Q20 (`unboundedCold_independent_of_softLaws_and_analytic`):**
    The twelve `SoftLaws` together with real-analyticity on `(0, +∞)`, global `192 N⁴` Lipschitz
    continuity, and strict monotonicity in `β` neither give nor exclude `(UNB)` (nor `ColdWithARate`). -/
theorem unboundedCold_independent_of_softLaws_and_analytic :
    (∃ A : ℝ → ℕ → ℝ,
      SoftLaws A ∧
      (∀ {β : ℝ}, 0 < β → ∀ N : ℕ, AnalyticAt ℝ (fun b : ℝ ↦ A b N) β) ∧
      (∀ (β β' : ℝ) (N : ℕ), |A β' N - A β N| ≤ 192 * (N : ℝ) ^ 4 * |β' - β|) ∧
      (∀ {N : ℕ}, 0 < N → StrictMonoOn (fun b : ℝ ↦ A b N) (Set.Ioi 0)) ∧
      ¬ UnboundedCold A ∧ IsEmpty (ColdWithARate A)) ∧
    (∃ A : ℝ → ℕ → ℝ,
      SoftLaws A ∧
      (∀ {β : ℝ}, 0 < β → ∀ N : ℕ, AnalyticAt ℝ (fun b : ℝ ↦ A b N) β) ∧
      (∀ (β β' : ℝ) (N : ℕ), |A β' N - A β N| ≤ 192 * (N : ℝ) ^ 4 * |β' - β|) ∧
      (∀ {N : ℕ}, 0 < N → StrictMonoOn (fun b : ℝ ↦ A b N) (Set.Ioi 0)) ∧
      UnboundedCold A ∧ Nonempty (ColdWithARate A)) :=
  ⟨⟨analyticControl,
      softLaws_analyticControl,
      fun hβ N ↦ analyticAt_analyticControl hβ N,
      abs_analyticControl_sub_le_192,
      fun hN ↦ strictMonoOn_analyticControl hN,
      analyticControl_not_unboundedCold,
      analyticControl_no_rate⟩,
    ⟨analyticProfile logScale,
      softLaws_analyticProfile one_le_logScale logScale_mono,
      fun hβ N ↦ analyticAt_analyticProfile one_le_logScale hβ N,
      abs_analyticProfile_sub_le_192 one_le_logScale,
      fun hN ↦ strictMonoOn_analyticProfile one_le_logScale hN,
      logAnalyticProfile_unboundedCold,
      logAnalyticProfile_rate⟩⟩

/-- Sub-linear scale `sqrtRungScale N := 1 + √(log₁₃ N)`: grows to `+∞` as `1 + √m` along 13-ary
    rungs yet strictly slower than any linear rate `β_lo + m * δ`. -/
def sqrtRungScale (N : ℕ) : ℝ := 1 + Real.sqrt (Nat.log 13 N : ℝ)

lemma one_le_sqrtRungScale (N : ℕ) : 1 ≤ sqrtRungScale N := by
  unfold sqrtRungScale
  linarith [Real.sqrt_nonneg (Nat.log 13 N : ℝ)]

lemma sqrtRungScale_mono : Monotone sqrtRungScale := by
  intro a b hab
  unfold sqrtRungScale
  have hlog : (Nat.log 13 a : ℝ) ≤ (Nat.log 13 b : ℝ) := Nat.cast_le.mpr (Nat.log_mono_right hab)
  linarith [Real.sqrt_le_sqrt hlog]

/-- Real-analytic model `sqrtAnalyticModel := analyticProfile sqrtRungScale` separating
    `ColdUnbounded` from `ColdWithARate`. -/
def sqrtAnalyticModel : ℝ → ℕ → ℝ := analyticProfile sqrtRungScale

end AnalyticControl

end Aperanton.UnboundedCold

#print axioms Aperanton.UnboundedCold.cold_from_some_side_on_of_unbounded
#print axioms Aperanton.UnboundedCold.unboundedCold_iff_tendsto_lastColdOf
#print axioms Aperanton.UnboundedCold.unboundedCold_iff_tendsto_lastColdScheduleOf
#print axioms Aperanton.UnboundedCold.isOpen_coldCouplingsOf
#print axioms Aperanton.UnboundedCold.unboundedCold_of_coldWithARate
#print axioms Aperanton.UnboundedCold.control_not_unboundedCold
#print axioms Aperanton.UnboundedCold.unboundedCold_independent_of_softLaws
#print axioms Aperanton.UnboundedCold.softLaws_analyticControl
#print axioms Aperanton.UnboundedCold.analyticAt_analyticControl
#print axioms Aperanton.UnboundedCold.abs_analyticControl_sub_le_192
#print axioms Aperanton.UnboundedCold.hasDerivAt_analyticControl_pos
#print axioms Aperanton.UnboundedCold.analyticControl_level_subsingleton
#print axioms Aperanton.UnboundedCold.analyticControl_not_unboundedCold
#print axioms Aperanton.UnboundedCold.unboundedCold_independent_of_softLaws_and_analytic
