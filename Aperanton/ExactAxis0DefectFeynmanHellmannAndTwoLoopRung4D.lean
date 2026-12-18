/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SwapDefectTraceRung4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Exact Axis-0 Feynman–Hellmann Integral and Time-Doubled Trace Rung (`EFHR1`–`EFHR4`)

Eliminates truncation-dependent eigenvalue matching (`normTrace β' K (2N) ≤ normTrace β K N`) from
the `TraceRung` / `W9Walk` step (`Aperanton.SwapDefectTraceRung4D`) by combining **fixed-coupling
excited-trace squaring** (`normTrace β K (2N) - 1 ≤ (normTrace β K N - 1)^2`) with the **exact
Fundamental Theorem of Calculus / Feynman–Hellmann integral** for `exactAxis0Defect` on the
already-doubled torus:

1. **`EFHR1` (`doubledTime_swapDefect4D_le_of_bar_nine_hundred`,
   `doubledTime_swapDefect4D_le_of_aW_four`):**
   At any coupling `β ≥ 0` and side `N > 0` where `swapDefect4D G (charPlaq G R) β N ≤ 1 / 900`
   (in particular whenever `≤ W9Walk.aW 4`), `TraceRung` gives `exactAxis0Defect G R β N (slice4 N)
   ≤ 9 / 1000`, forcing `normTrace G (slice4 N) R β K N - 1 ≤ 1 / 200` eventually, squaring at
   doubled time to `normTrace G (slice4 N) R β K (2 * N) - 1 ≤ 1 / 40000` eventually, and sending
   `K → ∞` to `swapDefect4D G (charPlaq G R) β (2 * N) = exactAxis0Defect G R β (2 * N) (slice4 N)
   ≤ 1 / 20000` (`< 1 / 19000`, leaving `249 / 20000` below `1 / 80`).
2. **`EFHR2` (`meanPlaq4D`, `card_plaquette4D_cons4`,
   `hasDerivAt_exactAxis0Defect_and_meanPlaq_diff`,
   `exactAxis0Defect_sub_eq_intervalIntegral`,
   `exactAxis0Defect_doubleSlice4_sub_eq_intervalIntegral`):**
   Proves `HasDerivAt` and the exact Feynman–Hellmann interval-integral identity for
   `exactAxis0Defect G R β' L M - exactAxis0Defect G R β L M` at every real `(β, β')` (with zero
   `1 / d` factor in `wilsonBoltzmann4D s β U = exp(β * plaqSum s U)`), rewritten via per-plaquette
   expectations `meanPlaq4D` with exact volume factor `12 * L * ∏ a, M a` (`= 24 * N^4` on
   `(2N) × N³` vs `(4N) × N³`, and `= 1536 * N^4 = 96 * (2N)^4` on `cons4 (2N) (slice4 N) =
   boxHalf4D (2N)` vs `cons4 (4N) (slice4 N) = boxFull4D (2N)`).
3. **`EFHR3` (`swapDefect4D_rung_of_finiteTime_plaquette_shift`,
   `walk_of_finiteTime_plaquette_shift`, `twoLoopStep_cold_rung_of_plaquette_shift`,
   `unboundedCold_of_fiveStep_twoLoop_plaquette_shift`):**
   Combines `EFHR1` + `EFHR2` + `TSB1` (`tendsto_faithfulTwoLoopStep`): if on `[β, β']` the
   finite-time per-plaquette shift between `cons4 (2N) (slice4 N)` and `cons4 (4N) (slice4 N)`
   satisfies `(β' - β) * (1536 * N^4) * (meanPlaq_{2N}(u) - meanPlaq_{4N}(u)) ≤ 249 / 20000`, then
   `swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80`, feeding both `W9Walk` (`32^J * L_star`) and
   a self-propagating `5`-step `faithfulTwoLoopBetaSchedule` reduction of `UnboundedCold`.
4. **`EFHR4` (`u1FundRep4D`, `zero_coupling_and_smallStep_cold_dyadic8`,
   `margin_and_carrier_foils`):**
   Unconditional `N_m = 2^m * 8` (`∀ m`) zero-coupling exactness, global `3072 * d * N_m^4`
   Lipschitz control, unconditional small-step coldness on `SU(2)`, `SU(3)`, and `U(1)` (`Circle`),
   plus contrast controls refuting bent `250 / 20000` / `1 / 800` / `aW 3` margins and abelian
   `U(1)` / non-simply-connected `SO(3)` carriers.

## Attribution & Candor (`W = 0` on classical tools)

Transfer-matrix positivity, Cauchy–Schwarz trace squaring, and Fundamental Theorem of Calculus
differentiation of log-partition functions (Feynman–Hellmann) are classical (`W = 0`).

## What this file does not prove

* In `EFHR3`, the `N`-uniform `O(N⁻⁴)` decay of `meanPlaq4D ... (cons4 (2N) (slice4 N)) -
  meanPlaq4D ... (cons4 (4N) (slice4 N))` across macroscopic two-loop steps `Δβ_m = Θ(1)` is an
  explicit hypothesis; only the crude `|meanPlaq4D| ≤ d` bound (`Δβ = O(N⁻⁴)` in `EFHR4`) is
  proved unconditionally here.
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved. The
  four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys
open Aperanton.TraceRung
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

noncomputable section

/-! ## Section 1 (`EFHR1`): Fixed-Coupling Trace Squaring at `1 / 900` (`≤ 1 / 20000`) -/

/-- **`EFHR1` (`doubledTime_swapDefect4D_le_of_bar_nine_hundred`).**
    Unconditional fixed-coupling super-contraction at the `1 / 900` bar: whenever `0 ≤ β`,
    `[NeZero N]`, and `swapDefect4D G (charPlaq G R) β N ≤ 1 / 900`, the half-time defect over
    `slice4 N` is `≤ 9 / 1000`, the excited trace at time `N` is eventually `≤ 1 / 200`, the
    excited trace at time `2 * N` squares to eventually `≤ 1 / 40000`, and both
    `exactAxis0Defect G R β (2 * N) (slice4 N)` and `swapDefect4D G (charPlaq G R) β (2 * N)` lie
    at most `1 / 20000` (`< 1 / 19000`, leaving `1 / 80 - 1 / 20000 = 249 / 20000` headroom). -/
theorem doubledTime_swapDefect4D_le_of_bar_nine_hundred
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    exactAxis0Defect G R β N (slice4 N) ≤ 9 / 1000 ∧
    (∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) R β K N - 1 ≤ 1 / 200) ∧
    (∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) R β K (2 * N) - 1 ≤ 1 / 40000) ∧
    exactAxis0Defect G R β (2 * N) (slice4 N) ≤ 1 / 20000 ∧
    exactAxis0Defect G R β (2 * N) (slice4 N) < 1 / 19000 ∧
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 20000 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  obtain ⟨hdbl_eq, _, hDq⟩ := kernel_box_facts G R hβ N
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA0 hA
  have hD_le : exactAxis0Defect G R β N (slice4 N) ≤ 9 / 1000 := (hDq hq1).trans hq0
  have htN := tendsto_polyAxis0Defect G R hβ N (slice4 N)
  have hev_D : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K N (slice4 N) < 91 / 10000 :=
    htN.eventually (gt_mem_nhds (by linarith))
  have hev_S : ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) R β K N - 1 ≤ 1 / 200 := by
    filter_upwards [hev_D] with K hK
    obtain ⟨hS0, hQ0, hQS, hQS2⟩ := normTrace_facts G R hβ (slice4 N) K N
    have e := polyAxis0Defect_eq_normTrace G R (K := K) hβ N hN (slice4 N)
    set D : ℝ := polyAxis0Defect G R β K N (slice4 N)
    set S : ℝ := normTrace G (slice4 N) R β K N - 1
    set Q : ℝ := normTrace G (slice4 N) R β K (2 * N) - 1
    have eS : normTrace G (slice4 N) R β K N = 1 + S := by simp [S]
    have eQ : normTrace G (slice4 N) R β K (2 * N) = 1 + Q := by simp [Q]
    have hDform : D = 2 * Real.log (1 + S) - Real.log (1 + Q) := by rw [← eS, ← eQ]; exact e
    have hD1 : 2 * Real.log (1 + S) - Real.log (1 + Q) < 1 := by rw [← hDform]; linarith
    have hkey := two_mul_le_of_defect_scalar hS0 hQ0 hQS hQS2 hD1
    rw [← hDform] at hkey
    have h1D : (9909 / 10000 : ℝ) ^ 2 ≤ (1 - D) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hmul := mul_le_mul_of_nonneg_left h1D (by linarith : (0 : ℝ) ≤ 2 * S)
    have hcap : 2 * S * (9909 / 10000 : ℝ) ^ 2 ≤ 91 / 10000 := by linarith
    norm_num at hcap
    linarith
  have hev_Q : ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) R β K (2 * N) - 1 ≤ 1 / 40000 := by
    filter_upwards [hev_S] with K hS_le
    obtain ⟨hS0, _, _, hQS2⟩ := normTrace_facts G R hβ (slice4 N) K N
    have hsq : (normTrace G (slice4 N) R β K N - 1) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hS0 hS_le 2
    linarith [show (1 / 200 : ℝ) ^ 2 = 1 / 40000 by norm_num]
  have hev_poly2N : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 1 / 20000 := by
    filter_upwards [hev_Q] with K hQ_le
    have e2 := polyAxis0Defect_eq_normTrace G R (K := K) hβ (2 * N) h2N (slice4 N)
    obtain ⟨hQ0, hR0, _, _⟩ := normTrace_facts G R hβ (slice4 N) K (2 * N)
    have hT2_pos : 0 < normTrace G (slice4 N) R β K (2 * N) := by linarith
    have hT4_ge1 : 1 ≤ normTrace G (slice4 N) R β K (2 * (2 * N)) := by linarith
    have hlog4 : 0 ≤ Real.log (normTrace G (slice4 N) R β K (2 * (2 * N))) :=
      Real.log_nonneg hT4_ge1
    have hlog2 : Real.log (normTrace G (slice4 N) R β K (2 * N)) ≤
        normTrace G (slice4 N) R β K (2 * N) - 1 :=
      Real.log_le_sub_one_of_pos hT2_pos
    rw [e2]
    linarith
  have ht2N := tendsto_polyAxis0Defect G R hβ (2 * N) (slice4 N)
  have hexact_2N : exactAxis0Defect G R β (2 * N) (slice4 N) ≤ 1 / 20000 :=
    le_of_tendsto ht2N hev_poly2N
  have hlt_19000 : exactAxis0Defect G R β (2 * N) (slice4 N) < 1 / 19000 := by
    linarith
  have hswap_2N : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 20000 := by
    rw [hdbl_eq]; exact hexact_2N
  exact ⟨hD_le, hev_S, hev_Q, hexact_2N, hlt_19000, hswap_2N⟩

/-- **`EFHR1` (`doubledTime_swapDefect4D_le_of_aW_four`).**
    Specialization of `EFHR1` to the four-doubling `Theorem W` bar `W9Walk.aW 4` (`≤ 1 / 900`). -/
theorem doubledTime_swapDefect4D_le_of_aW_four
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ W9Walk.aW 4) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 20000 ∧
    exactAxis0Defect G R β (2 * N) (slice4 N) ≤ 1 / 20000 := by
  have h := doubledTime_swapDefect4D_le_of_bar_nine_hundred G R hβ N (hA.trans aW_four_le)
  exact ⟨h.2.2.2.2.2, h.2.2.2.1⟩

/-! ## Section 2 (`EFHR2`): Exact Feynman–Hellmann Derivative & Integral of `exactAxis0Defect` -/

/-- **`EFHR2` (`meanPlaq4D`).** Per-plaquette average action expectation
    `|Plaquette4D N|⁻¹ * E_β[plaqSum s]` under `ymExpect4D G s β N` (recall
    `wilsonBoltzmann4D s β U = exp(β * plaqSum s U)` carries no `1 / d` factor). -/
def meanPlaq4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ymExpect4D G s β N (plaqSum s) / (Fintype.card (Plaquette4D N) : ℝ)

private lemma ymExpect4D_plaqSum_congr_sides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {N₁ N₂ : Fin 4 → ℕ}
    [h1 : ∀ μ, NeZero (N₁ μ)] [h2 : ∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) :
    ymExpect4D G s β N₁ (plaqSum s) = ymExpect4D G s β N₂ (plaqSum s) := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

private lemma meanPlaq4D_congr_sides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {N₁ N₂ : Fin 4 → ℕ}
    [h1 : ∀ μ, NeZero (N₁ μ)] [h2 : ∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) :
    meanPlaq4D G s β N₁ = meanPlaq4D G s β N₂ := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- **`EFHR2` (`card_plaquette4D_cons4`).** Exact plaquette counts on `cons4 L M` (`6 * L * ∏ M a`),
    on `(2 * N) × N³` (`12 * N^4`, so `2 * |Plaq| = 24 * N^4`), and on `cons4 (2 * N) (slice4 N) =
    boxHalf4D (2 * N)` (`768 * N^4 = 48 * (2 * N)^4`, so `2 * |Plaq| = 1536 * N^4 =
    96 * (2 * N)^4`). -/
theorem card_plaquette4D_cons4 (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (N : ℕ) [NeZero N] :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    letI : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
    Fintype.card (Plaquette4D (cons4 L M)) = 6 * L * ∏ a : Fin 3, M a ∧
    Fintype.card (Plaquette4D (cons4 (2 * N) (fun _ ↦ N))) = 12 * N ^ 4 ∧
    Fintype.card (Plaquette4D (cons4 (2 * N) (slice4 N))) = 768 * N ^ 4 ∧
    Fintype.card (Plaquette4D (cons4 (4 * N) (slice4 N))) = 1536 * N ^ 4 := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  have hgen : ∀ (L' : ℕ) [NeZero L'] (M' : Fin 3 → ℕ) [∀ a, NeZero (M' a)],
      Fintype.card (Plaquette4D (cons4 L' M')) = 6 * L' * ∏ a : Fin 3, M' a := by
    intro L' _ M' _
    rw [card_plaquette4D, Fin.prod_univ_succ, cons4_zero]
    simp only [cons4_succ]
    ring
  refine ⟨hgen L M, ?_, ?_, ?_⟩
  · rw [hgen (2 * N) (fun _ ↦ N), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · rw [hgen (2 * N) (slice4 N)]
    unfold slice4
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · rw [hgen (4 * N) (slice4 N)]
    unfold slice4
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

private lemma ymExpect4D_plaqSum_eq_card_mul_meanPlaq4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (plaqSum s) =
      (Fintype.card (Plaquette4D N) : ℝ) * meanPlaq4D G s β N := by
  have hc_pos : 0 < Fintype.card (Plaquette4D N) := by
    rw [card_plaquette4D]
    exact Nat.mul_pos (by decide) (Finset.prod_pos fun μ _ ↦ Nat.pos_of_ne_zero (NeZero.ne (N μ)))
  have hc_ne : (Fintype.card (Plaquette4D N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  unfold meanPlaq4D
  exact (mul_div_cancel₀ _ hc_ne).symm

/-- **`EFHR2` (`hasDerivAt_exactAxis0Defect_and_meanPlaq_diff`).**
    At every real coupling `u : ℝ` (including `u ≤ 0`, since `exactAxis0Defect` is unclamped),
    `exactAxis0Defect G R · L M` has exact derivative
    `2 * E_{u, cons4 L M}[plaqSum] - E_{u, cons4 (2L) M}[plaqSum]`, which equals
    `(12 * L * ∏ a, M a) * (meanPlaq4D G (charPlaq G R) u (cons4 L M) -
      meanPlaq4D G (charPlaq G R) u (cons4 (2L) M))`. -/
theorem hasDerivAt_exactAxis0Defect_and_meanPlaq_diff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (u : ℝ)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    let s := charPlaq G R
    HasDerivAt (fun b : ℝ ↦ exactAxis0Defect G R b L M)
      (2 * ymExpect4D G s u (cons4 L M) (plaqSum s) -
        ymExpect4D G s u (cons4 (2 * L) M) (plaqSum s)) u ∧
    2 * ymExpect4D G s u (cons4 L M) (plaqSum s) -
        ymExpect4D G s u (cons4 (2 * L) M) (plaqSum s) =
      (12 * (L : ℝ) * ∏ a : Fin 3, (M a : ℝ)) *
        (meanPlaq4D G s u (cons4 L M) - meanPlaq4D G s u (cons4 (2 * L) M)) := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  intro s
  have hs : Continuous s := continuous_charPlaq G R
  have hd1 := (hasDerivAt_log_wilsonPartition4D hs u (cons4 L M)).const_mul 2
  have hd2 := hasDerivAt_log_wilsonPartition4D hs u (cons4 (2 * L) M)
  have hderiv : HasDerivAt (fun b : ℝ ↦ exactAxis0Defect G R b L M)
      (2 * ymExpect4D G s u (cons4 L M) (plaqSum s) -
        ymExpect4D G s u (cons4 (2 * L) M) (plaqSum s)) u :=
    (hd1.sub hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hderiv, ?_⟩
  rw [ymExpect4D_plaqSum_eq_card_mul_meanPlaq4D s u (cons4 L M),
    ymExpect4D_plaqSum_eq_card_mul_meanPlaq4D s u (cons4 (2 * L) M)]
  have hc1 : (Fintype.card (Plaquette4D (cons4 L M)) : ℝ) =
      6 * (L : ℝ) * ∏ a : Fin 3, (M a : ℝ) := by
    rw [(card_plaquette4D_cons4 L M 1).1]
    push_cast
    ring
  have hc2 : (Fintype.card (Plaquette4D (cons4 (2 * L) M)) : ℝ) =
      12 * (L : ℝ) * ∏ a : Fin 3, (M a : ℝ) := by
    rw [(card_plaquette4D_cons4 (2 * L) M 1).1]
    push_cast
    ring
  rw [hc1, hc2]
  ring

/-- **`EFHR2` (`exactAxis0Defect_sub_eq_intervalIntegral`).**
    Exact Fundamental Theorem of Calculus / Feynman–Hellmann integral identity for
    `exactAxis0Defect` on any axis-0 extent `L > 0` and spatial slice `M` across any `β, β' : ℝ`. -/
theorem exactAxis0Defect_sub_eq_intervalIntegral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β β' : ℝ)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    let s := charPlaq G R
    exactAxis0Defect G R β' L M - exactAxis0Defect G R β L M =
      (∫ u in β..β',
        (2 * ymExpect4D G s u (cons4 L M) (plaqSum s) -
          ymExpect4D G s u (cons4 (2 * L) M) (plaqSum s))) ∧
    exactAxis0Defect G R β' L M - exactAxis0Defect G R β L M =
      ∫ u in β..β',
        (12 * (L : ℝ) * ∏ a : Fin 3, (M a : ℝ)) *
          (meanPlaq4D G s u (cons4 L M) - meanPlaq4D G s u (cons4 (2 * L) M)) := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  intro s
  have hs : Continuous s := continuous_charPlaq G R
  have hc1 : Continuous (fun u : ℝ ↦ ymExpect4D G s u (cons4 L M) (plaqSum s)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_ymExpect4D_plaqSum hs u (cons4 L M)).continuousAt
  have hc2 : Continuous (fun u : ℝ ↦ ymExpect4D G s u (cons4 (2 * L) M) (plaqSum s)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_ymExpect4D_plaqSum hs u (cons4 (2 * L) M)).continuousAt
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ 2 * ymExpect4D G s u (cons4 L M) (plaqSum s) -
        ymExpect4D G s u (cons4 (2 * L) M) (plaqSum s)) volume β β' :=
    ((continuous_const.mul hc1).sub hc2).intervalIntegrable β β'
  have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (hasDerivAt_exactAxis0Defect_and_meanPlaq_diff G R u L M).1) hint).symm
  refine ⟨hftc, hftc.trans ?_⟩
  exact intervalIntegral.integral_congr fun u _ ↦
    (hasDerivAt_exactAxis0Defect_and_meanPlaq_diff G R u L M).2

/-- **`EFHR2` (`exactAxis0Defect_doubleSlice4_sub_eq_intervalIntegral`).**
    Specialization of `EFHR2` to the doubled time `2 * N` on `slice4 N` (`cons4 (2 * N) (slice4 N)
    = boxHalf4D (2 * N)`, `cons4 (4 * N) (slice4 N) = boxFull4D (2 * N)`), identifying both the
    raw `plaqSum` form and the `1536 * N^4` (`= 96 * (2N)^4`) per-plaquette `meanPlaq4D` shift
    integral, and equating the difference with `swapDefect4D` whenever `0 ≤ β, β'`. -/
theorem exactAxis0Defect_doubleSlice4_sub_eq_intervalIntegral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β β' : ℝ) (N : ℕ) [NeZero N] :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    letI : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
    let s := charPlaq G R
    exactAxis0Defect G R β' (2 * N) (slice4 N) - exactAxis0Defect G R β (2 * N) (slice4 N) =
      (∫ u in β..β',
        (2 * ymExpect4D G s u (cons4 (2 * N) (slice4 N)) (plaqSum s) -
          ymExpect4D G s u (cons4 (4 * N) (slice4 N)) (plaqSum s))) ∧
    exactAxis0Defect G R β' (2 * N) (slice4 N) - exactAxis0Defect G R β (2 * N) (slice4 N) =
      (∫ u in β..β',
        (1536 * (N : ℝ) ^ 4) *
          (meanPlaq4D G s u (cons4 (2 * N) (slice4 N)) -
            meanPlaq4D G s u (cons4 (4 * N) (slice4 N)))) ∧
    (0 ≤ β → 0 ≤ β' →
      swapDefect4D G s β' (2 * N) - swapDefect4D G s β (2 * N) =
        ∫ u in β..β',
          (1536 * (N : ℝ) ^ 4) *
            (meanPlaq4D G s u (cons4 (2 * N) (slice4 N)) -
              meanPlaq4D G s u (cons4 (4 * N) (slice4 N)))) := by
  have h2N_nz : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  have : NeZero (2 * (2 * N)) := ⟨mul_ne_zero two_ne_zero h2N_nz.ne⟩
  intro s
  have hside4 : cons4 (2 * (2 * N)) (slice4 N) = cons4 (4 * N) (slice4 N) := by
    ext μ; refine Fin.cases ?_ (fun _ ↦ rfl) μ; simp [cons4]; ring
  obtain ⟨hraw, hmp⟩ := exactAxis0Defect_sub_eq_intervalIntegral G R β β' (2 * N) (slice4 N)
  have h1 : exactAxis0Defect G R β' (2 * N) (slice4 N) -
      exactAxis0Defect G R β (2 * N) (slice4 N) =
      ∫ u in β..β',
        (2 * ymExpect4D G s u (cons4 (2 * N) (slice4 N)) (plaqSum s) -
          ymExpect4D G s u (cons4 (4 * N) (slice4 N)) (plaqSum s)) := by
    refine hraw.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
    rw [ymExpect4D_plaqSum_congr_sides s u hside4]
  have h2 : exactAxis0Defect G R β' (2 * N) (slice4 N) -
      exactAxis0Defect G R β (2 * N) (slice4 N) =
      ∫ u in β..β',
        (1536 * (N : ℝ) ^ 4) *
          (meanPlaq4D G s u (cons4 (2 * N) (slice4 N)) -
            meanPlaq4D G s u (cons4 (4 * N) (slice4 N))) := by
    refine hmp.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
    rw [meanPlaq4D_congr_sides s u hside4]
    have hvol : 12 * ((2 * N : ℕ) : ℝ) * ∏ a : Fin 3, (slice4 N a : ℝ) = 1536 * (N : ℝ) ^ 4 := by
      unfold slice4
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    rw [hvol]
  refine ⟨h1, h2, fun hβ hβ' ↦ ?_⟩
  rw [(kernel_box_facts G R hβ' N).1, (kernel_box_facts G R hβ N).1]
  exact h2

/-! ## Section 3 (`EFHR3`): Truncation-Free Rung & Two-Loop Schedule Bridges -/

/-- **`EFHR3` (`swapDefect4D_rung_of_finiteTime_plaquette_shift`).**
    Truncation-free replacement for `TraceRung.swapDefect4D_rung_of_trace_comparison`: if
    `0 ≤ β ≤ β'`, `swapDefect4D G (charPlaq G R) β N ≤ 1 / 900`, and for every `u ∈ Set.Icc β β'`
    the finite-time per-plaquette expectation shift between `cons4 (2 * N) (slice4 N)` and
    `cons4 (4 * N) (slice4 N)` satisfies
    `(β' - β) * (1536 * N^4) * (meanPlaq_{2N}(u) - meanPlaq_{4N}(u)) ≤ 249 / 20000`,
    then `swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80`. -/
theorem swapDefect4D_rung_of_finiteTime_plaquette_shift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β β' : ℝ}
    (hβ : 0 ≤ β) (hβ_le : β ≤ β') (N : ℕ) [NeZero N]
    (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (hshift : letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      letI : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
      ∀ u ∈ Set.Icc β β',
        (β' - β) * (1536 * (N : ℝ) ^ 4) *
          (meanPlaq4D G (charPlaq G R) u (cons4 (2 * N) (slice4 N)) -
            meanPlaq4D G (charPlaq G R) u (cons4 (4 * N) (slice4 N))) ≤ 249 / 20000) :
    swapDefect4D G (charPlaq G R) β' (2 * N) ≤ 1 / 80 := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  set s := charPlaq G R
  have hβ' : 0 ≤ β' := hβ.trans hβ_le
  have hbase := (doubledTime_swapDefect4D_le_of_bar_nine_hundred G R hβ N hA).2.2.2.2.2
  rcases eq_or_lt_of_le hβ_le with rfl | hlt
  · linarith
  · have hstep_pos : 0 < β' - β := sub_pos.mpr hlt
    have hs : Continuous s := continuous_charPlaq G R
    have hcont_mp : ∀ (M' : Fin 4 → ℕ) [∀ μ, NeZero (M' μ)],
        Continuous (fun u : ℝ ↦ meanPlaq4D G s u M') := by
      intro M' _
      unfold meanPlaq4D
      exact (continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_ymExpect4D_plaqSum hs u M').continuousAt).div_const _
    let φ : ℝ → ℝ := fun u ↦
      (1536 * (N : ℝ) ^ 4) *
        (meanPlaq4D G s u (cons4 (2 * N) (slice4 N)) -
          meanPlaq4D G s u (cons4 (4 * N) (slice4 N)))
    have hφ_int : IntervalIntegrable φ volume β β' :=
      (continuous_const.mul
        ((hcont_mp (cons4 (2 * N) (slice4 N))).sub
          (hcont_mp (cons4 (4 * N) (slice4 N))))).intervalIntegrable β β'
    have hpt : ∀ u ∈ Set.Icc β β', φ u ≤ (249 / 20000 : ℝ) / (β' - β) := by
      intro u hu
      rw [le_div_iff₀ hstep_pos]
      have h := hshift u hu
      dsimp [φ]
      linarith [show φ u * (β' - β) = (β' - β) * (1536 * (N : ℝ) ^ 4) *
        (meanPlaq4D G s u (cons4 (2 * N) (slice4 N)) -
          meanPlaq4D G s u (cons4 (4 * N) (slice4 N))) by dsimp [φ]; ring]
    have hint_le := intervalIntegral.integral_mono_on hβ_le hφ_int
      (continuous_const.intervalIntegrable β β') hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      mul_div_cancel₀ _ hstep_pos.ne'] at hint_le
    have hdiff := (exactAxis0Defect_doubleSlice4_sub_eq_intervalIntegral G R β β' N).2.2 hβ hβ'
    change swapDefect4D G s β' (2 * N) - swapDefect4D G s β (2 * N) = ∫ u in β..β', φ u at hdiff
    linarith

/-- **`EFHR3` (`walk_of_finiteTime_plaquette_shift`).**
    `Theorem W` (`k = 4` free doublings + `b = 2` rung, producing `InterfaceIBase` at `βs J` of
    side `32^J * L_star`) driven purely by finite-time `meanPlaq4D` shifts with zero spectral
    truncation `K`. -/
theorem walk_of_finiteTime_plaquette_shift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ)
    {L_star J : ℕ} (hβ0 : 0 ≤ βs 0) (hmono : ∀ j < J, βs j ≤ βs (j + 1)) (hL : 0 < L_star)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hshift : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      letI : NeZero (4 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
      ∀ u ∈ Set.Icc (βs j) (βs (j + 1)),
        (βs (j + 1) - βs j) * (1536 * (N : ℝ) ^ 4) *
          (meanPlaq4D G C.wilsonPlaq u (cons4 (2 * N) (slice4 N)) -
            meanPlaq4D G C.wilsonPlaq u (cons4 (4 * N) (slice4 N))) ≤ 249 / 20000) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star := by
  have hβs_nn : ∀ j ≤ J, 0 ≤ βs j := by
    intro j
    induction j with
    | zero => intro _; exact hβ0
    | succ j ih => intro hj1; exact (ih (Nat.le_of_succ_le hj1)).trans (hmono j hj1)
  have hzero : ∀ x : ℝ, swapDefect4D G C.wilsonPlaq x 0 = 0 := fun _ ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G C.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 2) j * N) ≤ 1 / 80 := by
    intro j hj N _ hA
    change swapDefect4D G C.wilsonPlaq (βs (j + 1)) (2 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · rw [Nat.mul_zero, hzero]; norm_num
    · have : NeZero N := ⟨hNpos.ne'⟩
      exact swapDefect4D_rung_of_finiteTime_plaquette_shift G C.rep
        (hβs_nn j (Nat.le_of_lt hj)) (hmono j hj) N (hA.trans aW_four_le) (hshift j hj N hA)
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk G C βs 4
    (fun _ ↦ 2) (fun _ ↦ 0) L_star J hL (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  refine ⟨I, ?_⟩
  rw [hI, W9Walk.sideW_const]
  norm_num

/-- **`EFHR3` (`twoLoopStep_cold_rung_of_plaquette_shift`).**
    Wires `EFHR3a` with `TSB1` (`faithfulTwoLoopStep`, `tendsto_faithfulTwoLoopStep`): along
    `faithfulTwoLoopBetaSchedule F β_cross δβ`, `faithfulTwoLoopStep` converges to
    `faithfulOneLoopSlope F * log 2`, and at every rung `m` with `0 ≤ faithfulTwoLoopStep ... m` and
    `swapDefect4D ... (β_sc m) (dyadicConfBase M₀ m) ≤ 1 / 900`, the `249 / 20000` per-plaquette
    shift bound advances coldness to `(β_sc (m + 1), dyadicConfBase M₀ (m + 1))`. -/
theorem twoLoopStep_cold_rung_of_plaquette_shift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (M₀ : ℕ) [NeZero M₀] :
    Tendsto (faithfulTwoLoopStep F β_cross δβ) atTop
      (𝓝 (faithfulOneLoopSlope F * Real.log 2)) ∧
    (∀ m : ℕ,
      let β_m := faithfulTwoLoopBetaSchedule F β_cross δβ m
      let β_m1 := faithfulTwoLoopBetaSchedule F β_cross δβ (m + 1)
      let Δ_m := faithfulTwoLoopStep F β_cross δβ m
      let N_m := dyadicConfBase M₀ m
      letI : NeZero N_m :=
        ⟨(dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) m).ne'⟩
      letI : NeZero (2 * N_m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N_m)⟩
      letI : NeZero (4 * N_m) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N_m)⟩
      0 ≤ Δ_m →
      swapDefect4D G F.wilsonPlaq β_m N_m ≤ 1 / 900 →
      (∀ u ∈ Set.Icc β_m β_m1,
        Δ_m * (1536 * (N_m : ℝ) ^ 4) *
          (|meanPlaq4D G F.wilsonPlaq u (cons4 (2 * N_m) (slice4 N_m)) -
              meanPlaq4D G F.wilsonPlaq u (cons4 (4 * N_m) (slice4 N_m))|) ≤ 249 / 20000) →
      swapDefect4D G F.wilsonPlaq β_m1 (dyadicConfBase M₀ (m + 1)) ≤ 1 / 80) := by
  refine ⟨tendsto_faithfulTwoLoopStep F hβc hδ_zero, fun m hΔ_nn hA900 hshift_abs ↦ ?_⟩
  set β_m := faithfulTwoLoopBetaSchedule F β_cross δβ m
  set β_m1 := faithfulTwoLoopBetaSchedule F β_cross δβ (m + 1)
  set Δ_m := faithfulTwoLoopStep F β_cross δβ m
  set N_m := dyadicConfBase M₀ m
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hNm_nz : NeZero N_m := ⟨(dyadicConfBase_pos hM₀_pos m).ne'⟩
  have : NeZero (2 * N_m) := ⟨mul_ne_zero two_ne_zero hNm_nz.ne⟩
  have : NeZero (4 * N_m) := ⟨mul_ne_zero (by norm_num) hNm_nz.ne⟩
  have hβ_m_nn : 0 ≤ β_m := by
    unfold β_m faithfulTwoLoopBetaSchedule
    dsimp only
    set c₁ := faithfulOneLoopSlope F
    have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F.hc_R_pos; positivity
    have hd_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hc₁.le hd_pos.le)
    have hdiv2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hm_ln : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hd_pos.le
    have hln_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_nonneg (by linarith)
    have hterm2 : 0 ≤ faithfulOneLoopSlope F * (51 / 121 : ℝ) *
        Real.log (β_cross / faithfulOneLoopSlope F + (m : ℝ) * Real.log 2) :=
      mul_nonneg (by dsimp [c₁] at hc₁; positivity) hln_nn
    have hlo := hδ_lo m
    dsimp [c₁] at hc₁ hm_nn hlo
    linarith
  have hΔ_eq : β_m1 - β_m = Δ_m := rfl
  have hβ_le : β_m ≤ β_m1 := by linarith [hΔ_nn, hΔ_eq]
  have hside_succ : dyadicConfBase M₀ (m + 1) = 2 * N_m := by
    dsimp [N_m, dyadicConfBase]
    rw [pow_succ']
    ring
  rw [hside_succ]
  refine swapDefect4D_rung_of_finiteTime_plaquette_shift G F.rep hβ_m_nn hβ_le N_m hA900
    (fun u hu ↦ ?_)
  rw [hΔ_eq]
  have hd_le := le_abs_self
    (meanPlaq4D G F.wilsonPlaq u (cons4 (2 * N_m) (slice4 N_m)) -
      meanPlaq4D G F.wilsonPlaq u (cons4 (4 * N_m) (slice4 N_m)))
  have hfac_nn : 0 ≤ Δ_m * (1536 * (N_m : ℝ) ^ 4) :=
    mul_nonneg hΔ_nn (by positivity)
  exact (mul_le_mul_of_nonneg_left hd_le hfac_nn).trans (hshift_abs u hu)

/-- **`EFHR3` (`unboundedCold_of_fiveStep_twoLoop_plaquette_shift`).**
    Self-propagating `W9Walk` (`32^j = 2^{5j}`) bridge along `faithfulTwoLoopBetaSchedule`:
    from a single cold anchor `swapDefect4D ... (β_sc 0) M₀ ≤ 1 / 80`, `4` free fixed-coupling
    doublings (`W9Walk.lemma_W1`) automatically lower the defect at `16 * 2^{5j} * M₀` below
    `W9Walk.aW 4 ≤ 1 / 900`, so the `249 / 20000` finite-time plaquette-shift bound across each
    `5`-rung two-loop step `[β_sc (5 * j), β_sc (5 * (j + 1))]` propagates coldness to all `j : ℕ`
    and yields `UnboundedCold (swapDefect4D G F.wilsonPlaq)`. -/
theorem unboundedCold_of_fiveStep_twoLoop_plaquette_shift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (M₀ : ℕ) [NeZero M₀]
    (hmono5 : ∀ j : ℕ,
      faithfulTwoLoopBetaSchedule F β_cross δβ (5 * j) ≤
        faithfulTwoLoopBetaSchedule F β_cross δβ (5 * (j + 1)))
    (hanchor : swapDefect4D G F.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F β_cross δβ 0) M₀ ≤ 1 / 80)
    (hshift5 : ∀ j : ℕ,
      let β₀ := faithfulTwoLoopBetaSchedule F β_cross δβ (5 * j)
      let β₁ := faithfulTwoLoopBetaSchedule F β_cross δβ (5 * (j + 1))
      let N_j := 16 * (32 ^ j * M₀)
      letI : NeZero (2 * N_j) :=
        ⟨mul_ne_zero two_ne_zero (mul_ne_zero (by norm_num)
          (mul_ne_zero (pow_ne_zero j (by norm_num)) (NeZero.ne M₀)))⟩
      letI : NeZero (4 * N_j) :=
        ⟨mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
          (mul_ne_zero (pow_ne_zero j (by norm_num)) (NeZero.ne M₀)))⟩
      swapDefect4D G F.wilsonPlaq β₀ N_j ≤ W9Walk.aW 4 →
      ∀ u ∈ Set.Icc β₀ β₁,
        (β₁ - β₀) * (1536 * (N_j : ℝ) ^ 4) *
          (meanPlaq4D G F.wilsonPlaq u (cons4 (2 * N_j) (slice4 N_j)) -
            meanPlaq4D G F.wilsonPlaq u (cons4 (4 * N_j) (slice4 N_j))) ≤ 249 / 20000) :
    (∀ j : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ (5 * j)) (32 ^ j * M₀) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hβ_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopBetaSchedule F β_cross δβ m := fun m ↦ by
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    set c₁ := faithfulOneLoopSlope F
    have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F.hc_R_pos; positivity
    have hd_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hc₁.le hd_pos.le)
    have hdiv2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hm_ln : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hd_pos.le
    have hln_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_nonneg (by linarith)
    have hterm2 : 0 ≤ faithfulOneLoopSlope F * (51 / 121 : ℝ) *
        Real.log (β_cross / faithfulOneLoopSlope F + (m : ℝ) * Real.log 2) :=
      mul_nonneg (by dsimp [c₁] at hc₁; positivity) hln_nn
    have hlo := hδ_lo m
    dsimp [c₁] at hc₁ hm_nn hlo
    linarith
  have hind : ∀ j : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ (5 * j)) (32 ^ j * M₀) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero => simpa using hanchor
    | succ j ih =>
      have hboost := W9Walk.lemma_W1 (interfaceICrit_swapDefect4D_char G F.rep)
        (faithfulTwoLoopBetaSchedule F β_cross δβ (5 * j)) (32 ^ j * M₀) ih 4
      have h16 : (2 ^ 4 : ℕ) * (32 ^ j * M₀) = 16 * (32 ^ j * M₀) := by ring
      rw [h16] at hboost
      set N_j := 16 * (32 ^ j * M₀)
      have : NeZero N_j :=
        ⟨mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero j (by norm_num)) (NeZero.ne M₀))⟩
      have hstep := swapDefect4D_rung_of_finiteTime_plaquette_shift G F.rep
        (hβ_nn (5 * j)) (hmono5 j) N_j (hboost.trans aW_four_le) (hshift5 j hboost)
      have h32 : 2 * N_j = 32 ^ (j + 1) * M₀ := by dsimp [N_j]; ring
      rwa [h32] at hstep
  refine ⟨hind, fun B_target ↦ ?_⟩
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hd_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep5_pos : 0 < 5 * c₁ * Real.log 2 := by positivity
  obtain ⟨j, hj_gt⟩ := exists_nat_gt ((B_target - c₁) / (5 * c₁ * Real.log 2))
  have hj_mul : B_target - c₁ < (j : ℝ) * (5 * c₁ * Real.log 2) :=
    (div_lt_iff₀ hstep5_pos).mp hj_gt
  have hβ_ge : B_target ≤ faithfulTwoLoopBetaSchedule F β_cross δβ (5 * j) := by
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hdiv2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hm_ln : 0 ≤ ((5 * j : ℕ) : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg _) hd_pos.le
    have hln_nn : 0 ≤ Real.log (β_cross / c₁ + ((5 * j : ℕ) : ℝ) * Real.log 2) :=
      Real.log_nonneg (by linarith)
    have hterm2 : 0 ≤ faithfulOneLoopSlope F * (51 / 121 : ℝ) *
        Real.log (β_cross / faithfulOneLoopSlope F + ((5 * j : ℕ) : ℝ) * Real.log 2) :=
      mul_nonneg (by dsimp [c₁] at hc₁; positivity) hln_nn
    have hlo := hδ_lo (5 * j)
    have h5j : ((5 * j : ℕ) : ℝ) * (faithfulOneLoopSlope F * Real.log 2) =
        (j : ℝ) * (5 * c₁ * Real.log 2) := by
      dsimp [c₁]; push_cast; ring
    dsimp [c₁] at hβc hlo hj_mul h5j
    linarith
  exact ⟨faithfulTwoLoopBetaSchedule F β_cross δβ (5 * j), hβ_ge,
    32 ^ j * M₀, Nat.mul_pos (pow_pos (by norm_num) j) hM₀_pos, hind j⟩

/-! ## Section 4 (`EFHR4`): Rule 15.6 Unconditional Verification & Margin / Carrier Foils -/

/-- **`EFHR4` (`u1FundRep4D`).** Canonical `1`-dimensional continuous unitary representation of
    `Circle` (`U(1)`, `charPlaq = fun z ↦ (z : ℂ).re`), witnessing that the pure calculus &
    transfer-matrix rung (`EFHR1`–`EFHR2`) applies to abelian `U(1)` whereas `FaithfulGaugeCarrier`
    refuses `Circle`. -/
def u1FundRep4D : ContUnitaryRep Circle 1 where
  ρ z := Matrix.of fun _ _ ↦ (z : ℂ)
  ρ_one := by ext i j; fin_cases i; fin_cases j; simp
  ρ_mul g h := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  ρ_unitary g := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖(g : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp g.2
    rw [hnorm]
    norm_num
  ρ_cont _ _ := continuous_subtype_val

/-- **`EFHR4` (`zero_coupling_and_smallStep_cold_dyadic8`).**
    Rule 15.6 unconditional verification on Wilson's 4D measure at `N_m = 2^m * 8` (`∀ m : ℕ`):
    1. Exact zero-coupling identities `wilsonPartition4D = 1`, `exactAxis0Defect = 0`, and
       `swapDefect4D = 0`;
    2. Global Lipschitz bound `|exactAxis0Defect β' (2 * N_m) (slice4 N_m) -
       exactAxis0Defect β (2 * N_m) (slice4 N_m)| ≤ (β' - β) * (3072 * d * N_m^4)` from `EFHR2`;
    3. Unconditional positive small-step rung `swapDefect4D G (charPlaq G R) β' (2 * N_m) ≤ 1 / 80`
       whenever `0 ≤ β ≤ β'`, `swapDefect4D G (charPlaq G R) β N_m ≤ 1 / 900` (in particular at
       `β = 0`), and `β' - β ≤ (249 / 20000) / (3072 * d * N_m^4)` — instantiated unconditionally
       at `SU2Group`, `SUNGroup 3`, and `Circle` (`U(1)`). -/
theorem zero_coupling_and_smallStep_cold_dyadic8
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (m : ℕ) :
    let N_m : ℕ := 2 ^ m * 8
    letI : NeZero N_m := ⟨(Nat.mul_pos (pow_pos two_pos m) (by norm_num)).ne'⟩
    letI : NeZero (2 * N_m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N_m)⟩
    wilsonPartition4D G (charPlaq G R) 0 (cons4 (2 * N_m) (slice4 N_m)) = 1 ∧
    exactAxis0Defect G R 0 (2 * N_m) (slice4 N_m) = 0 ∧
    swapDefect4D G (charPlaq G R) 0 N_m = 0 ∧
    (∀ {β β' : ℝ}, β ≤ β' →
      |exactAxis0Defect G R β' (2 * N_m) (slice4 N_m) -
          exactAxis0Defect G R β (2 * N_m) (slice4 N_m)| ≤
        (β' - β) * (3072 * (d : ℝ) * (N_m : ℝ) ^ 4)) ∧
    (∀ {β β' : ℝ}, 0 ≤ β → β ≤ β' →
      swapDefect4D G (charPlaq G R) β N_m ≤ 1 / 900 →
      (β' - β) * (3072 * (d : ℝ) * (N_m : ℝ) ^ 4) ≤ 249 / 20000 →
      swapDefect4D G (charPlaq G R) β' (2 * N_m) ≤ 1 / 80) := by
  intro N_m
  have hNm_pos : 0 < N_m := Nat.mul_pos (pow_pos two_pos m) (by norm_num)
  have hNm_nz : NeZero N_m := ⟨hNm_pos.ne'⟩
  have h2Nm_nz : NeZero (2 * N_m) := ⟨mul_ne_zero two_ne_zero hNm_nz.ne⟩
  have : NeZero (4 * N_m) := ⟨mul_ne_zero (by norm_num) hNm_nz.ne⟩
  set s := charPlaq G R
  have hs : Continuous s := continuous_charPlaq G R
  have hZ0 : ∀ (M' : Fin 4 → ℕ) [∀ μ, NeZero (M' μ)], wilsonPartition4D G s 0 M' = 1 := by
    intro M' _
    unfold wilsonPartition4D
    have h1 : (fun U : Link4D M' → G ↦ wilsonBoltzmann4D s 0 U) = fun _ ↦ (1 : ℝ) := by
      funext U; rw [wilsonBoltzmann4D_eq_exp_plaqSum, zero_mul, Real.exp_zero]
    rw [h1, integral_const, probReal_univ, one_smul]
  have hex0 : exactAxis0Defect G R 0 (2 * N_m) (slice4 N_m) = 0 := by
    have : NeZero (2 * (2 * N_m)) := ⟨mul_ne_zero two_ne_zero h2Nm_nz.ne⟩
    unfold exactAxis0Defect
    change 2 * Real.log (wilsonPartition4D G s 0 (cons4 (2 * N_m) (slice4 N_m))) -
      Real.log (wilsonPartition4D G s 0 (cons4 (2 * (2 * N_m)) (slice4 N_m))) = 0
    rw [hZ0, hZ0, Real.log_one]
    ring
  have hsw0 : swapDefect4D G s 0 N_m = 0 := by
    unfold swapDefect4D
    simp only [hNm_pos, ↓reduceDIte, max_self]
    rw [hZ0, hZ0, Real.log_one]
    ring
  have hmp_bd : ∀ (u : ℝ) (M' : Fin 4 → ℕ) [∀ μ, NeZero (M' μ)],
      |meanPlaq4D G s u M'| ≤ (d : ℝ) := by
    intro u M' _
    unfold meanPlaq4D
    have hc_pos : 0 < (Fintype.card (Plaquette4D M') : ℝ) := by
      rw [card_plaquette4D]
      push_cast
      exact mul_pos (by norm_num)
        (Finset.prod_pos fun μ _ ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (M' μ))))
    rw [abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
    have habs := abs_ymExpect4D_plaqSum_le hs (abs_charPlaq_le_dim G R) u M'
    have hcard : (Fintype.card (Plaquette4D M') : ℝ) = 6 * ∏ μ : Fin 4, (M' μ : ℝ) := by
      rw [card_plaquette4D]; push_cast; rfl
    rw [hcard]
    linarith
  have hdiff_bd : ∀ u : ℝ,
      |(1536 * (N_m : ℝ) ^ 4) *
        (meanPlaq4D G s u (cons4 (2 * N_m) (slice4 N_m)) -
          meanPlaq4D G s u (cons4 (4 * N_m) (slice4 N_m)))| ≤
      3072 * (d : ℝ) * (N_m : ℝ) ^ 4 := by
    intro u
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1536 * (N_m : ℝ) ^ 4)]
    have htri : |meanPlaq4D G s u (cons4 (2 * N_m) (slice4 N_m)) -
        meanPlaq4D G s u (cons4 (4 * N_m) (slice4 N_m))| ≤ 2 * (d : ℝ) := by
      have h1 := hmp_bd u (cons4 (2 * N_m) (slice4 N_m))
      have h2 := hmp_bd u (cons4 (4 * N_m) (slice4 N_m))
      have hsub := abs_sub (meanPlaq4D G s u (cons4 (2 * N_m) (slice4 N_m)))
        (meanPlaq4D G s u (cons4 (4 * N_m) (slice4 N_m)))
      linarith
    have hm := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1536 * (N_m : ℝ) ^ 4)
    linarith
  refine ⟨hZ0 _, hex0, hsw0, fun {β β'} hle ↦ ?_, fun {β β'} hβ hle hA900 hstep ↦ ?_⟩
  · rw [(exactAxis0Defect_doubleSlice4_sub_eq_intervalIntegral G R β β' N_m).2.1]
    have hpt : ∀ u ∈ Set.uIoc β β',
        ‖(1536 * (N_m : ℝ) ^ 4) *
          (meanPlaq4D G s u (cons4 (2 * N_m) (slice4 N_m)) -
            meanPlaq4D G s u (cons4 (4 * N_m) (slice4 N_m)))‖ ≤
        3072 * (d : ℝ) * (N_m : ℝ) ^ 4 := fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact hdiff_bd u
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hnorm
    linarith
  · refine swapDefect4D_rung_of_finiteTime_plaquette_shift G R hβ hle N_m hA900 fun u _ ↦ ?_
    have h1 := (le_abs_self _).trans (hdiff_bd u)
    have hm := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hle)
    have heq : (β' - β) * ((1536 * (N_m : ℝ) ^ 4) *
        (meanPlaq4D G s u (cons4 (2 * N_m) (slice4 N_m)) -
          meanPlaq4D G s u (cons4 (4 * N_m) (slice4 N_m)))) =
        (β' - β) * (1536 * (N_m : ℝ) ^ 4) *
          (meanPlaq4D G s u (cons4 (2 * N_m) (slice4 N_m)) -
            meanPlaq4D G s u (cons4 (4 * N_m) (slice4 N_m))) := by ring
    rw [heq] at hm
    exact hm.trans hstep

/-- **`EFHR4` (`margin_and_carrier_foils`).**
    Contrast controls:
    1. Bent budget `250 / 20000 > 249 / 20000` violates `≤ 1 / 80` at `d₀ = 1 / 20000`
       (`1 / 20000 + 250 / 20000 = 251 / 20000 > 1 / 80`);
    2. Three doublings (`W9Walk.aW 3`) exceed `1 / 900`, whereas four (`W9Walk.aW 4`) lie below
       `1 / 900`;
    3. Abelian `Circle` (`U(1)`) and `SONGroup 2` (`SO(2)`) admit no `FaithfulGaugeCarrier` /
       `IsCompactConnectedSimpleLieGroup`;
    4. Center-blind `SONGroup 3` (`SO(3)`) fails `SimplyConnectedSpace` despite
       `so3Relabelled.quotientDatum.pi1Order = 1`. -/
theorem margin_and_carrier_foils (d : ℕ) :
    ((1 / 80 : ℝ) < 1 / 20000 + 250 / 20000 ∧
      (1 / 80 : ℝ) - 1 / 20000 = 249 / 20000) ∧
    ((1 / 900 : ℝ) < W9Walk.aW 3 ∧ W9Walk.aW 4 ≤ 1 / 900) ∧
    (IsEmpty (FaithfulGaugeCarrier Circle d) ∧
      IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2))) ∧
    (¬ SimplyConnectedSpace (SONGroup 3) ∧
      QuotientDatumLabelGuard4D.so3Relabelled.quotientDatum.pi1Order = 1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, aW_four_le⟩,
    ⟨⟨fun F ↦ F.not_mul_comm mul_comm⟩, so2_not_compactConnectedSimpleLieGroup⟩,
    so3_not_simplyConnectedSpace_and_guard_refusal⟩
  rw [W9Walk.aW_three_exact.1]
  norm_num

end

end Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
