/-
  Aperanton/SmallFieldBrascampLiebFibre4D.lean -- the two-sheeted covering of the half box by the
    full box, the trace of powers of a nearest-neighbour cyclic block matrix below the wrapping
    length, the difference of the two log-determinants of a doubled cover, the quadratic well of
    the Haar density in the exponential chart, and a CONDITIONAL bound of `swapDefect4D`.

  Serves:
    `DOCS/III-CLAY-PHASE0-GATE0-AND-CLASSICAL-SP-SPIN-GROUPS-4D-PREREGISTRATION.md`, its section
    of 2026-11-21 (rows `SFBL1`–`SFBL5`), written before this text entered the library.

  The picture.  `swapDefect4D G s β L_c = 2 log Z(boxHalf4D L_c) - log Z(boxFull4D L_c)` sets two
  copies of the box `L_c × (2 L_c)³` against one copy of the box `(2 L_c)⁴`.  The full box covers
  the half box twice along axis `0`, so a contribution that never winds around the cycle of length
  `L_c` appears once on each sheet and drops out of the combination; what is left winds.

  What is proved:
    - `SFBL1` (`coverSite4D_wilsonAction4D_eq_two_mul`): `coverSite4D` reduces the coordinate of
      axis `0` modulo `L_c` (`ZMod (2 * L_c) → ZMod L_c`) and keeps axes `1, 2, 3`;
      `sheetSiteEquiv` identifies the full box with two sheets over the half box; the pullback
      `pullbackConfig4D V` of a half-box configuration keeps every plaquette holonomy, doubles
      `wilsonAction4D` and squares `wilsonBoltzmann4D`, at every coupling.
    - `SFBL2` (`symm_log_det_neumann_approx`, `cyclicLocalMat_pow_trace_of_lt`,
      `cyclic_doubled_trace_pow_eq`, `doubled_cover_log_det_diff_le`): for a real symmetric `T`
      with eigenvalues in `[-q, q]`, `q < 1`, `-log det (1 - T)` is within
      `card * q ^ (N + 1) / ((N + 1) (1 - q))` of `∑_{k < N} tr (T ^ (k + 1)) / (k + 1)`; for a
      nearest-neighbour cyclic block matrix `cyclicLocalMat M K` and `k < M`,
      `tr (T ^ k) = M * tr (walkAmp K k 0)`, so for `k < L_c` the trace over `ZMod (2 * L_c)` is
      twice the trace over `ZMod L_c`; hence, for every `c > 0`,
      `|2 (-(1/2) log det (c (1 - T_half))) - (-(1/2) log det (c (1 - T_full)))|` is at most
      `2 |γ| q ^ L_c / (1 - q)`.  Linear algebra: no lattice object occurs in these four.
    - `SFBL5` (`k2_cyclic_wrap_at_length_ne`): at `k = L_c` the forward shift has trace `L_c`
      over `ZMod L_c` and `0` over `ZMod (2 * L_c)`; the range `k < L_c` cannot be extended.
    - `SFBL3` (`curved_haar_smallBall_quadratic_well`, `nonTree_curved_haar_enhanced_coercive`,
      `k1_su2_curved_haar_well`): on a compact connected simple Lie group there is a radius
      `r > 0` inside which `(killingRatio L / 48) ‖X‖² ≤ -log (haarExpJacobian X)` and
      `-log (haarExpJacobian X) ≤ (killingRatio L / 16) ‖X‖²`; with
      `OneLoopBackgroundDetShift4D.nonTree_plaq_stapled_quadratic_coercive` this gives the
      modulus `β * nonTreeCoercivityConst a + killingRatio L / 48` on the non-tree links.
    - `SFBL4` (`smallField_fibre_and_peierls_swapDefect_le`, CONDITIONAL): IF the logarithms of
      the two small-field partition functions (`coarseBoltzmannSmallField` on the half box and
      on the full box) are each a Gaussian term `-(1/2) log det (c (1 - cyclicLocalMat _ K))`
      plus a short part and a long part, with `2 * short_h = short_f` and the long parts bounded
      by `8 L_c^4 C_rem exp (-κ L_c)` and `16 L_c^4 C_rem exp (-κ L_c)`, THEN
      `swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c)` is at most
      `2 |γ| q ^ L_c / (1 - q) + 32 L_c^4 C_rem exp (-κ L_c) + 32 L_c^4 C_peierls exp (-(δ/2) β)`.
      The two decompositions are HYPOTHESES.  No kernel `K`, no `c`, no `C_rem` and no `κ` is
      exhibited for which they hold, so this statement bounds no swap defect by a number.

  Scope (law 51):
    the premise of `SFBL4` is the cluster expansion of the small-field part; that expansion is NOT
    proved here or anywhere in the library.  `(UNB)`, `hoffB`, `hv_floor`, `hrot`, `hUrsell4_lb`
    and the four-dimensional continuum Yang–Mills mass gap are NOT proved.
    No proof hole, no custom postulate, no kernel-bypass evaluator.
-/
import Aperanton.LieExpHaarJacobian4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.ClusterTraceInequality
import Aperanton.PolymerClusterWeld
import Aperanton.SimpleLieKillingCasimir4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.SmallFieldBrascampLiebFibre4D

open MeasureTheory Finset Filter Matrix Real Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LieExpHaarJacobian4D

noncomputable section

/-! ## Section 1 (`SFBL1`): the 2-to-1 covering `boxFull4D L_c → boxHalf4D L_c` and the action -/

/-- The 2-to-1 covering projection `Site4D (boxFull4D L_c) → Site4D (boxHalf4D L_c)`: axis `0`
    is reduced modulo `L_c` (`ZMod (2 * L_c) → ZMod L_c`), axes `1, 2, 3` are kept. -/
def coverSite4D {L_c : ℕ} (x : Site4D (boxFull4D L_c)) : Site4D (boxHalf4D L_c) :=
  fun μ ↦ match μ with
  | ⟨0, _⟩ => ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) (x 0)
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3

/-- The lift of a base site `y : Site4D (boxHalf4D L_c)` to sheet `0` of `boxFull4D L_c`
    (coordinate `k` of axis `0`, `0 ≤ k < L_c`). -/
def liftSheet0 {L_c : ℕ} (y : Site4D (boxHalf4D L_c)) : Site4D (boxFull4D L_c) :=
  fun μ ↦ match μ with
  | ⟨0, _⟩ => ((y 0).val : ZMod (2 * L_c))
  | ⟨1, _⟩ => y 1
  | ⟨2, _⟩ => y 2
  | ⟨3, _⟩ => y 3

/-- The lift of a base site `y : Site4D (boxHalf4D L_c)` to sheet `1` of `boxFull4D L_c`
    (coordinate `k + L_c` of axis `0`, `L_c ≤ k + L_c < 2 * L_c`). -/
def liftSheet1 {L_c : ℕ} (y : Site4D (boxHalf4D L_c)) : Site4D (boxFull4D L_c) :=
  fun μ ↦ match μ with
  | ⟨0, _⟩ => (((y 0).val + L_c : ℕ) : ZMod (2 * L_c))
  | ⟨1, _⟩ => y 1
  | ⟨2, _⟩ => y 2
  | ⟨3, _⟩ => y 3

/-- Canonical 2-to-1 covering equivalence `Bool × Site4D (boxHalf4D L_c) ≃ Site4D (boxFull4D L_c)`
    identifying `boxFull4D L_c` with two disjoint sheets over `boxHalf4D L_c`. -/
def sheetSiteEquiv (L_c : ℕ) [NeZero L_c] :
    Bool × Site4D (boxHalf4D L_c) ≃ Site4D (boxFull4D L_c) where
  toFun p := if p.1 then liftSheet1 p.2 else liftSheet0 p.2
  invFun x := (decide (L_c ≤ (x 0).val), coverSite4D x)
  left_inv := by
    rintro ⟨b, y⟩
    have hL : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
    let y0 : ZMod L_c := y 0
    have hy0 : y0.val < L_c := ZMod.val_lt y0
    have : NeZero (2 * L_c) := ⟨by omega⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hval : ((y0.val : ZMod (2 * L_c))).val = y0.val :=
        ZMod.val_cast_of_lt (by omega)
      have hnot : ¬ (L_c ≤ (liftSheet0 y 0).val) := by
        change ¬ (L_c ≤ ((y0.val : ZMod (2 * L_c))).val)
        omega
      refine Prod.ext (decide_eq_false hnot) ?_
      funext μ
      fin_cases μ
      · change ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) (y0.val : ZMod (2 * L_c)) = y0
        rw [map_natCast, ZMod.natCast_zmod_val]
      · rfl
      · rfl
      · rfl
    · simp only [↓reduceIte]
      have hval : (((y0.val + L_c : ℕ) : ZMod (2 * L_c))).val = y0.val + L_c :=
        ZMod.val_cast_of_lt (by omega)
      have hge : L_c ≤ (liftSheet1 y 0).val := by
        change L_c ≤ (((y0.val + L_c : ℕ) : ZMod (2 * L_c))).val
        omega
      refine Prod.ext (decide_eq_true hge) ?_
      funext μ
      fin_cases μ
      · change ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c)
          ((y0.val + L_c : ℕ) : ZMod (2 * L_c)) = y0
        rw [map_natCast, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      · rfl
      · rfl
      · rfl
  right_inv := by
    intro x
    have hL : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
    have : NeZero (2 * L_c) := ⟨by omega⟩
    let x0 : ZMod (2 * L_c) := x 0
    have hx0 : x0.val < 2 * L_c := ZMod.val_lt x0
    let c0 : ZMod L_c := coverSite4D x 0
    have hcast0 : c0.val = x0.val % L_c := by
      have hc : c0 = (x0.val : ZMod L_c) := by
        change ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) x0 = (x0.val : ZMod L_c)
        conv_lhs => rw [← ZMod.natCast_zmod_val x0, map_natCast]
      rw [hc, ZMod.val_natCast]
    by_cases hge : L_c ≤ (x 0).val
    · simp only [decide_eq_true hge, ↓reduceIte]
      funext μ
      fin_cases μ
      · change ((c0.val + L_c : ℕ) : ZMod (2 * L_c)) = x0
        have hge' : L_c ≤ x0.val := hge
        have hmod : x0.val % L_c + L_c = x0.val := by
          have hsub : x0.val - L_c < L_c := by omega
          have heq : x0.val = (x0.val - L_c) + 1 * L_c := by omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
          omega
        rw [hcast0, hmod, ZMod.natCast_zmod_val]
      · rfl
      · rfl
      · rfl
    · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      funext μ
      fin_cases μ
      · change (c0.val : ZMod (2 * L_c)) = x0
        have hlt' : ¬ L_c ≤ x0.val := hge
        have hmod : x0.val % L_c = x0.val := Nat.mod_eq_of_lt (by omega)
        rw [hcast0, hmod, ZMod.natCast_zmod_val]
      · rfl
      · rfl
      · rfl

theorem coverSite4D_sheetSiteEquiv {L_c : ℕ} [NeZero L_c]
    (b : Bool) (y : Site4D (boxHalf4D L_c)) :
    coverSite4D ((sheetSiteEquiv L_c) (b, y)) = y := by
  have h := (sheetSiteEquiv L_c).left_inv (b, y)
  exact congrArg Prod.snd h

theorem coverSite4D_add {L_c : ℕ} (x y : Site4D (boxFull4D L_c)) :
    coverSite4D (x + y) = coverSite4D x + coverSite4D y := by
  funext μ
  fin_cases μ
  · exact map_add (ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c)) (x 0) (y 0)
  · rfl
  · rfl
  · rfl

private lemma shiftSite4D_self {N : Fin 4 → ℕ} (z : Site4D N) (μ : Fin 4) :
    shiftSite4D z μ μ = z μ + 1 := by
  unfold shiftSite4D; rw [Function.update_self]

private lemma shiftSite4D_ne {N : Fin 4 → ℕ} (z : Site4D N) {μ ν : Fin 4} (h : ν ≠ μ) :
    shiftSite4D z μ ν = z ν := by
  unfold shiftSite4D; exact Function.update_of_ne h _ _

theorem coverSite4D_shiftSite4D {L_c : ℕ} (x : Site4D (boxFull4D L_c)) (μ : Fin 4) :
    coverSite4D (shiftSite4D x μ) = shiftSite4D (coverSite4D x) μ := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    rw [shiftSite4D_self (coverSite4D x) ν]
    rcases (show ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 by fin_cases ν <;> simp) with rfl | rfl | rfl | rfl
    · have hu1 : shiftSite4D x 0 0 = x 0 + 1 := shiftSite4D_self x 0
      change ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) (shiftSite4D x 0 0) =
        ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) (x 0) + 1
      rw [hu1]
      let x0 : ZMod (2 * L_c) := x 0
      change ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) (x0 + 1) =
        ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) x0 + 1
      rw [map_add, map_one]
    · exact shiftSite4D_self x 1
    · exact shiftSite4D_self x 2
    · exact shiftSite4D_self x 3
  · rw [shiftSite4D_ne (coverSite4D x) hν]
    rcases (show ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 by fin_cases ν <;> simp) with rfl | rfl | rfl | rfl
    · exact congrArg (ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c)) (shiftSite4D_ne x hν)
    · exact shiftSite4D_ne x hν
    · exact shiftSite4D_ne x hν
    · exact shiftSite4D_ne x hν

/-- Pullback of a half-box link configuration `V : Link4D (boxHalf4D L_c) → G` along `coverSite4D`
    to the doubled box `Link4D (boxFull4D L_c) → G`. -/
def pullbackConfig4D {L_c : ℕ} {G : Type*}
    (V : Link4D (boxHalf4D L_c) → G) : Link4D (boxFull4D L_c) → G :=
  fun e ↦ V (coverSite4D e.1, e.2)

/-- **SFBL1 (`coverSite4D_wilsonAction4D_eq_two_mul`):**
    the pullback of a link configuration `V : Link4D (boxHalf4D L_c) → G` along the 2-to-1
    covering `coverSite4D` keeps every plaquette holonomy
    (`plaquetteHolonomy4D (pullbackConfig4D V) (x, h) = plaquetteHolonomy4D V (coverSite4D x, h)`),
    doubles `wilsonAction4D` and squares `wilsonBoltzmann4D`, at every coupling `β : ℝ`. -/
theorem coverSite4D_wilsonAction4D_eq_two_mul
    {G : Type*} [Group G] {L_c : ℕ} [NeZero L_c]
    (s : G → ℝ) (β : ℝ) (V : Link4D (boxHalf4D L_c) → G) :
    (∀ p : Plaquette4D (boxFull4D L_c),
      plaquetteHolonomy4D (pullbackConfig4D V) p =
        plaquetteHolonomy4D V (coverSite4D p.1, p.2)) ∧
    wilsonAction4D s β (pullbackConfig4D V) = 2 * wilsonAction4D s β V ∧
    wilsonBoltzmann4D s β (pullbackConfig4D V) = (wilsonBoltzmann4D s β V) ^ 2 := by
  have hplaq : ∀ p : Plaquette4D (boxFull4D L_c),
      plaquetteHolonomy4D (pullbackConfig4D V) p =
        plaquetteHolonomy4D V (coverSite4D p.1, p.2) := by
    intro p
    dsimp only [plaquetteHolonomy4D, pullbackConfig4D]
    rw [coverSite4D_shiftSite4D, coverSite4D_shiftSite4D]
  have hact : wilsonAction4D s β (pullbackConfig4D V) = 2 * wilsonAction4D s β V := by
    unfold wilsonAction4D
    simp_rw [hplaq]
    have hprod_sum : ∀ f : Plaquette4D (boxFull4D L_c) → ℝ,
        (∑ p : Plaquette4D (boxFull4D L_c), f p) =
          ∑ x : Site4D (boxFull4D L_c), ∑ o, f (x, o) :=
      fun f ↦ Fintype.sum_prod_type f
    have hprod_sum_h : ∀ f : Plaquette4D (boxHalf4D L_c) → ℝ,
        (∑ p : Plaquette4D (boxHalf4D L_c), f p) =
          ∑ y : Site4D (boxHalf4D L_c), ∑ o, f (y, o) :=
      fun f ↦ Fintype.sum_prod_type f
    rw [hprod_sum, hprod_sum_h]
    rw [← Equiv.sum_comp (sheetSiteEquiv L_c)]
    rw [Fintype.sum_prod_type]
    simp_rw [coverSite4D_sheetSiteEquiv]
    rw [Fintype.sum_bool]
    ring
  refine ⟨hplaq, hact, ?_⟩
  unfold wilsonBoltzmann4D
  rw [hact, two_mul, Real.exp_add, sq]

/-! ## Section 2 (`SFBL2`): Symmetric Coercive Log-Determinants & Exact `< L_c` Walk Cancellation -/

private lemma one_sub_geom_sum_eq (u : ℝ) (N : ℕ) :
    (1 - u) * (∑ k ∈ Finset.range N, u ^ k) = 1 - u ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma neg_log_one_sub_poly_approx {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {x : ℝ} (hx : |x| ≤ q) (N : ℕ) :
    |-Real.log (1 - x) - ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| ≤
      q ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  let g : ℝ → ℝ := fun t ↦
    -Real.log (1 - x * t) - ∑ k ∈ Finset.range N, (x * t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  let h : ℝ → ℝ := fun t ↦ q ^ (N + 1) * t ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - q))
  have hg0 : g 0 = 0 := by
    simp [g, zero_pow (Nat.succ_ne_zero _)]
  have hh0 : h 0 = 0 := by
    simp [h, zero_pow (Nat.succ_ne_zero _)]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (x ^ (N + 1) * t ^ N / (1 - x * t)) t := by
    intro t ht
    have hxt_abs : |x * t| ≤ q := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc |x| * t ≤ q * 1 := mul_le_mul hx ht.2 ht.1 hq0
        _ = q := mul_one q
    have h1xt : 0 < 1 - x * t := by
      have := (abs_le.mp hxt_abs).2
      linarith
    have hd_inner : HasDerivAt (fun τ : ℝ ↦ 1 - x * τ) (-x) t := by
      have hd0 : HasDerivAt (fun τ : ℝ ↦ 1 - x * τ) (0 - x * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul x)
      have hv0 : (0 : ℝ) - x * 1 = -x := by ring
      rwa [hv0] at hd0
    have hd_log : HasDerivAt (fun τ : ℝ ↦ -Real.log (1 - x * τ)) (x / (1 - x * t)) t := by
      have hl : HasDerivAt (Real.log ∘ fun τ : ℝ ↦ 1 - x * τ) ((1 - x * t)⁻¹ * (-x)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_log h1xt.ne') hd_inner
      have hneg : HasDerivAt (fun τ : ℝ ↦ -Real.log (1 - x * τ)) (-((1 - x * t)⁻¹ * (-x))) t :=
        hl.neg
      have hv1 : -((1 - x * t)⁻¹ * (-x)) = x / (1 - x * t) := by ring
      rwa [hv1] at hneg
    have hd_term : ∀ k ∈ Finset.range N,
        HasDerivAt (fun τ : ℝ ↦ (x * τ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
          (x * (x * t) ^ k) t := by
      intro k _
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hp : HasDerivAt (fun τ : ℝ ↦ (x * τ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
          ((((k + 1 : ℕ) : ℝ) * (x * t) ^ (k + 1 - 1) * (x * 1)) / ((k + 1 : ℕ) : ℝ)) t :=
        (((hasDerivAt_id t).const_mul x).pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)
      have hv_k : (((k + 1 : ℕ) : ℝ) * (x * t) ^ k * (x * 1)) / ((k + 1 : ℕ) : ℝ) =
          x * (x * t) ^ k := by
        field_simp [hk_ne]
      rw [Nat.add_sub_cancel, hv_k] at hp
      exact hp
    have hsum_fn : (fun τ : ℝ ↦ ∑ k ∈ Finset.range N, (x * τ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range N, fun τ : ℝ ↦ (x * τ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      funext τ; simp only [Finset.sum_apply]
    have hd_sum : HasDerivAt
        (fun τ : ℝ ↦ ∑ k ∈ Finset.range N, (x * τ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range N, x * (x * t) ^ k) t := by
      rw [hsum_fn]
      exact HasDerivAt.sum hd_term
    have hd_g : HasDerivAt g (x / (1 - x * t) - ∑ k ∈ Finset.range N, x * (x * t) ^ k) t :=
      hd_log.sub hd_sum
    have hv_g : x / (1 - x * t) - (∑ k ∈ Finset.range N, x * (x * t) ^ k) =
        x ^ (N + 1) * t ^ N / (1 - x * t) := by
      rw [← Finset.mul_sum]
      have hgeom := one_sub_geom_sum_eq (x * t) N
      field_simp [h1xt.ne']
      rw [hgeom]
      ring
    rwa [hv_g] at hd_g
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (q ^ (N + 1) * t ^ N / (1 - q)) t := by
    intro t
    have hN_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hN1.ne'
    have hp : HasDerivAt h
        (q ^ (N + 1) * (((N + 1 : ℕ) : ℝ) * t ^ (N + 1 - 1)) /
          (((N + 1 : ℕ) : ℝ) * (1 - q))) t :=
      (((hasDerivAt_pow (N + 1) t).const_mul (q ^ (N + 1)))).div_const
        (((N + 1 : ℕ) : ℝ) * (1 - q))
    have hv_h : q ^ (N + 1) * (((N + 1 : ℕ) : ℝ) * t ^ N) / (((N + 1 : ℕ) : ℝ) * (1 - q)) =
        q ^ (N + 1) * t ^ N / (1 - q) := by
      field_simp [hN_ne, h1q.ne']
    rw [Nat.add_sub_cancel, hv_h] at hp
    exact hp
  have hbound_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |x ^ (N + 1) * t ^ N / (1 - x * t)| ≤ q ^ (N + 1) * t ^ N / (1 - q) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have hxt_abs : |x * t| ≤ q := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc |x| * t ≤ q * 1 := mul_le_mul hx ht.2.le ht0 hq0
        _ = q := mul_one q
    have h1xt_ge : 1 - q ≤ 1 - x * t := by
      have := (abs_le.mp hxt_abs).2; linarith
    have hnum_le : |x ^ (N + 1) * t ^ N| ≤ q ^ (N + 1) * t ^ N := by
      rw [abs_mul, abs_pow, abs_of_nonneg (pow_nonneg ht0 N)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (N + 1))
        (pow_nonneg ht0 N)
    rw [abs_div, abs_of_pos (lt_of_lt_of_le h1q h1xt_ge)]
    exact div_le_div₀ (by positivity) hnum_le h1q h1xt_ge
  -- Upper bound `g 1 ≤ h 1` via MVT on `h - g`:
  have h_sub_cont : ContinuousOn (fun t ↦ h t - g t) (Set.Icc 0 1) := fun t ht ↦
    ((hh_deriv t).sub (hg_deriv t ht)).continuousAt.continuousWithinAt
  have h_sub_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ h τ - g τ)
        (q ^ (N + 1) * t ^ N / (1 - q) - x ^ (N + 1) * t ^ N / (1 - x * t)) t :=
    fun t ht ↦ (hh_deriv t).sub (hg_deriv t ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (fun t ↦ h t - g t)
    (fun t ↦ q ^ (N + 1) * t ^ N / (1 - q) - x ^ (N + 1) * t ^ N / (1 - x * t))
    zero_lt_one h_sub_cont h_sub_d
  have hge₁ : 0 ≤ (h 1 - g 1 - (h 0 - g 0)) / (1 - 0) := by
    rw [← hslope₁]
    linarith [(abs_le.mp (hbound_deriv c₁ hc₁)).2]
  -- Lower bound `-h 1 ≤ g 1` via MVT on `h + g`:
  have h_add_cont : ContinuousOn (fun t ↦ h t + g t) (Set.Icc 0 1) := fun t ht ↦
    ((hh_deriv t).add (hg_deriv t ht)).continuousAt.continuousWithinAt
  have h_add_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ h τ + g τ)
        (q ^ (N + 1) * t ^ N / (1 - q) + x ^ (N + 1) * t ^ N / (1 - x * t)) t :=
    fun t ht ↦ (hh_deriv t).add (hg_deriv t ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (fun t ↦ h t + g t)
    (fun t ↦ q ^ (N + 1) * t ^ N / (1 - q) + x ^ (N + 1) * t ^ N / (1 - x * t))
    zero_lt_one h_add_cont h_add_d
  have hge₂ : 0 ≤ (h 1 + g 1 - (h 0 + g 0)) / (1 - 0) := by
    rw [← hslope₂]
    linarith [(abs_le.mp (hbound_deriv c₂ hc₂)).1]
  rw [hg0, hh0] at hge₁ hge₂
  have hg1 : g 1 = -Real.log (1 - x) - ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    simp [g]
  have hh1 : h 1 = q ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - q)) := by
    simp [h]
  rw [← hg1, ← hh1, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma isHermitian_det_one_sub_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (hT : T.IsHermitian) :
    (1 - T).det = ∏ i : ι, (1 - hT.eigenvalues i) := by
  obtain ⟨U, _, hU2, hspec⟩ := Aperanton.ClusterTrace.spectral_data T hT
  have h1T : 1 - T = U * Matrix.diagonal (fun i ↦ 1 - hT.eigenvalues i) * Uᴴ := by
    have hdiag : (1 : Matrix ι ι ℝ) - Matrix.diagonal hT.eigenvalues =
        Matrix.diagonal (fun i ↦ 1 - hT.eigenvalues i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc (1 : Matrix ι ι ℝ) - T
        = U * Uᴴ - U * Matrix.diagonal hT.eigenvalues * Uᴴ := by rw [hU2, ← hspec]
      _ = U * (1 - Matrix.diagonal hT.eigenvalues) * Uᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i ↦ 1 - hT.eigenvalues i) * Uᴴ := by rw [hdiag]
  rw [h1T, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hdetU : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, hU2, Matrix.det_one]
  calc U.det * (∏ i : ι, (1 - hT.eigenvalues i)) * Uᴴ.det
      = (U.det * Uᴴ.det) * ∏ i : ι, (1 - hT.eigenvalues i) := by ring
    _ = ∏ i : ι, (1 - hT.eigenvalues i) := by rw [hdetU, one_mul]

/-- **SFBL2a (`symm_log_det_neumann_approx`, a finite trace polynomial for `-log det(1 - T)`):**
    For every real symmetric matrix `T : Matrix ι ι ℝ` whose eigenvalues satisfy `|λ_i| ≤ q < 1`
    and every truncation order `N : ℕ`, `-log det(1 - T)` is approximated by the finite trace sum
    `∑_{k < N} Tr(T^{k+1}) / (k + 1)` within `(Fintype.card ι) * q^{N+1} / ((N + 1) * (1 - q))`. -/
theorem symm_log_det_neumann_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (hT : T.IsHermitian) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (heig : ∀ i : ι, |hT.eigenvalues i| ≤ q) (N : ℕ) :
    0 < (1 - T).det ∧
    |-Real.log (1 - T).det -
        ∑ k ∈ Finset.range N, (T ^ (k + 1)).trace / ((k + 1 : ℕ) : ℝ)| ≤
      (Fintype.card ι : ℝ) * q ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - q)) := by
  have hpos_i : ∀ i : ι, 0 < 1 - hT.eigenvalues i := fun i ↦ by
    have := (abs_le.mp (heig i)).2; linarith
  have hdet_eq := isHermitian_det_one_sub_eq_prod T hT
  have hdet_pos : 0 < (1 - T).det := by
    rw [hdet_eq]
    exact Finset.prod_pos fun i _ ↦ hpos_i i
  refine ⟨hdet_pos, ?_⟩
  have hlog_eq : -Real.log (1 - T).det = ∑ i : ι, (-Real.log (1 - hT.eigenvalues i)) := by
    rw [hdet_eq, Real.log_prod fun i _ ↦ (hpos_i i).ne', ← Finset.sum_neg_distrib]
  have htr_eq : (∑ k ∈ Finset.range N, (T ^ (k + 1)).trace / ((k + 1 : ℕ) : ℝ)) =
      ∑ i : ι, ∑ k ∈ Finset.range N, (hT.eigenvalues i) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    have hpow : ∀ k ∈ Finset.range N,
        (T ^ (k + 1)).trace / ((k + 1 : ℕ) : ℝ) =
          ∑ i : ι, (hT.eigenvalues i) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      intro k _
      rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT (k + 1), Finset.sum_div]
    rw [Finset.sum_congr rfl hpow, Finset.sum_comm]
  rw [hlog_eq, htr_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : ι, (-Real.log (1 - hT.eigenvalues i) -
          ∑ k ∈ Finset.range N, (hT.eigenvalues i) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))|
      ≤ ∑ i : ι, |-Real.log (1 - hT.eigenvalues i) -
          ∑ k ∈ Finset.range N, (hT.eigenvalues i) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, q ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - q)) :=
        Finset.sum_le_sum fun i _ ↦ neg_log_one_sub_poly_approx hq0 hq1 (heig i) N
    _ = (Fintype.card ι : ℝ) * q ^ (N + 1) / (((N + 1 : ℕ) : ℝ) * (1 - q)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

/-! ### Nearest-neighbour cyclic matrices on `ZMod M × γ` and the walks shorter than the cycle -/

/-- Nearest-neighbor step set `{-1, 0, 1} ⊂ ℤ` along the cyclic covering coordinate. -/
def nnStepSet : Finset ℤ := {-1, 0, 1}

/-- Nearest-neighbor cyclic block matrix on `ZMod M × γ` generated by the step blocks
    `K : ℤ → Matrix γ γ ℝ`; only the steps `s ∈ {-1, 0, 1}` enter. -/
def cyclicLocalMat (M : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : ℤ → Matrix γ γ ℝ) : Matrix (ZMod M × γ) (ZMod M × γ) ℝ :=
  Matrix.of fun p q ↦
    ∑ s ∈ nnStepSet, if q.1 = p.1 + (s : ZMod M) then K s p.2 q.2 else 0

/-- The amplitude `walkAmp K k S : Matrix γ γ ℝ` of the walks of `k` steps, lifted to `ℤ`, with
    total displacement `S : ℤ`. -/
def walkAmp {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : ℤ → Matrix γ γ ℝ) : ℕ → ℤ → Matrix γ γ ℝ
  | 0, S => if S = 0 then 1 else 0
  | k + 1, S => ∑ s ∈ nnStepSet, walkAmp K k (S - s) * K s

private lemma abs_le_one_of_mem_nnStepSet {s : ℤ} (hs : s ∈ nnStepSet) : |s| ≤ 1 := by
  simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> norm_num

private lemma walkAmp_eq_zero_of_abs_gt {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : ℤ → Matrix γ γ ℝ) :
    ∀ (k : ℕ) (S : ℤ), (k : ℤ) < |S| → walkAmp K k S = 0
  | 0, S, hS => by
    have hne : S ≠ 0 := by
      intro rfl; simp at hS
    simp [walkAmp, hne]
  | k + 1, S, hS => by
    simp only [walkAmp]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs1 := abs_le_one_of_mem_nnStepSet hs
    have hgt : (k : ℤ) < |S - s| := by
      have htri := abs_sub_abs_le_abs_sub S s
      omega
    rw [walkAmp_eq_zero_of_abs_gt K k (S - s) hgt, Matrix.zero_mul]

private lemma cyclicLocalMat_pow_apply (M : ℕ) [NeZero M] {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : ℤ → Matrix γ γ ℝ) :
    ∀ (k : ℕ) (p q : ZMod M × γ),
      ((cyclicLocalMat M K) ^ k) p q =
        ∑ S ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          if q.1 = p.1 + (S : ZMod M) then walkAmp K k S p.2 q.2 else 0
  | 0, p, q => by
    simp only [pow_zero, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      Int.cast_zero, add_zero, walkAmp, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [Matrix.one_apply, hpq, ↓reduceIte]
      by_cases h1 : q.1 = p.1
      · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1.symm h)
        simp [h1, h2]
      · simp [h1]
  | k + 1, p, q => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [cyclicLocalMat_pow_apply M K k p, cyclicLocalMat, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hcollapse : ∀ c : γ,
        (∑ x : ZMod M,
          (∑ S' ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            if x = p.1 + (S' : ZMod M) then walkAmp K k S' p.2 c else 0) *
          (∑ s ∈ nnStepSet, if q.1 = x + (s : ZMod M) then K s c q.2 else 0)) =
        ∑ S' ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∑ s ∈ nnStepSet,
          if q.1 = p.1 + ((S' + s : ℤ) : ZMod M) then
            walkAmp K k S' p.2 c * K s c q.2
          else 0 := by
      intro c
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (p.1 + (S' : ZMod M))]
      · simp only [↓reduceIte, Int.cast_add, add_assoc]
        split_ifs <;> ring
      · intro x _ hne
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hlhs :
        (∑ x : ZMod M, ∑ c : γ,
          (∑ S' ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            if x = p.1 + (S' : ZMod M) then walkAmp K k S' p.2 c else 0) *
          (∑ s ∈ nnStepSet, if q.1 = x + (s : ZMod M) then K s c q.2 else 0)) =
        ∑ S' ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ∑ s ∈ nnStepSet,
          if q.1 = p.1 + ((S' + s : ℤ) : ZMod M) then
            (walkAmp K k S' * K s) p.2 q.2
          else 0 := by
      rw [Finset.sum_comm]
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs
      · simp only [Matrix.mul_apply]
      · simp
    rw [hlhs]
    rw [Finset.sum_comm]
    have hreindex : ∀ s ∈ nnStepSet,
        (∑ S' ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          if q.1 = p.1 + ((S' + s : ℤ) : ZMod M) then (walkAmp K k S' * K s) p.2 q.2 else 0) =
        ∑ S ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          if q.1 = p.1 + (S : ZMod M) then (walkAmp K k (S - s) * K s) p.2 q.2 else 0 := by
      intro s hs
      let f : ℤ → ℝ := fun S ↦
        if q.1 = p.1 + (S : ZMod M) then (walkAmp K k (S - s) * K s) p.2 q.2 else 0
      have hs1 := abs_le_one_of_mem_nnStepSet hs
      have hsub_map : (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun S' ↦ S' + s) ⊆
          Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
        rw [Finset.mem_Icc] at hS' ⊢
        have := abs_le.mp hs1
        push_cast
        omega
      have hinj : Set.InjOn (fun S' : ℤ ↦ S' + s) (Finset.Icc (-(k : ℤ)) (k : ℤ)) :=
        fun a _ b _ hab ↦ add_right_cancel hab
      have himg : (∑ S ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun S' ↦ S' + s), f S) =
          ∑ S' ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            if q.1 = p.1 + ((S' + s : ℤ) : ZMod M) then (walkAmp K k S' * K s) p.2 q.2 else 0 := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun S' _ ↦ ?_
        dsimp only [f]
        rw [add_sub_cancel_right]
      rw [← himg]
      refine Finset.sum_subset hsub_map fun S _ hS_not ↦ ?_
      have hnot_in : S - s ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
        fun hmem ↦ hS_not (Finset.mem_image.mpr ⟨S - s, hmem, sub_add_cancel S s⟩)
      have hgt : (k : ℤ) < |S - s| := by
        rw [Finset.mem_Icc] at hnot_in
        rw [lt_abs]
        omega
      dsimp only [f]
      rw [walkAmp_eq_zero_of_abs_gt K k (S - s) hgt, Matrix.zero_mul]
      simp
    rw [Finset.sum_congr rfl hreindex, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs
    · simp only [walkAmp, Matrix.sum_apply]
    · simp

private lemma int_eq_zero_of_dvd_of_abs_lt {M : ℕ} {S : ℤ}
    (hdvd : (M : ℤ) ∣ S) (hlt : |S| < (M : ℤ)) : S = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hM_pos : (0 : ℤ) < (M : ℤ) := lt_of_le_of_lt (abs_nonneg _) hlt
    have habs : |(M : ℤ) * q| = (M : ℤ) * (-q) := by
      rw [abs_mul, abs_of_pos hM_pos, abs_of_neg hq_neg]
    nlinarith
  · simp
  · have hM_pos : (0 : ℤ) < (M : ℤ) := lt_of_le_of_lt (abs_nonneg _) hlt
    have habs : |(M : ℤ) * q| = (M : ℤ) * q := by
      rw [abs_mul, abs_of_pos hM_pos, abs_of_pos hq_pos]
    nlinarith

private lemma cyclicLocalMat_pow_diag_of_lt {M : ℕ} [NeZero M] {γ : Type*} [Fintype γ]
    [DecidableEq γ] (K : ℤ → Matrix γ γ ℝ) {k : ℕ} (hk : k < M) (p : ZMod M × γ) :
    ((cyclicLocalMat M K) ^ k) p p = walkAmp K k 0 p.2 p.2 := by
  rw [cyclicLocalMat_pow_apply M K k p p]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by simp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro S hS hSne
    have hp_eq : (p.1 = p.1 + (S : ZMod M)) ↔ (S : ZMod M) = 0 := by
      constructor
      · intro h
        have := add_left_cancel (a := p.1) (b := 0) (c := (S : ZMod M)) (by simpa using h)
        exact this.symm
      · intro h; simp [h]
    have hS_lt : |S| < (M : ℤ) := by
      rw [Finset.mem_Icc] at hS
      rw [abs_lt]
      omega
    have hSnz : (S : ZMod M) ≠ 0 := by
      intro h0
      exact hSne (int_eq_zero_of_dvd_of_abs_lt
        ((ZMod.intCast_zmod_eq_zero_iff_dvd S M).mp h0) hS_lt)
    have hne : p.1 ≠ p.1 + (S : ZMod M) := fun h ↦ hSnz (hp_eq.mp h)
    simp [hne]
  · intro h0_not; exact absurd h0_mem h0_not

/-- **SFBL2b (`cyclicLocalMat_pow_trace_of_lt` & `cyclic_doubled_trace_pow_eq`):**
    For every cycle length `M` and walk order `k < M`, no nearest-neighbor walk of `k` steps can
    wrap around `ZMod M`, so `Tr((cyclicLocalMat M K)^k) = M * Tr(walkAmp K k 0)`. At `M = L_c`
    and `M = 2 * L_c` this gives `Tr(T_full^k) = 2 * Tr(T_half^k)` for every `k < L_c`. -/
theorem cyclicLocalMat_pow_trace_of_lt {M : ℕ} [NeZero M] {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : ℤ → Matrix γ γ ℝ) {k : ℕ} (hk : k < M) :
    ((cyclicLocalMat M K) ^ k).trace = (M : ℝ) * (walkAmp K k 0).trace := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [cyclicLocalMat_pow_diag_of_lt K hk]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul]

theorem cyclic_doubled_trace_pow_eq {L_c : ℕ} [NeZero L_c] {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : ℤ → Matrix γ γ ℝ) {k : ℕ} (hk : k < L_c) :
    haveI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
    ((cyclicLocalMat (2 * L_c) K) ^ k).trace = 2 * ((cyclicLocalMat L_c K) ^ k).trace := by
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  have hk2 : k < 2 * L_c := by omega
  rw [cyclicLocalMat_pow_trace_of_lt K hk2, cyclicLocalMat_pow_trace_of_lt K hk]
  push_cast
  ring

/-- **SFBL2c (`doubled_cover_log_det_diff_le` — SCALE-INVARIANT EXPONENTIAL LOG-DET DECAY):**
    For every cycle length `L_c ≥ 1`, finite transverse/cell fibre `γ`, nearest-neighbor kernel
    `K : ℤ → Matrix γ γ ℝ` whose cyclic contractions `T_half = cyclicLocalMat L_c K` and
    `T_full = cyclicLocalMat (2 * L_c) K` are symmetric with eigenvalues in `[-q, q]` (`0 ≤ q < 1`),
    and **every** positive overall stiffness factor `c > 0` (such as `c = β * M`):
    1. Both `Q_half = c • (1 - T_half)` and `Q_full = c • (1 - T_full)` have strictly positive
       determinant;
    2. The scale factor `c` cancels identically between `2 * (-1/2 log det Q_half)` and
       `-1/2 log det Q_full`, and all `< L_c` hop traces cancel identically, leaving
       `|2 * (-(1/2) log det Q_half) - (-(1/2) log det Q_full)| ≤ 2 * |γ| * q^{L_c} / (1 - q)`.
    Linear algebra: the hypotheses are on the matrices alone, no lattice object occurs. -/
theorem doubled_cover_log_det_diff_le {L_c : ℕ} [NeZero L_c]
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (K : ℤ → Matrix γ γ ℝ)
    (hTh : (cyclicLocalMat L_c K).IsHermitian)
    (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (heig_h : ∀ i, |hTh.eigenvalues i| ≤ q)
    (heig_f : ∀ j, |hTf.eigenvalues j| ≤ q)
    {c : ℝ} (hc : 0 < c) :
    let Q_half := c • ((1 : Matrix (ZMod L_c × γ) (ZMod L_c × γ) ℝ) - cyclicLocalMat L_c K)
    let Q_full := c • ((1 : Matrix (ZMod (2 * L_c) × γ) (ZMod (2 * L_c) × γ) ℝ) -
      cyclicLocalMat (2 * L_c) K)
    0 < Q_half.det ∧ 0 < Q_full.det ∧
    |2 * (-(1 / 2 : ℝ) * Real.log Q_half.det) - (-(1 / 2 : ℝ) * Real.log Q_full.det)| ≤
      2 * (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) := by
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  have hLc_pos : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  intro Q_half Q_full
  set T_h := cyclicLocalMat L_c K
  set T_f := cyclicLocalMat (2 * L_c) K
  have hN_eq : L_c - 1 + 1 = L_c := Nat.sub_add_cancel hLc_pos
  obtain ⟨hdet1_h, happ_h⟩ := symm_log_det_neumann_approx T_h hTh hq0 hq1 heig_h (L_c - 1)
  obtain ⟨hdet1_f, happ_f⟩ := symm_log_det_neumann_approx T_f hTf hq0 hq1 heig_f (L_c - 1)
  rw [hN_eq] at happ_h happ_f
  have hdet_Qh : Q_half.det = c ^ (L_c * Fintype.card γ) * (1 - T_h).det := by
    dsimp [Q_half]
    rw [Matrix.det_smul, Fintype.card_prod, ZMod.card L_c]
  have hdet_Qf : Q_full.det = c ^ (2 * L_c * Fintype.card γ) * (1 - T_f).det := by
    dsimp [Q_full]
    rw [Matrix.det_smul, Fintype.card_prod, ZMod.card (2 * L_c)]
  have hQh_pos : 0 < Q_half.det := by
    rw [hdet_Qh]; exact mul_pos (pow_pos hc _) hdet1_h
  have hQf_pos : 0 < Q_full.det := by
    rw [hdet_Qf]; exact mul_pos (pow_pos hc _) hdet1_f
  refine ⟨hQh_pos, hQf_pos, ?_⟩
  have hc_cancel :
      2 * (-(1 / 2 : ℝ) * Real.log Q_half.det) - (-(1 / 2 : ℝ) * Real.log Q_full.det) =
        (-Real.log (1 - T_h).det) - (1 / 2 : ℝ) * (-Real.log (1 - T_f).det) := by
    rw [hdet_Qh, hdet_Qf,
      Real.log_mul (pow_pos hc _).ne' hdet1_h.ne',
      Real.log_mul (pow_pos hc _).ne' hdet1_f.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hpoly_eq :
      (∑ k ∈ Finset.range (L_c - 1), (T_f ^ (k + 1)).trace / ((k + 1 : ℕ) : ℝ)) =
        2 * ∑ k ∈ Finset.range (L_c - 1), (T_h ^ (k + 1)).trace / ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k + 1 < L_c := by
      rw [Finset.mem_range] at hk; omega
    rw [cyclic_doubled_trace_pow_eq K hk_lt, mul_div_assoc]
  set S_h := ∑ k ∈ Finset.range (L_c - 1), (T_h ^ (k + 1)).trace / ((k + 1 : ℕ) : ℝ)
  set S_f := ∑ k ∈ Finset.range (L_c - 1), (T_f ^ (k + 1)).trace / ((k + 1 : ℕ) : ℝ)
  have hdiff_rem :
      (-Real.log (1 - T_h).det) - (1 / 2 : ℝ) * (-Real.log (1 - T_f).det) =
        (-Real.log (1 - T_h).det - S_h) - (1 / 2 : ℝ) * (-Real.log (1 - T_f).det - S_f) := by
    rw [hpoly_eq]
    ring
  have hLc_ne : (L_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L_c)
  have hcard_h : (Fintype.card (ZMod L_c × γ) : ℝ) * q ^ L_c / ((L_c : ℝ) * (1 - q)) =
      (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) := by
    rw [Fintype.card_prod, ZMod.card L_c, Nat.cast_mul]
    field_simp [hLc_ne, (sub_pos.mpr hq1).ne']
  have hcard_f : (Fintype.card (ZMod (2 * L_c) × γ) : ℝ) * q ^ L_c / ((L_c : ℝ) * (1 - q)) =
      2 * (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) := by
    rw [Fintype.card_prod, ZMod.card (2 * L_c), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hLc_ne, (sub_pos.mpr hq1).ne']
  rw [hcard_h] at happ_h
  rw [hcard_f] at happ_f
  rw [hc_cancel, hdiff_rem]
  calc |(-Real.log (1 - T_h).det - S_h) - (1 / 2 : ℝ) * (-Real.log (1 - T_f).det - S_f)|
      ≤ |-Real.log (1 - T_h).det - S_h| + |(1 / 2 : ℝ) * (-Real.log (1 - T_f).det - S_f)| :=
        abs_sub _ _
    _ = |-Real.log (1 - T_h).det - S_h| + (1 / 2 : ℝ) * |-Real.log (1 - T_f).det - S_f| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) +
          (1 / 2 : ℝ) * (2 * (Fintype.card γ : ℝ) * q ^ L_c / (1 - q)) := by
        linarith
    _ = 2 * (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) := by ring

/-! ## Section 3 (`SFBL5`): Sharp Two-Sided Wrapping Counterexample at `k = L_c` -/

/-- Pure forward cyclic step block `K_fwd s = 1` at `s = 1` and `0` elsewhere. -/
def fwdStepBlock (γ : Type*) [Fintype γ] [DecidableEq γ] (s : ℤ) : Matrix γ γ ℝ :=
  if s = 1 then 1 else 0

private lemma walkAmp_fwdStepBlock {γ : Type*} [Fintype γ] [DecidableEq γ] :
    ∀ (k : ℕ) (S : ℤ), walkAmp (fwdStepBlock γ) k S = if S = (k : ℤ) then 1 else 0
  | 0, S => by simp [walkAmp]
  | k + 1, S => by
    simp only [walkAmp]
    have h1_mem : (1 : ℤ) ∈ nnStepSet := by simp [nnStepSet]
    rw [Finset.sum_eq_single 1]
    · simp only [fwdStepBlock, ↓reduceIte, Matrix.mul_one, walkAmp_fwdStepBlock k (S - 1)]
      by_cases h1 : S - 1 = (k : ℤ)
      · have h2 : S = ((k + 1 : ℕ) : ℤ) := by push_cast; omega
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
      · have h2 : S ≠ ((k + 1 : ℕ) : ℤ) := by push_cast; omega
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
    · intro s _ hs_ne
      simp [fwdStepBlock, hs_ne]
    · intro hnot; exact absurd h1_mem hnot

/-- **SFBL5 (`k2_cyclic_wrap_at_length_ne` — TWO-SIDED SHARPNESS OF `k < L_c`):**
    While `Tr((cyclicLocalMat (2 * L_c) K)^k) = 2 * Tr((cyclicLocalMat L_c K)^k)` holds for every
    `k < L_c`, at the exact wrapping threshold `k = L_c` (`L_c ≥ 1`) the forward shift
    `fwdStepBlock Unit` wraps once around `ZMod L_c` (`Tr = L_c > 0`) and zero times around
    `ZMod (2 * L_c)` (`Tr = 0`), so `2 * Tr(T_half^{L_c}) = 2 * L_c ≠ 0 = Tr(T_full^{L_c})`. -/
theorem k2_cyclic_wrap_at_length_ne (L_c : ℕ) [NeZero L_c] :
    haveI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
    (∀ k < L_c,
      ((cyclicLocalMat (2 * L_c) (fwdStepBlock Unit)) ^ k).trace =
        2 * ((cyclicLocalMat L_c (fwdStepBlock Unit)) ^ k).trace) ∧
    ((cyclicLocalMat L_c (fwdStepBlock Unit)) ^ L_c).trace = (L_c : ℝ) ∧
    ((cyclicLocalMat (2 * L_c) (fwdStepBlock Unit)) ^ L_c).trace = 0 := by
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  have hLc_pos : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  refine ⟨fun k hk ↦ cyclic_doubled_trace_pow_eq (fwdStepBlock Unit) hk, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag]
    have hdiag : ∀ p : ZMod L_c × Unit,
        ((cyclicLocalMat L_c (fwdStepBlock Unit)) ^ L_c) p p = 1 := by
      intro p
      rw [cyclicLocalMat_pow_apply L_c (fwdStepBlock Unit) L_c p p]
      simp_rw [walkAmp_fwdStepBlock]
      have hmem : (L_c : ℤ) ∈ Finset.Icc (-(L_c : ℤ)) (L_c : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (L_c : ℤ)]
      · simp
      · intro S _ hSne
        simp [hSne]
      · intro hnot; exact absurd hmem hnot
    simp_rw [hdiag]
    simp [ZMod.card L_c]
  · simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [cyclicLocalMat_pow_apply (2 * L_c) (fwdStepBlock Unit) L_c p p]
    simp_rw [walkAmp_fwdStepBlock]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hSL : S = (L_c : ℤ)
    · subst hSL
      have hcast_ne : (L_c : ZMod (2 * L_c)) ≠ 0 := by
        intro h0
        have h0' : ((L_c : ℤ) : ZMod (2 * L_c)) = 0 := by simpa using h0
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (L_c : ℤ) (2 * L_c)).mp h0'
        have hlt : |(L_c : ℤ)| < ((2 * L_c : ℕ) : ℤ) := by
          rw [abs_of_pos (by exact_mod_cast hLc_pos)]
          push_cast; omega
        have heq0 := int_eq_zero_of_dvd_of_abs_lt hdvd hlt
        omega
      simp [hcast_ne]
    · simp [hSL]

section CurvedHaarAndSmallFieldWeld

/-! ## Section 4 (`SFBL3–SFBL4`): Curved Non-Abelian Haar Well & Small-Field Swap-Defect Weld -/

open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.OneLoopBackgroundDetShift4D

/-- **SFBL3a (`curved_haar_smallBall_quadratic_well` — CURVED HAAR QUADRATIC WELL ON `lieBall r`):**
    For every compact connected simple Lie group `(G, L)`, there exists an explicit small-field
    radius `0 < r ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L)` such that for every
    `X` with `frobNorm X.1 ≤ r`:
    1. `(killingRatio L / 48) * frobNorm X.1 ^ 2 ≤ -Real.log (haarExpJacobian X)` and
       `-Real.log (haarExpJacobian X) ≤ (killingRatio L / 16) * frobNorm X.1 ^ 2`;
    2. `Real.exp (-(killingRatio L / 16) * frobNorm X.1 ^ 2) ≤ haarExpJacobian X` and
       `haarExpJacobian X ≤ Real.exp (-(killingRatio L / 48) * frobNorm X.1 ^ 2)`. -/
theorem curved_haar_smallBall_quadratic_well
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    ∃ r : ℝ, 0 < r ∧ r ≤ haarChartRadius H hCl ∧
      ∀ X : lieTangent H hCl, frobNorm X.1 ≤ r →
        (killingRatio L / 48) * frobNorm X.1 ^ 2 ≤ -Real.log (haarExpJacobian X) ∧
        -Real.log (haarExpJacobian X) ≤ (killingRatio L / 16) * frobNorm X.1 ^ 2 ∧
        Real.exp (-(killingRatio L / 16) * frobNorm X.1 ^ 2) ≤ haarExpJacobian X ∧
        haarExpJacobian X ≤ Real.exp (-(killingRatio L / 48) * frobNorm X.1 ^ 2) := by
  intro H hCl
  obtain ⟨C, hC_pos, hexp⟩ := log_haarExpJacobian_expansion L
  have hcK_pos : 0 < killingRatio L := killingRatio_pos L
  let r : ℝ := min (haarChartRadius H hCl) (Real.sqrt (killingRatio L / (48 * C)))
  have hr_pos : 0 < r := lt_min (haarChartRadius_pos H hCl)
    (Real.sqrt_pos.mpr (div_pos hcK_pos (by positivity)))
  have hr_chart : r ≤ haarChartRadius H hCl := min_le_left _ _
  have hr_tenth : r ≤ 1 / 10 := hr_chart.trans (haarChartRadius_le_tenth H hCl)
  refine ⟨r, hr_pos, hr_chart, fun X hXr ↦ ?_⟩
  have hX10 : frobNorm X.1 ≤ 1 / 10 := hXr.trans hr_tenth
  have hJ_pos : 0 < haarExpJacobian X := haarExpJacobian_pos hX10
  have hquart := hexp X hX10
  have hr_sqrt : frobNorm X.1 ≤ Real.sqrt (killingRatio L / (48 * C)) :=
    hXr.trans (min_le_right _ _)
  have hsq_le : frobNorm X.1 ^ 2 ≤ killingRatio L / (48 * C) := by
    have h1 := pow_le_pow_left₀ (frobNorm_nonneg X.1) hr_sqrt 2
    rwa [Real.sq_sqrt (div_nonneg hcK_pos.le (by positivity))] at h1
  have hC4_le : C * frobNorm X.1 ^ 4 ≤ (killingRatio L / 48) * frobNorm X.1 ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_le hC_pos.le
    have hdiv : C * (killingRatio L / (48 * C)) = killingRatio L / 48 := by
      field_simp [hC_pos.ne']
    rw [hdiv] at hmul
    calc C * frobNorm X.1 ^ 4
        = (C * frobNorm X.1 ^ 2) * frobNorm X.1 ^ 2 := by ring
      _ ≤ (killingRatio L / 48) * frobNorm X.1 ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have habs := abs_le.mp hquart
  have hlb : (killingRatio L / 48) * frobNorm X.1 ^ 2 ≤ -Real.log (haarExpJacobian X) := by
    linarith
  have hub : -Real.log (haarExpJacobian X) ≤ (killingRatio L / 16) * frobNorm X.1 ^ 2 := by
    linarith
  have hexp_lb : Real.exp (-(killingRatio L / 16) * frobNorm X.1 ^ 2) ≤ haarExpJacobian X := by
    rw [← Real.exp_log hJ_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_ub : haarExpJacobian X ≤ Real.exp (-(killingRatio L / 48) * frobNorm X.1 ^ 2) := by
    rw [← Real.exp_log hJ_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hlb, hub, hexp_lb, hexp_ub⟩

/-- **SFBL3b (`nonTree_curved_haar_enhanced_coercive`, the modulus on the non-tree links):**
    Combining `OneLoopBackgroundDetShift4D.nonTree_plaq_stapled_quadratic_coercive` with
    `curved_haar_smallBall_quadratic_well` across all `49 |Nc|` non-tree bonds on any doubled 4D
    torus `Nf μ = 2 * Nc μ` proves that for every `a > 0`, `β ≥ 0`, and Euclidean Lie-algebra
    fluctuation `ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))` inside the
    small-field radius `‖ξ w‖ ≤ r`, the combined quadratic gauge + stapled + curved-Haar energy has
    uniform positive coercivity modulus `β * nonTreeCoercivityConst a + killingRatio L / 48 > 0`. -/
theorem nonTree_curved_haar_enhanced_coercive
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    ∃ r : ℝ, 0 < r ∧ r ≤ haarChartRadius H hCl ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ {a β : ℝ}, 0 < a → 0 ≤ β →
          0 < β * OneLoopBackgroundDetShift4D.nonTreeCoercivityConst a + killingRatio L / 48 ∧
          ∀ (ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))),
            (∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r) →
            (β * OneLoopBackgroundDetShift4D.nonTreeCoercivityConst a + killingRatio L / 48) *
                (∑ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ^ 2) ≤
              β * ((∑ p : Plaquette4D Nf,
                    ‖OneLoopBackgroundDetShift4D.linPlaqCurl (extendTreeZero ξ) p‖ ^ 2) +
                  a * (∑ ℓ : Link4D Nc,
                    ‖OneLoopBackgroundDetShift4D.linStapledAvg (extendTreeZero ξ) ℓ‖ ^ 2)) -
                Real.log (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))) := by
  intro H hCl
  obtain ⟨r, hr_pos, hr_chart, hwell⟩ := curved_haar_smallBall_quadratic_well L
  have hcK_pos : 0 < killingRatio L := killingRatio_pos L
  have hr_tenth : r ≤ 1 / 10 := hr_chart.trans (haarChartRadius_le_tenth H hCl)
  refine ⟨r, hr_pos, hr_chart, fun {Nc Nf} _ _ hNf {a β} ha hβ ↦ ?_⟩
  have hcoerc_pos := OneLoopBackgroundDetShift4D.nonTreeCoercivityConst_pos ha
  refine ⟨by positivity, fun ξ hξ ↦ ?_⟩
  have hgauge := mul_le_mul_of_nonneg_left
    (OneLoopBackgroundDetShift4D.nonTree_plaq_stapled_quadratic_coercive hNf ha ξ) hβ
  have hJ_pos : ∀ w : NonTreeLink4D Nc Nf, 0 < haarExpJacobian (chartToLie H hCl (ξ w)) := by
    intro w
    refine haarExpJacobian_pos ?_
    rw [frobNorm_chartToLie H hCl (ξ w)]
    exact (hξ w).trans hr_tenth
  have hhaar_sum : (killingRatio L / 48) * (∑ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ^ 2) ≤
      -Real.log (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))) := by
    rw [Real.log_prod fun w _ ↦ (hJ_pos w).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hw := (hwell (chartToLie H hCl (ξ w)) (by rw [frobNorm_chartToLie]; exact hξ w)).1
    rwa [frobNorm_chartToLie] at hw
  linarith

/-- **SFBL4 (`smallField_fibre_and_peierls_swapDefect_le`; binds `swapDefect4D`; CONDITIONAL):**
    From `doubled_cover_log_det_diff_le`, `PolymerClusterWeld.prop_P_swap_defect_bound` and
    `UVMultiscalePolymerDescent4D.coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le`:
    for every compact connected simple Lie group `(G, L)` and plaquette threshold `δ > 0`, there
    exists `C_peierls > 0` such that whenever `8 * L_c^4 * C_peierls * exp(-(δ/2) * β) ≤ 1 / 2`
    (`β ≥ 1`) and the logarithms of the two small-field partition functions are, BY HYPOTHESIS,
    a Gaussian term `-(1/2) log det (c • (1 - cyclicLocalMat))` (`c > 0`, eigenvalues in
    `[-q, q]`, `0 ≤ q < 1`) plus a short part that lifts 2-to-1 (`2 * short_h = short_f`) plus a
    long part (`|long_h| ≤ 8 L_c^4 C_rem exp(-κ L_c)`, `|long_f| ≤ 16 L_c^4 C_rem exp(-κ L_c)`),
    the defect `swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c)` is at most
    `2 * |γ| * q^{L_c} / (1 - q) + 32 * L_c^4 * C_rem * exp(-κ L_c)`
    `+ 32 * L_c^4 * C_peierls * exp(-(δ/2) * β)`.
    The two decompositions (the last two hypotheses) are proved nowhere; no `K`, `c`, `C_rem`, `κ`
    is exhibited for which they hold. -/
theorem smallField_fibre_and_peierls_swapDefect_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      ∀ (L_c : ℕ) [NeZero L_c]
        {γ : Type*} [Fintype γ] [DecidableEq γ]
        (K : ℤ → Matrix γ γ ℝ)
        (hTh : (cyclicLocalMat L_c K).IsHermitian)
        (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
        {q : ℝ}, 0 ≤ q → q < 1 →
        (∀ i, |hTh.eigenvalues i| ≤ q) →
        (∀ j, |hTf.eigenvalues j| ≤ q) →
        ∀ {c : ℝ}, 0 < c →
        ∀ (a : ℝ) {β : ℝ}, 1 ≤ β →
        8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) ≤ 1 / 2 →
        ∀ {short_h short_f long_h long_f C_rem κ : ℝ},
        2 * short_h = short_f →
        |long_h| ≤ 8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        |long_f| ≤ 16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        Real.log (∫ V : Link4D (boxHalf4D L_c) → G,
          UVMultiscalePolymerDescent4D.coarseBoltzmannSmallField G
            (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxHalf4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod L_c × γ) (ZMod L_c × γ) ℝ) - cyclicLocalMat L_c K)).det +
            short_h + long_h →
        Real.log (∫ V : Link4D (boxFull4D L_c) → G,
          UVMultiscalePolymerDescent4D.coarseBoltzmannSmallField G
            (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxFull4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod (2 * L_c) × γ) (ZMod (2 * L_c) × γ) ℝ) -
              cyclicLocalMat (2 * L_c) K)).det +
            short_f + long_f →
        haveI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
        swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c) ≤
          2 * (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) := by
  obtain ⟨C_p, hCp_pos, _, hpeierls⟩ :=
    UVMultiscalePolymerDescent4D.coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le
      G L hδ
  refine ⟨C_p, hCp_pos, fun L_c _ {γ} _ _ K hTh hTf {q} hq0 hq1 heig_h heig_f {c} hc
      a {β} hβ hhalf {short_h short_f long_h long_f C_rem κ}
      hlift hlong_h hlong_f hZsf_h_decomp hZsf_f_decomp ↦ ?_⟩
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  have hsw := (hpeierls L_c a hβ hhalf).2.2
  have hgauss := (doubled_cover_log_det_diff_le K hTh hTf hq0 hq1 heig_h heig_f hc).2.2
  have hrem := prop_P_swap_defect_bound (rfl : short_h + long_h = short_h + long_h)
    (rfl : short_f + long_f = short_f + long_f) hlift hlong_h hlong_f
  have hvol_sum : (2 * (8 * (L_c : ℝ) ^ 4) + 16 * (L_c : ℝ) ^ 4) * C_rem *
      Real.exp (-κ * (L_c : ℝ)) =
      32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) := by ring
  rw [hvol_sum] at hrem
  rw [hZsf_h_decomp, hZsf_f_decomp] at hsw
  have hg_le := (abs_le.mp hgauss).2
  have hr_le := (abs_le.mp hrem).2
  linarith

/-- **SFBL5a (`k1_su2_curved_haar_well` — CONCRETE `SU(2)` CURVED HAAR QUADRATIC WELL):**
    On `SU2Group` (`killingRatio su2IsCompactConnectedSimpleLieGroup = 4`),
    `curved_haar_smallBall_quadratic_well` yields an explicit positive small-field radius `r > 0`
    inside which `haarExpJacobian X ≤ exp(-(1 / 12) * frobNorm X.1 ^ 2)` (`4 / 48 = 1 / 12`). -/
theorem k1_su2_curved_haar_well :
    let L := su2IsCompactConnectedSimpleLieGroup
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    ∃ r : ℝ, 0 < r ∧ r ≤ haarChartRadius H hCl ∧
      ∀ X : lieTangent H hCl, frobNorm X.1 ≤ r →
        (1 / 12 : ℝ) * frobNorm X.1 ^ 2 ≤ -Real.log (haarExpJacobian X) ∧
        haarExpJacobian X ≤ Real.exp (-(1 / 12 : ℝ) * frobNorm X.1 ^ 2) := by
  intro L H hCl
  obtain ⟨r, hr_pos, hr_chart, hwell⟩ := curved_haar_smallBall_quadratic_well L
  have hk : killingRatio L = 4 := killingRatio_su2_eq_kappaFund.1
  refine ⟨r, hr_pos, hr_chart, fun X hXr ↦ ?_⟩
  obtain ⟨h1, _, _, h4⟩ := hwell X hXr
  rw [hk] at h1 h4
  norm_num at h1 h4
  exact ⟨h1, by simpa only [neg_mul] using h4⟩

end CurvedHaarAndSmallFieldWeld

end

#print axioms coverSite4D_wilsonAction4D_eq_two_mul
#print axioms symm_log_det_neumann_approx
#print axioms cyclic_doubled_trace_pow_eq
#print axioms doubled_cover_log_det_diff_le
#print axioms k2_cyclic_wrap_at_length_ne
#print axioms curved_haar_smallBall_quadratic_well
#print axioms nonTree_curved_haar_enhanced_coercive
#print axioms smallField_fibre_and_peierls_swapDefect_le
#print axioms k1_su2_curved_haar_well

end Aperanton.SmallFieldBrascampLiebFibre4D
