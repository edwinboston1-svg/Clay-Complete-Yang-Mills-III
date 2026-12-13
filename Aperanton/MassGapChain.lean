/-
  APERANTON -- THE BOUNDLESS, THE CHAIN AS ONE THEOREM (the plan B8, 2026-10-29 00:5x): Σ1's
  interface and Σ2's budget give Σ3's decay with ONE rate for every cutoff, and the physical gap
  along the scaling sequence is one constant. THE HYPOTHESES, exactly:
  (i) `UVInterface W₀ Wn o Δ` -- every effective weight at the physical scale is the base weight
  tilted by a part of oscillation at most o_n and mixed second difference at most Δ_n (Σ1, cited
  on the page; UVInterface.lean); (ii) `CrossoverBudget` -- the base weight's Dobrushin
  interdependence C has row sums at most α₀, and every cutoff's budget
  e^{o_n s} α₀ + Σ_t (1 − e^{−Δ_n s t}) sits under one α < 1 (Σ2, the open hypothesis, stated as
  an object: the influence budget of the blocked action at the crossover scale, master plan §57,
  §62, §63). THE CONCLUSION: cov_le's covariance bound for every W_n with the one rate α and
  range R (`chain_cov_le`), hence the physical clustering rate log(1/α)/(R a_c) at the coarse
  spacing a_c, the same at every cutoff (`physicalGap_of_budget`: PhysicalGapAlong with the
  fine-lattice rate log(1/α)·a_n/(R a_c)).
  THE FORM OF Σ2 (corrected 01:1x, law 18 at the 00:4x reading): the sites S are THE COARSE LINKS
  at spacing a_c and the spin G is ONE SU(2) element per coarse link -- the blocked measure's
  variables, of one type at every rung -- so `Interdep` is Dobrushin's single-site criterion on
  the BLOCKED measure and the theorem's decay is for observables OF THE COARSE VARIABLES.
  Instantiating S as blocks with G a block's whole configuration (the 00:4x proposal) is NOT a
  usable form: the whole-block total variation under a neighbouring block's change compounds the
  ~L³ boundary links' sensitivities and is ~1 at any block larger than a few links. Fine
  observables' clustering needs the FIBRE CLAUSE beside this file (the conditional law of the
  fine variables given the coarse ones quasi-local; THE GROUND's Hypothesis III and Theorem 8.6),
  which has no non-abelian proof and is named as Σ2's second half, not assumed here. Nothing here
  proves either hypothesis: the file is what Σ1 and Σ2 are FOR, and the statement every instance
  (the hierarchical model's, §63 RESULTS 2, closed at k = 8) is an instance of. W = 0: Dobrushin's
  theorem and the scaling definitions; the composition and the form are this file's.
  No sorry, no axiom, no native_decide.
-/
import Mathlib
import Aperanton.Dobrushin
import Aperanton.CrossoverCriterion
import Aperanton.UVInterface
import Aperanton.Scaling
import Aperanton.SwapDefectSpine
import Aperanton.OSWightmanHilbert

set_option linter.style.header false

open Finset

namespace Aperanton

section LegacyMassGapChain
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false

variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G] [Nonempty G]

/-- THE Σ2 HYPOTHESIS AS AN OBJECT: the base weight's interdependence with its row sums, and the influence budget of every
cutoff's tilt under one α < 1 -/
structure CrossoverBudget (W₀ : (S → G) → ℝ) (C : S → S → ℝ) (α₀ : ℝ) (o : ℕ → S → ℝ) (Δ : ℕ → S → S → ℝ) (α : ℝ) :
    Prop where
  interdep : Interdep W₀ C
  nonneg : ∀ s t, 0 ≤ C s t
  row : ∀ s, ∑ t, C s t ≤ α₀
  budget : ∀ n s, Real.exp (o n s) * α₀ + ∑ t, (1 - Real.exp (-Δ n s t)) ≤ α
  α_nonneg : 0 ≤ α
  α_lt_one : α < 1

/-- THE CHAIN, Σ1 + Σ2 ⟹ Σ3 UNIFORMLY: under the interface and the budget, every cutoff's weight satisfies cov_le's covariance
bound with the one rate α and range R -/
theorem chain_cov_le {W₀ : (S → G) → ℝ} (hW₀ : ∀ ω, 0 < W₀ ω)
    {Wn : ℕ → (S → G) → ℝ} {o : ℕ → S → ℝ} {Δ : ℕ → S → S → ℝ} (hI : UVInterface W₀ Wn o Δ)
    (ho : ∀ n s, 0 ≤ o n s) (hΔ : ∀ n s t, 0 ≤ Δ n s t)
    {C : S → S → ℝ} {α₀ α : ℝ} (hB : CrossoverBudget W₀ C α₀ o Δ α)
    (φ : S → ℕ) (hφ : ∀ n, RangeOne (fun s t => Real.exp (o n s) * C s t + (1 - Real.exp (-Δ n s t))) φ)
    (f : (S → G) → ℝ) (d : S → ℝ) (hf : OscBound f d) (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0)
    (g : (S → G) → ℝ) (hg : ∀ ω, 0 < g ω) (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t) (n : ℕ) :
    |gibbs (Wn n) (fun ω => f ω * g ω) - gibbs (Wn n) f * gibbs (Wn n) g| ≤
      gibbs (Wn n) g * ((∑ t, if reads t then (1 : ℝ) else 0) * (∑ t, d t) * α ^ R / (1 - α)) :=
  cov_le_uniform_of_interface hW₀ hB.interdep hB.nonneg α₀ hB.row hI ho hΔ α hB.α_nonneg hB.α_lt_one hB.budget
    φ hφ f d hf a R hd g hg reads hfree hreads n

/-- THE PHYSICAL RATE: a covariance decay α per coarse step of spacing a_c and range R is the physical rate
log(1/α)/(R a_c), the same at every cutoff; along any scaling sequence the fine-lattice rate log(1/α)·a_n/(R a_c) carries it -/
theorem physicalGap_of_budget (Sc : Scaling) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (R : ℕ) (hR : 0 < R)
    (a_c : ℝ) (hac : 0 < a_c) :
    PhysicalGapAlong Sc (fun n => Real.log (1 / α) * Sc.a n / (R * a_c)) (Real.log (1 / α) / (R * a_c)) := by
  intro n
  have han : 0 < Sc.a n := Sc.a_pos n
  have hRac : 0 < (R : ℝ) * a_c := mul_pos (by exact_mod_cast hR) hac
  rw [le_div_iff₀ han]
  field_simp
  try exact le_rfl

/-- the physical rate is positive: α < 1 -/
theorem physicalRate_pos (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (R : ℕ) (hR : 0 < R) (a_c : ℝ) (hac : 0 < a_c) :
    0 < Real.log (1 / α) / (R * a_c) := by
  apply div_pos
  · rw [one_div]
    exact Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  · exact mul_pos (by exact_mod_cast hR) hac

end LegacyMassGapChain

end Aperanton

/-!
# Road `R25.5`: the weld (`S-LEAN`)

One implication, with every hypothesis a named interface of the plan's section 2 and nothing else.

THE SYMBOLS. `A β N` stands for the swap defect `A(β; N)` of 69.4 (the box `(N; 2N, 2N, 2N)` at
the
coupling `β`); `evLat m` for the expectation of the lattice theory at the rung `m`, read on the
observables of the limit; `Ksup x m` for the constant of Theorem I (b) of 69.31 at the rung `m`
(the square of the sup of the lattice representative of `x`). They are symbols: no group, lattice
or action is defined in this file, and every statement about them is a hypothesis with its name.

PROVED ON THE PAGE, ASSUMED HERE FOR THE SYMBOLS: `InterfaceICrit` (Lemma 2 and Theorem E♯ of
69.4)
and `InterfaceIState` (Theorem I (b) of 69.31).
OPEN: `InterfaceIBase` (one box at one coupling, the plan's D5), `InterfaceIRung3`, `InterfaceIE1`
(the part consumed: convergence of the expectations and a constant uniform in the rung), the
datum `EuclideanDatum` with OS1, OS2 and OS3 as its fields (I-OS), and `NotGeneralizedFree` (I-NT).
I-UV, I-LOC, I-DECAY and I-COV are not hypotheses: the plan's arrows consume them only through
I-RUNG3 and I-E1.

THE CONCLUSIONS are about the same symbols: the rungs' boxes are cold, and the semigroup that the
datum's reflection-positive form defines contracts at the rate `(13/80)/(2 L_ss a_UV)` off its
unique invariant vector (`(13/80)/(L_ss a_UV)` when the rung step has no remainder: Theorem G).
Nothing in a conclusion restates a hypothesis except `NotGeneralizedFree` in the last theorem,
which is there so that one statement holds the gap and the non-triviality.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace Aperanton

/-! ## 1. The lattice interfaces -/

/-- **I-CRIT**, the part consumed (PROVED ON THE PAGE: Lemma 2 and Theorem E♯ of 69.4 under (H1),
(H1+), (H2) of 69.11; ASSUMED HERE for the symbol `A`): the defect is nonnegative, and a box at
the bar `1/80` has, at twice the side, a defect of at most `68 A²`. -/
structure InterfaceICrit (A : ℝ → ℕ → ℝ) : Prop where
  hA_nonneg : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N
  hdoub : ∀ (β : ℝ) (N : ℕ), A β N ≤ 1 / 80 → A β (2 * N) ≤ 68 * (A β N) ^ 2

/-- **I-BASE** (OPEN: the crossover), in the form of the plan's decision D5: one box, of a side
`L_ss`, at the one coupling `β_UV`, at the bar `1/80`. -/
structure InterfaceIBase (A : ℝ → ℕ → ℝ) (β_UV : ℝ) where
  L_ss : ℕ
  hL_ss : 0 < L_ss
  hcold : A β_UV L_ss ≤ 1 / 80

/-- **I-RUNG3** (OPEN): an increasing map `step` of `[β_UV, ∞)` into itself and a remainder `ε`
with `A(step β; 13 N) ≤ A(β; N) + ε(β)` whenever `A(β; N) ≤ 1/80`, the remainders summing
to at most `3/1600` along `β_{m+1} = step β_m`. (That `step β` is at least the coupling which the
ultraviolet chain matches to a spacing thirteen times finer is what makes `a_UV / 13^m` the
spacing of the rung `m`; it enters the weld through `InterfaceIE1`.) -/
structure InterfaceIRung3 (A : ℝ → ℕ → ℝ) (β_UV : ℝ) where
  step : ℝ → ℝ
  hstep_mem : ∀ β : ℝ, β_UV ≤ β → β_UV ≤ step β
  hstep_mono : ∀ β β' : ℝ, β_UV ≤ β → β ≤ β' → step β ≤ step β'
  ε : ℝ → ℝ
  hR3 : ∀ (β : ℝ) (N : ℕ), β_UV ≤ β → A β N ≤ 1 / 80 →
    A (step β) (13 * N) ≤ A β N + ε β
  hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε (step^[j] β_UV)) ≤ 3 / 1600

/-- the coupling of the rung `m`: `β_0 = β_UV`, `β_{m+1} = step β_m` -/
def rungβ {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (R3 : InterfaceIRung3 A β_UV) (m : ℕ) : ℝ :=
  R3.step^[m] β_UV

/-- the side of the rung `m`'s box over the base side `M`: `13^m · M` -/
def rungN (M m : ℕ) : ℕ := 13 ^ m * M

theorem rungβ_succ {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (R3 : InterfaceIRung3 A β_UV)
    (m : ℕ) :
    rungβ R3 (m + 1) = R3.step (rungβ R3 m) := by
  simp [rungβ, Function.iterate_succ_apply']

theorem rungβ_ge {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (R3 : InterfaceIRung3 A β_UV) (m : ℕ) :
    β_UV ≤ rungβ R3 m := by
  induction m with
  | zero => exact le_refl β_UV
  | succ m ih =>
    rw [rungβ_succ]
    exact R3.hstep_mem _ ih

theorem rungN_zero (M : ℕ) : rungN M 0 = M := by
  simp [rungN]

theorem rungN_succ (M m : ℕ) : rungN M (m + 1) = 13 * rungN M m := by
  simp only [rungN, pow_succ]
  ring

theorem rungN_pos {M : ℕ} (hM : 0 < M) (m : ℕ) : 0 < rungN M m := by
  unfold rungN
  positivity

/-- three doublings bring the bar `1/80` to `1/160` (Theorem E♯ at `k = 3`, from the one-doubling
law) -/
theorem InterfaceICrit.three_doublings {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (β : ℝ)
    (N : ℕ)
    (h : A β N ≤ 1 / 80) : A β (8 * N) ≤ 1 / 160 := by
  have ha0 := IC.hA_nonneg β N
  have hb0 := IC.hA_nonneg β (2 * N)
  have hc0 := IC.hA_nonneg β (2 * (2 * N))
  have h1 := IC.hdoub β N h
  have hsq1 : (A β N) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 h 2
  have hb : A β (2 * N) ≤ 17 / 1600 := by
    have : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith
  have h2 := IC.hdoub β (2 * N) (by linarith)
  have hsq2 : (A β (2 * N)) ^ 2 ≤ (17 / 1600 : ℝ) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have hc : A β (2 * (2 * N)) ≤ 19652 / 2560000 := by
    have : (17 / 1600 : ℝ) ^ 2 = 289 / 2560000 := by norm_num
    linarith
  have h3 := IC.hdoub β (2 * (2 * N)) (by linarith)
  have hsq3 : (A β (2 * (2 * N))) ^ 2 ≤ (19652 / 2560000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hc0 hc 2
  have h8 : 8 * N = 2 * (2 * (2 * N)) := by ring
  rw [h8]
  have : (68 : ℝ) * (19652 / 2560000 : ℝ) ^ 2 ≤ 1 / 160 := by norm_num
  linarith

/-- **THEOREM G′ ON THE RUNGS** (the arithmetic is `SwapDefectSpine.theorem_G_prime_assembly`):
one
doubling of the base brings `1/80` to `17/1600`; the rungs add at most `3/1600`; so the box of the
side `13^m · 2 L_ss` at the coupling `β_m` is at the bar `1/80`, at every rung. -/
theorem rungs_cold {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (IC : InterfaceICrit A)
    (IB : InterfaceIBase A β_UV)
    (R3 : InterfaceIRung3 A β_UV) (m : ℕ) :
    A (rungβ R3 m) (rungN (2 * IB.L_ss) m) ≤
        17 / 1600 + (∑ j ∈ Finset.range m, R3.ε (rungβ R3 j)) ∧
      A (rungβ R3 m) (rungN (2 * IB.L_ss) m) ≤ 1 / 80 := by
  have hA0 : A (rungβ R3 0) (rungN (2 * IB.L_ss) 0) ≤ 17 / 1600 := by
    have hβ0 : rungβ R3 0 = β_UV := rfl
    rw [rungN_zero, hβ0]
    have hd := IC.hdoub β_UV IB.L_ss IB.hcold
    have hsq : (A β_UV IB.L_ss) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (IC.hA_nonneg _ _) IB.hcold 2
    have : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith
  have hstep : ∀ k : ℕ, A (rungβ R3 k) (rungN (2 * IB.L_ss) k) ≤ 1 / 80 →
      A (rungβ R3 (k + 1)) (rungN (2 * IB.L_ss) (k + 1)) ≤
        A (rungβ R3 k) (rungN (2 * IB.L_ss) k) + R3.ε (rungβ R3 k) := by
    intro k hk
    rw [rungβ_succ, rungN_succ]
    exact R3.hR3 (rungβ R3 k) (rungN (2 * IB.L_ss) k) (rungβ_ge R3 k) hk
  exact SwapDefectSpine.theorem_G_prime_assembly
    (fun k => A (rungβ R3 k) (rungN (2 * IB.L_ss) k)) (fun k => R3.ε (rungβ R3 k)) hA0
    (fun k => R3.hε_sum k) hstep m

/-- **THEOREM G ON THE RUNGS**: when the rung step has no remainder along the couplings of the
rungs, the box of the side `13^m · L_ss` itself stays at the bar, with no doubling. -/
theorem rungs_cold_exact {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (IB : InterfaceIBase A β_UV)
    (R3 : InterfaceIRung3 A β_UV) (hε0 : ∀ m : ℕ, R3.ε (rungβ R3 m) ≤ 0) (m : ℕ) :
    A (rungβ R3 m) (rungN IB.L_ss m) ≤ 1 / 80 := by
  induction m with
  | zero =>
    have hβ0 : rungβ R3 0 = β_UV := rfl
    rw [rungN_zero, hβ0]
    exact IB.hcold
  | succ k ih =>
    rw [rungβ_succ, rungN_succ]
    have h := R3.hR3 (rungβ R3 k) (rungN IB.L_ss k) (rungβ_ge R3 k) ih
    have he := hε0 k
    linarith

/-- **THE WALK**: a SUFFICIENT form of I-BASE on the band (Theorem G (i) of 69.31, the form F1 of
the plan's R14). From I-ANCHOR at `β_step 0` (PROVED: Theorem S; assumed here for the symbol) and
the band step `(R2)` (OPEN), the box of the side `8^J L_star` at `β_step J` is at the bar. -/
theorem interfaceIBase_of_band_walk (A : ℝ → ℕ → ℝ) (I_CRIT : InterfaceICrit A)
    (β_step : ℕ → ℝ) (L_star J : ℕ) (hL_star : 0 < L_star)
    (hS : ∀ L : ℕ, L_star ≤ L → A (β_step 0) L ≤ 1 / 80)
    (hR2 : ∀ j < J, ∀ N : ℕ, 8 ^ (j + 1) * L_star ≤ N → A (β_step j) N ≤ 1 / 160 →
      A (β_step (j + 1)) N ≤ A (β_step j) N + 1 / 160) :
    ∃ I : InterfaceIBase A (β_step J), I.L_ss = 8 ^ J * L_star := by
  have hwalk : ∀ j ≤ J, ∀ Λ : ℕ, L_star ≤ Λ →
      A (β_step j) (8 ^ j * Λ) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
      intro _ Λ hΛ
      simpa using hS Λ hΛ
    | succ j ih =>
      intro hj1 Λ hΛ
      have hj_le : j ≤ J := Nat.le_of_succ_le hj1
      have hj_lt : j < J := Nat.lt_of_succ_le hj1
      have hbar := ih hj_le Λ hΛ
      have hhalf := I_CRIT.three_doublings (β_step j) (8 ^ j * Λ) hbar
      have hmul8 : 8 ^ (j + 1) * Λ = 8 * (8 ^ j * Λ) := by rw [pow_succ]; ring
      rw [← hmul8] at hhalf
      have hN_ge : 8 ^ (j + 1) * L_star ≤ 8 ^ (j + 1) * Λ :=
        Nat.mul_le_mul_left (8 ^ (j + 1)) hΛ
      have h := hR2 j hj_lt (8 ^ (j + 1) * Λ) hN_ge hhalf
      linarith
  exact ⟨⟨8 ^ J * L_star, Nat.mul_pos (pow_pos (by decide) J) hL_star,
    hwalk J le_rfl L_star le_rfl⟩, rfl⟩

/-! ## 2. The limit: a Euclidean datum -/

/-- **THE DATUM OF THE LIMIT (I-OS)**: the commutative algebra `Obs` of the Euclidean observables
that the smeared gauge-invariant local fields `fields` generate, with its expectation `ev` (all the
Schwinger functions at once). OS3 is the commutativity. OS1 is the action `rot`, `tr4` of the
Euclidean group that leaves `ev` invariant. OS2 is `rp` on the observables `Pos` of positive time,
with the reflection `refl = rot θmat` and the translations `trans t = tr4 (t e₀)`. The growth
bounds of OS0 have no place in an algebra without topology; what the weld consumes of them is the
constant of `InterfaceIE1`. OS4 is not a field: its rate is the weld's conclusion. -/
structure EuclideanDatum where
  Obs : Type
  [instRing : CommRing Obs]
  [instAlg : Algebra ℝ Obs]
  ev : Obs →ₗ[ℝ] ℝ
  ev_one : ev 1 = 1
  ev_sq_nonneg : ∀ a : Obs, 0 ≤ ev (a * a)
  fields : Submodule ℝ Obs
  fields_gen : Algebra.adjoin ℝ (fields : Set Obs) = ⊤
  rot : Matrix.orthogonalGroup (Fin 4) ℝ → Obs →ₐ[ℝ] Obs
  rot_one : ∀ a : Obs, rot 1 a = a
  rot_mul : ∀ (R R' : Matrix.orthogonalGroup (Fin 4) ℝ) (a : Obs),
    rot (R * R') a = rot R (rot R' a)
  rot_fields : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ), ∀ a ∈ fields, rot R a ∈ fields
  ev_rot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (a : Obs), ev (rot R a) = ev a
  tr4 : (Fin 4 → ℝ) → Obs →ₐ[ℝ] Obs
  tr4_zero : ∀ a : Obs, tr4 0 a = a
  tr4_add : ∀ (v w : Fin 4 → ℝ) (a : Obs), tr4 (v + w) a = tr4 v (tr4 w a)
  tr4_fields : ∀ (v : Fin 4 → ℝ), ∀ a ∈ fields, tr4 v a ∈ fields
  ev_tr4 : ∀ (v : Fin 4 → ℝ) (a : Obs), ev (tr4 v a) = ev a
  rot_tr4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Fin 4 → ℝ) (a : Obs),
    rot R (tr4 v a) = tr4 (R.1.mulVec v) (rot R a)
  θmat : Matrix.orthogonalGroup (Fin 4) ℝ
  θmat_eq : θmat.1 = Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1)
  refl : Obs →ₐ[ℝ] Obs
  refl_eq : ∀ a : Obs, refl a = rot θmat a
  refl_refl : ∀ a : Obs, refl (refl a) = a
  trans : ℝ → Obs →ₐ[ℝ] Obs
  trans_eq : ∀ (t : ℝ) (a : Obs), trans t a = tr4 (Pi.single 0 t) a
  refl_trans : ∀ (t : ℝ) (a : Obs), refl (trans t a) = trans (-t) (refl a)
  Pos : Subalgebra ℝ Obs
  trans_pos : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ Pos, trans t a ∈ Pos
  rp : ∀ a ∈ Pos, 0 ≤ ev (refl a * a)

attribute [instance] EuclideanDatum.instRing EuclideanDatum.instAlg

namespace EuclideanDatum

variable (𝔇 : EuclideanDatum)

theorem ev_refl (a : 𝔇.Obs) : 𝔇.ev (𝔇.refl a) = 𝔇.ev a := by
  rw [𝔇.refl_eq, 𝔇.ev_rot]

theorem ev_trans (t : ℝ) (a : 𝔇.Obs) : 𝔇.ev (𝔇.trans t a) = 𝔇.ev a := by
  rw [𝔇.trans_eq, 𝔇.ev_tr4]

theorem trans_zero (a : 𝔇.Obs) : 𝔇.trans 0 a = a := by
  rw [𝔇.trans_eq]
  have : (Pi.single 0 (0 : ℝ) : Fin 4 → ℝ) = 0 := Pi.single_zero (0 : Fin 4)
  rw [this, 𝔇.tr4_zero]

theorem trans_add (s t : ℝ) (a : 𝔇.Obs) :
    𝔇.trans (s + t) a = 𝔇.trans s (𝔇.trans t a) := by
  rw [𝔇.trans_eq, 𝔇.trans_eq, 𝔇.trans_eq]
  have : (Pi.single 0 (s + t) : Fin 4 → ℝ) = Pi.single 0 s + Pi.single 0 t := by
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [this, 𝔇.tr4_add]

/-- the form of OS2 on the observables of positive time: `(x, y) ↦ ev (refl x · y)` -/
def rpForm : 𝔇.Pos →ₗ[ℝ] 𝔇.Pos →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : 𝔇.Pos => 𝔇.ev (𝔇.refl (x : 𝔇.Obs) * (y : 𝔇.Obs)))
    (fun x₁ x₂ y => by simp [add_mul])
    (fun c x y => by simp)
    (fun x y₁ y₂ => by simp [mul_add])
    (fun c x y => by simp)

theorem rpForm_apply (x y : 𝔇.Pos) :
    𝔇.rpForm x y = 𝔇.ev (𝔇.refl (x : 𝔇.Obs) * (y : 𝔇.Obs)) := rfl

/-- the translation by `max t 0` on the observables of positive time -/
def posShift (t : ℝ) : 𝔇.Pos →ₗ[ℝ] 𝔇.Pos where
  toFun x := ⟨𝔇.trans (max t 0) (x : 𝔇.Obs), 𝔇.trans_pos _ (le_max_right t 0) _ x.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' c x := by
    apply Subtype.ext
    simp

theorem posShift_coe {t : ℝ} (ht : 0 ≤ t) (x : 𝔇.Pos) :
    ((𝔇.posShift t x : 𝔇.Pos) : 𝔇.Obs) = 𝔇.trans t (x : 𝔇.Obs) := by
  change 𝔇.trans (max t 0) (x : 𝔇.Obs) = 𝔇.trans t (x : 𝔇.Obs)
  rw [max_eq_left ht]

/-- **OS2 AS A HILBERT-SPACE DATUM**: the reflection-positive form on the observables of positive
time, the unit as the vacuum, the translations of nonnegative time as the semigroup. -/
def toOSData : OSData 𝔇.Pos where
  S := 𝔇.rpForm
  S_symm := by
    intro x y
    rw [rpForm_apply, rpForm_apply]
    calc 𝔇.ev (𝔇.refl (x : 𝔇.Obs) * (y : 𝔇.Obs))
        = 𝔇.ev (𝔇.refl (𝔇.refl (x : 𝔇.Obs) * (y : 𝔇.Obs))) := (𝔇.ev_refl _).symm
      _ = 𝔇.ev ((x : 𝔇.Obs) * 𝔇.refl (y : 𝔇.Obs)) := by rw [map_mul, 𝔇.refl_refl]
      _ = 𝔇.ev (𝔇.refl (y : 𝔇.Obs) * (x : 𝔇.Obs)) := by rw [mul_comm]
  S_nonneg := fun x => 𝔇.rp (x : 𝔇.Obs) x.2
  u0 := 1
  S_u0 := by
    rw [rpForm_apply]
    simp [𝔇.ev_one]
  shift := 𝔇.posShift
  shift_zero := by
    intro x
    apply Subtype.ext
    rw [𝔇.posShift_coe (le_refl 0), 𝔇.trans_zero]
  shift_add := by
    intro s t hs ht x
    apply Subtype.ext
    rw [𝔇.posShift_coe (add_nonneg hs ht), 𝔇.posShift_coe hs, 𝔇.posShift_coe ht,
      𝔇.trans_add]
  shift_u0 := by
    intro t ht
    apply Subtype.ext
    rw [𝔇.posShift_coe ht]
    simp
  shift_symm := by
    intro t ht x y
    rw [rpForm_apply, rpForm_apply, 𝔇.posShift_coe ht, 𝔇.posShift_coe ht, 𝔇.refl_trans]
    calc 𝔇.ev (𝔇.trans (-t) (𝔇.refl (x : 𝔇.Obs)) * (y : 𝔇.Obs))
        = 𝔇.ev (𝔇.trans t (𝔇.trans (-t) (𝔇.refl (x : 𝔇.Obs)) * (y : 𝔇.Obs))) :=
          (𝔇.ev_trans t _).symm
      _ = 𝔇.ev (𝔇.trans (t + -t) (𝔇.refl (x : 𝔇.Obs)) *
            𝔇.trans t (y : 𝔇.Obs)) := by
          rw [map_mul, 𝔇.trans_add]
      _ = 𝔇.ev (𝔇.refl (x : 𝔇.Obs) * 𝔇.trans t (y : 𝔇.Obs)) := by
          rw [add_neg_cancel, 𝔇.trans_zero]
  shift_bdd := by
    intro x
    refine ⟨𝔇.ev ((x : 𝔇.Obs) * (x : 𝔇.Obs)), 𝔇.ev_sq_nonneg _, ?_⟩
    intro t ht
    rw [rpForm_apply, 𝔇.posShift_coe ht]
    set b : 𝔇.Obs := 𝔇.trans t (x : 𝔇.Obs) with hb
    have hbb : 𝔇.ev (b * b) = 𝔇.ev ((x : 𝔇.Obs) * (x : 𝔇.Obs)) := by
      rw [hb, ← map_mul, 𝔇.ev_trans]
    have haa : 𝔇.ev (𝔇.refl b * 𝔇.refl b) = 𝔇.ev ((x : 𝔇.Obs) * (x : 𝔇.Obs)) := by
      rw [← map_mul, 𝔇.ev_refl, hbb]
    have hsq := 𝔇.ev_sq_nonneg (𝔇.refl b - b)
    have hexp : (𝔇.refl b - b) * (𝔇.refl b - b) =
        𝔇.refl b * 𝔇.refl b - (𝔇.refl b * b + 𝔇.refl b * b) + b * b := by ring
    rw [hexp, map_add, map_sub, map_add, haa, hbb] at hsq
    linarith

/-- the observable `a` has the moments of a Gaussian variable: with `b = a − ev a`,
`ev b^(n+2) = (n+1) · ev b² · ev b^n` for every `n` -/
def IsGaussian (a : 𝔇.Obs) : Prop :=
  ∀ n : ℕ, 𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ (n + 2)) =
    ((n : ℝ) + 1) * 𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 2) *
      𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ n)

/-- **I-NT** (OPEN): the limit is not a generalised free field. The fields are jointly Gaussian
(every connected function of three or more of them vanishes: 71.8, Theorem NT-EXCL) exactly when
every element of their linear span is Gaussian; so: some smeared field is not. -/
def NotGeneralizedFree : Prop := ∃ a ∈ 𝔇.fields, ¬ 𝔇.IsGaussian a

/-- the datum has the mass gap `Δ`: the semigroup of its reflection-positive form contracts at the
rate `Δ > 0` off the vacuum, and the vacuum is its only invariant vector up to a factor -/
def HasMassGap (Δ : ℝ) : Prop :=
  0 < Δ ∧
  (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert 𝔇.toOSData,
    ⟪osVacuum 𝔇.toOSData, ψ⟫ = 0 →
    ‖osSemigroup 𝔇.toOSData t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
    ⟪ψ, osSemigroup 𝔇.toOSData t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2) ∧
  (∀ ψ : OSHilbert 𝔇.toOSData,
    (∀ {t : ℝ}, 0 < t → osSemigroup 𝔇.toOSData t ψ = ψ) ↔
      ψ = ⟪osVacuum 𝔇.toOSData, ψ⟫ • osVacuum 𝔇.toOSData)

end EuclideanDatum

/-! ## 3. The lattice theories at the rungs, read on the limit's observables -/

/-- **I-STATE** (PROVED AS AN IMPLICATION ON THE PAGE: Theorem I (b) of 69.31 with Theorem E♯;
ASSUMED HERE for the symbols): at a rung whose box, of the side `13^m · M` at the coupling `β m`,
is at the bar, the connected function of an observable of positive time and its reflection, `R`
lattice steps apart, is at most `Ksup x m · (68 A)^(R/N)`: the rate `(1/N) ln(1/(68 A))` of
Theorem I (b), written without a logarithm so that `A = 0` needs no separate case. -/
structure InterfaceIState (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ)
    (𝔇 : EuclideanDatum)
    (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ) : Prop where
  hcluster : ∀ x ∈ 𝔇.Pos, ∀ m R : ℕ, A (β m) (rungN M m) ≤ 1 / 80 →
    |evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) - (evLat m x) ^ 2| ≤
      Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ))

/-- **I-E1**, the part consumed (OPEN): the expectations of the lattice theories at the rungs
converge to the datum's, without subsequences (`hlim`), jointly in a translation that converges
(`hlim_shift`), and the constant of Theorem I (b) is bounded along the rungs (`hK`: what the weld
consumes of the growth bounds of OS0). -/
structure InterfaceIE1 (a_UV : ℝ) (𝔇 : EuclideanDatum)
    (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ) : Prop where
  hK : ∀ x ∈ 𝔇.Pos, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K
  hlim : ∀ a : 𝔇.Obs, Tendsto (fun m : ℕ => evLat m a) atTop (𝓝 (𝔇.ev a))
  hlim_shift : ∀ x ∈ 𝔇.Pos, ∀ t : ℝ, 0 ≤ t → ∀ R : ℕ → ℕ,
    Tendsto (fun m : ℕ => a_UV / (13 : ℝ) ^ m * (R m : ℝ)) atTop (𝓝 t) →
    Tendsto
      (fun m : ℕ => evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x))
      atTop (𝓝 (𝔇.ev (𝔇.refl x * 𝔇.trans t x)))

/-! ## 4. The gap transfer and the weld -/

/-- **THE GAP TRANSFER** (I-GAP with I-STATE and I-E1): if at every rung the box of the side
`13^m · M` is at the bar, the datum of the limit has the mass gap `(13/80)/(M a_UV)`: the rate
`ln(80/68)/N_m ≥ (13/80)/N_m` a lattice step is `(13/80)/(M a_UV)` in the unit `a_UV / 13^m`,
the same at every rung, and it passes to the limit of the connected functions. -/
theorem massGap_of_cold_rungs (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (ha_UV : 0 < a_UV)
    (hA_nonneg : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N)
    (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hcold : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80)
    (𝔇 : EuclideanDatum) (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ)
    (Ksup : 𝔇.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState A a_UV β M 𝔇 evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV 𝔇 evLat Ksup) :
    𝔇.HasMassGap ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  set Δ : ℝ := (13 / 80 : ℝ) / ((M : ℝ) * a_UV) with hΔdef
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔ_pos : 0 < Δ := by positivity
  -- the scaling sequence and the lattice rate in lattice units
  set Sc : Scaling := SwapDefectSpine.decimationScaling13 a_UV ha_UV β with hSc
  have hSca : ∀ m : ℕ, Sc.a m = a_UV / (13 : ℝ) ^ m := fun _ => rfl
  set Δlat : ℕ → ℝ := fun m => (13 / 80 : ℝ) / (rungN M m : ℝ) with hΔlat
  have hNcast : ∀ m : ℕ, (rungN M m : ℝ) = (13 : ℝ) ^ m * (M : ℝ) := by
    intro m
    simp [rungN]
  have hNpos : ∀ m : ℕ, (0 : ℝ) < (rungN M m : ℝ) := by
    intro m
    exact_mod_cast rungN_pos hM m
  have hphys : PhysicalGapAlong Sc Δlat Δ := by
    intro m
    rw [hSca m]
    change Δ ≤ (13 / 80 : ℝ) / (rungN M m : ℝ) / (a_UV / (13 : ℝ) ^ m)
    rw [hNcast m, hΔdef]
    have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    apply le_of_eq
    field_simp
  -- the constant, uniform in the rung
  choose Kfun hKfun using fun x : 𝔇.Pos => I_E1.hK (x : 𝔇.Obs) x.2
  set Clat : 𝔇.Pos → ℕ → ℕ → ℝ := fun x m R =>
    evLat m (𝔇.refl (x : 𝔇.Obs) *
        𝔇.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) (x : 𝔇.Obs)) -
      (evLat m (x : 𝔇.Obs)) ^ 2 with hClat
  have hK_nonneg : ∀ x : 𝔇.Pos, 0 ≤ Kfun x := by
    intro x
    have h1 := I_STATE.hcluster (x : 𝔇.Obs) x.2 0 0 (hcold 0)
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at h1
    exact le_trans (le_trans (abs_nonneg _) h1) (hKfun x 0)
  have hlog : Real.log (17 / 20 : ℝ) ≤ -(13 / 80) := by
    have h := SwapDefectSpine.rate_const_real.2
    have h2 : Real.log (17 / 20 : ℝ) = -Real.log (80 / 68) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hbound : ∀ (x : 𝔇.Pos) (m R : ℕ),
      |Clat x m R| ≤ Kfun x * Real.exp (-Δlat m * (R : ℝ)) := by
    intro x m R
    have h1 := I_STATE.hcluster (x : 𝔇.Obs) x.2 m R (hcold m)
    have hA0 := hA_nonneg (β m) (rungN M m)
    have hAm := hcold m
    have hexp_nonneg : (0 : ℝ) ≤ (R : ℝ) / (rungN M m : ℝ) :=
      div_nonneg (Nat.cast_nonneg R) (hNpos m).le
    have hbase_nonneg : (0 : ℝ) ≤ 68 * A (β m) (rungN M m) := by positivity
    have hbase_le : 68 * A (β m) (rungN M m) ≤ 17 / 20 := by linarith
    have hpow : (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) ≤
        Real.exp (-Δlat m * (R : ℝ)) := by
      calc (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ))
          ≤ (17 / 20 : ℝ) ^ ((R : ℝ) / (rungN M m : ℝ)) :=
            Real.rpow_le_rpow hbase_nonneg hbase_le hexp_nonneg
        _ = Real.exp (Real.log (17 / 20) * ((R : ℝ) / (rungN M m : ℝ))) := by
            rw [Real.rpow_def_of_pos (by norm_num)]
        _ ≤ Real.exp (-Δlat m * (R : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_right hlog hexp_nonneg
            have hrw : -Δlat m * (R : ℝ) = -(13 / 80) * ((R : ℝ) / (rungN M m : ℝ)) := by
              rw [hΔlat]
              have hne : (rungN M m : ℝ) ≠ 0 := (hNpos m).ne'
              field_simp
            rw [hrw]
            exact hmul
    have hpow_nonneg :
        (0 : ℝ) ≤ (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) :=
      Real.rpow_nonneg hbase_nonneg _
    calc |Clat x m R|
        ≤ Ksup (x : 𝔇.Obs) m *
            (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) := h1
      _ ≤ Kfun x * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hKfun x m) hpow_nonneg
      _ ≤ Kfun x * Real.exp (-Δlat m * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (hK_nonneg x)
  -- the limit of the lattice functions is the datum's connected function
  have hlimit : ∀ (x : 𝔇.Pos) {t : ℝ}, 0 ≤ t → ∀ R : ℕ → ℕ,
      Tendsto (fun m : ℕ => Sc.a m * (R m : ℝ)) atTop (𝓝 t) →
      Tendsto (fun m : ℕ => Clat x m (R m)) atTop
        (𝓝 (𝔇.toOSData.S x (𝔇.toOSData.shift t x) -
          (𝔇.toOSData.S x 𝔇.toOSData.u0) ^ 2)) := by
    intro x t ht R hR
    have h1 := I_E1.hlim_shift (x : 𝔇.Obs) x.2 t ht R hR
    have h2 := (I_E1.hlim (x : 𝔇.Obs)).pow 2
    have hS1 : 𝔇.toOSData.S x (𝔇.toOSData.shift t x) =
        𝔇.ev (𝔇.refl (x : 𝔇.Obs) * 𝔇.trans t (x : 𝔇.Obs)) := by
      change 𝔇.rpForm x (𝔇.posShift t x) = _
      rw [EuclideanDatum.rpForm_apply, 𝔇.posShift_coe ht]
    have hS2 : 𝔇.toOSData.S x 𝔇.toOSData.u0 = 𝔇.ev (x : 𝔇.Obs) := by
      change 𝔇.rpForm x 1 = _
      rw [EuclideanDatum.rpForm_apply]
      simp [𝔇.ev_refl]
    rw [hS1, hS2]
    exact h1.sub h2
  have hcluster_E : ∀ (x : 𝔇.Pos) {t : ℝ}, 0 ≤ t →
      |𝔇.toOSData.S x (𝔇.toOSData.shift t x) - (𝔇.toOSData.S x 𝔇.toOSData.u0) ^ 2| ≤
        Kfun x * Real.exp (-Δ * t) := by
    intro x t ht
    have hcl : ClustersUniformly Sc (Clat x) Δ (Kfun x) :=
      clustersUniformly_of_gap Sc Δlat Δ hphys (Clat x) (Kfun x) (hK_nonneg x) (hbound x)
    exact cluster_of_limit Sc (Clat x) Δ (Kfun x) hcl
      (fun s => 𝔇.toOSData.S x (𝔇.toOSData.shift s x) -
        (𝔇.toOSData.S x 𝔇.toOSData.u0) ^ 2)
      t ht (hlimit x ht)
  exact ⟨hΔ_pos,
    fun {_t} ht => os_semigroup_mass_gap 𝔇.toOSData hΔ_pos Kfun hcluster_E ht,
    fun ψ => os_vacuum_unique 𝔇.toOSData hΔ_pos Kfun hcluster_E ψ⟩

/-- **THE WELD OF THE GAP (`R25.5`, `S-LEAN`): THEOREM G′ AND THE GAP TRANSFER.** Under I-CRIT and
I-STATE (proved on the page, assumed for the symbols) and the open I-BASE, I-RUNG3, I-E1 and I-OS:
every rung's box, of the side `13^m · 2 L_ss`, is at the bar `1/80`, and the datum of the limit
has the mass gap `(13/80)/(2 L_ss a_UV)`. -/
theorem continuum_yang_mills_mass_gap_weld (A : ℝ → ℕ → ℝ) (β_UV a_UV : ℝ)
    (ha_UV : 0 < a_UV)
    (I_CRIT : InterfaceICrit A) (I_BASE : InterfaceIBase A β_UV)
    (I_RUNG3 : InterfaceIRung3 A β_UV)
    (I_OS : EuclideanDatum)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState A a_UV (rungβ I_RUNG3) (2 * I_BASE.L_ss) I_OS evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV I_OS evLat Ksup) :
    (∀ m : ℕ, A (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m) ≤ 1 / 80) ∧
      I_OS.HasMassGap ((13 / 80 : ℝ) / (2 * (I_BASE.L_ss : ℝ) * a_UV)) := by
  have hcold : ∀ m : ℕ, A (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m) ≤ 1 / 80 :=
    fun m => (rungs_cold I_CRIT I_BASE I_RUNG3 m).2
  have hM : 0 < 2 * I_BASE.L_ss := Nat.mul_pos (by decide) I_BASE.hL_ss
  have h := massGap_of_cold_rungs A a_UV ha_UV I_CRIT.hA_nonneg (rungβ I_RUNG3)
    (2 * I_BASE.L_ss) hM hcold I_OS evLat Ksup I_STATE I_E1
  have hcast : ((2 * I_BASE.L_ss : ℕ) : ℝ) * a_UV = 2 * (I_BASE.L_ss : ℝ) * a_UV := by
    push_cast
    ring
  rw [hcast] at h
  exact ⟨hcold, h⟩

/-- **THE WELD WITH NO REMAINDER: THEOREM G AND THE GAP TRANSFER.** When the rung step has no
remainder along the couplings of the rungs, the boxes of the sides `13^m · L_ss` are at the bar
with no doubling, and the gap is `(13/80)/(L_ss a_UV)`. -/
theorem continuum_yang_mills_mass_gap_weld_exact (A : ℝ → ℕ → ℝ) (β_UV a_UV : ℝ)
    (ha_UV : 0 < a_UV)
    (I_CRIT : InterfaceICrit A) (I_BASE : InterfaceIBase A β_UV)
    (I_RUNG3 : InterfaceIRung3 A β_UV) (hε0 : ∀ m : ℕ, I_RUNG3.ε (rungβ I_RUNG3 m) ≤ 0)
    (I_OS : EuclideanDatum)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState A a_UV (rungβ I_RUNG3) I_BASE.L_ss I_OS evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV I_OS evLat Ksup) :
    (∀ m : ℕ, A (rungβ I_RUNG3 m) (rungN I_BASE.L_ss m) ≤ 1 / 80) ∧
      I_OS.HasMassGap ((13 / 80 : ℝ) / ((I_BASE.L_ss : ℝ) * a_UV)) := by
  have hcold : ∀ m : ℕ, A (rungβ I_RUNG3 m) (rungN I_BASE.L_ss m) ≤ 1 / 80 :=
    fun m => rungs_cold_exact I_BASE I_RUNG3 hε0 m
  exact ⟨hcold, massGap_of_cold_rungs A a_UV ha_UV I_CRIT.hA_nonneg (rungβ I_RUNG3)
    I_BASE.L_ss I_BASE.hL_ss hcold I_OS evLat Ksup I_STATE I_E1⟩

/-- **THE STATEMENT WITH ITS OPEN INTERFACES NAMED**: with I-NT beside the hypotheses of the weld,
the datum of the limit is not a generalised free field and has a mass gap. -/
theorem continuum_yang_mills_gap_and_nontriviality (A : ℝ → ℕ → ℝ) (β_UV a_UV : ℝ)
    (ha_UV : 0 < a_UV)
    (I_CRIT : InterfaceICrit A) (I_BASE : InterfaceIBase A β_UV)
    (I_RUNG3 : InterfaceIRung3 A β_UV)
    (I_OS : EuclideanDatum)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState A a_UV (rungβ I_RUNG3) (2 * I_BASE.L_ss) I_OS evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV I_OS evLat Ksup)
    (I_NT : I_OS.NotGeneralizedFree) :
    ∃ Δ : ℝ, I_OS.HasMassGap Δ ∧ I_OS.NotGeneralizedFree :=
  ⟨_, (continuum_yang_mills_mass_gap_weld A β_UV a_UV ha_UV I_CRIT I_BASE I_RUNG3 I_OS evLat Ksup
    I_STATE I_E1).2, I_NT⟩

#print axioms chain_cov_le
#print axioms physicalGap_of_budget
#print axioms physicalRate_pos
#print axioms interfaceIBase_of_band_walk
#print axioms rungs_cold
#print axioms rungs_cold_exact
#print axioms massGap_of_cold_rungs
#print axioms continuum_yang_mills_mass_gap_weld
#print axioms continuum_yang_mills_mass_gap_weld_exact
#print axioms continuum_yang_mills_gap_and_nontriviality

end Aperanton
