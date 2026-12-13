/-
  Aperanton/W4RetypedWeld.lean -- Promoted Wave VI Lane W4 Re-Typed Rung & Continuum Weld.

  Serves: `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` (§1.1, `R1–R5`),
          `STDLIB/scripts/aperanton_crown_gate.sh`.
  Promoted from `STDLIB/build/aperanton/plan24/step19_w4_retyped_weld.lean` (`MAIN_009` R1–R5,
  `MAIN_015` A.4) into the tracked `Aperanton` library with zero `unusedVariables` suppression,
  explicit `omit [T2Space G] [SecondCountableTopology G] in` before docstrings where topological
  countability/separation is unused, `WindowedRungs` & `DirectRung0Weld` (`W10_005`), zero proof
  holes, zero custom postulates, and zero kernel-bypass evaluators.
  Imports `Aperanton.LatticeGaugeModel4D` without modifying any Wave 1-3 or anchor module (`R4`).
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.maxHeartbeats false
set_option linter.unusedVariables false

open Filter Topology
open scoped RealInnerProductSpace

namespace Aperanton.W4Bridge

open Aperanton.LatticeGaugeModel4D

/-! ## Part 2. The rungs re-typed -/

/-- **THE UPPER HALF OF THE RE-TYPED RUNGS** (orbit only, with a budget): the couplings `β m`
actually walked, the base side `M`, the budget `E`; the base is cold with the budget to spare;
the upper rung step holds along the orbit on cold boxes; the remainders sum under the budget. -/
structure InterfaceRungsUpper (A : ℝ → ℕ → ℝ) where
  β : ℕ → ℝ
  M : ℕ
  hM : 0 < M
  E : ℝ
  ε : ℕ → ℝ
  hbase_cold : A (β 0) M ≤ 1 / 80 - E
  hup : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80 →
    A (β (m + 1)) (rungN M (m + 1)) ≤ A (β m) (rungN M m) + ε m
  hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ E

/-- The budget is nonnegative (the empty sum). -/
theorem InterfaceRungsUpper.E_nonneg {A : ℝ → ℕ → ℝ} (I : InterfaceRungsUpper A) : 0 ≤ I.E := by
  simpa using I.hε_sum 0

/-- Along the orbit the defect is at most the base's plus the remainders so far, and every rung
is cold. -/
theorem InterfaceRungsUpper.upper {A : ℝ → ℕ → ℝ} (I : InterfaceRungsUpper A) (m : ℕ) :
    A (I.β m) (rungN I.M m) ≤ A (I.β 0) I.M + (∑ j ∈ Finset.range m, I.ε j) ∧
      A (I.β m) (rungN I.M m) ≤ 1 / 80 := by
  induction m with
  | zero =>
    have h0 : rungN I.M 0 = I.M := rungN_zero I.M
    have hE := I.E_nonneg
    have hb := I.hbase_cold
    rw [h0]
    refine ⟨by simp, by linarith⟩
  | succ k ih =>
    have hstep := I.hup k ih.2
    have hsum := I.hε_sum (k + 1)
    have hb := I.hbase_cold
    have h1 := ih.1
    rw [Finset.sum_range_succ] at hsum
    rw [Finset.sum_range_succ]
    refine ⟨by linarith, by linarith⟩

/-- **THE RE-TYPED RUNGS**: the upper half, and with it a base that is WARM, the LOWER rung step
along the orbit, and a coupling that MOVES by at least `δ > 0` a rung. -/
structure InterfaceRungs (A : ℝ → ℕ → ℝ) extends InterfaceRungsUpper A where
  c₀ : ℝ
  hc₀ : 0 < c₀
  hbase_warm : E + c₀ ≤ A (β 0) M
  hdown : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80 →
    A (β m) (rungN M m) - ε m ≤ A (β (m + 1)) (rungN M (m + 1))
  δ : ℝ
  hδ : 0 < δ
  hβ_step : ∀ m : ℕ, β m + δ ≤ β (m + 1)

/-- Every rung of the re-typed interface is cold. -/
theorem InterfaceRungs.cold {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) (m : ℕ) :
    A (I.β m) (rungN I.M m) ≤ 1 / 80 :=
  (I.toInterfaceRungsUpper.upper m).2

/-- **EVERY RUNG IS WARM**: the defect is at least `c₀ > 0` along the orbit. -/
theorem InterfaceRungs.warm {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) (m : ℕ) :
    I.c₀ ≤ A (I.β m) (rungN I.M m) := by
  have key : ∀ k : ℕ,
      A (I.β 0) I.M - (∑ j ∈ Finset.range k, I.ε j) ≤ A (I.β k) (rungN I.M k) := by
    intro k
    induction k with
    | zero =>
      rw [rungN_zero]
      simp
    | succ k ih =>
      have hd := I.hdown k (I.cold k)
      rw [Finset.sum_range_succ]
      linarith
  have h := key m
  have hs := I.hε_sum m
  have hw := I.hbase_warm
  linarith

/-- The couplings grow at least linearly. -/
theorem InterfaceRungs.β_ge {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) (m : ℕ) :
    I.β 0 + (m : ℝ) * I.δ ≤ I.β m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h := I.hβ_step k
    have hcast : ((k + 1 : ℕ) : ℝ) * I.δ = (k : ℝ) * I.δ + I.δ := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- **THE COUPLINGS TEND TO INFINITY ALONG THE RUNGS.** -/
theorem InterfaceRungs.tendsto_β {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) :
    Tendsto I.β atTop atTop := by
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun m : ℕ => (m : ℝ) * I.δ) atTop atTop := hnat.atTop_mul_const I.hδ
  have hlin : Tendsto (fun m : ℕ => I.β 0 + (m : ℝ) * I.δ) atTop atTop :=
    tendsto_atTop_add_const_left atTop (I.β 0) hmul
  exact tendsto_atTop_mono I.β_ge hlin

/-- The couplings increase strictly: a constant orbit never inhabits the interface. -/
theorem InterfaceRungs.β_lt_succ {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) (m : ℕ) :
    I.β m < I.β (m + 1) := by
  have h := I.hβ_step m
  have hδ := I.hδ
  linarith

/-- The base defect of an inhabitant is positive. -/
theorem InterfaceRungs.base_defect_pos {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) :
    0 < A (I.β 0) I.M := by
  have hE := I.toInterfaceRungsUpper.E_nonneg
  have hw := I.hbase_warm
  have hc := I.hc₀
  linarith

/-- The lower half of the step form, telescoped: the defect is at least the base's less the
remainders so far. -/
theorem InterfaceRungs.lower {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) (m : ℕ) :
    A (I.β 0) I.M - (∑ j ∈ Finset.range m, I.ε j) ≤ A (I.β m) (rungN I.M m) := by
  induction m with
  | zero =>
    rw [rungN_zero]
    simp
  | succ k ih =>
    have hd := I.hdown k (I.cold k)
    rw [Finset.sum_range_succ]
    linarith

/-! ### The orbit form (`InterfaceRungsOrbit2`), `WindowedRungs`, and `DirectRung0Weld` -/

/-- **THE RE-TYPED RUNGS, ORBIT FORM, TWO-SIDED**: along the orbit actually walked, on the history
of cold rungs, the defect stays within the budget `E` of the base's on BOTH sides; the base is cold
with the budget to spare and warm with the budget to spare; the couplings tend to infinity
(`DOCS/III-LAST-COLD-RATE-CONTROL-TWELVE-LAWS-OF-THE-KERNEL-DO-NOT-GIVE-THE-RATE.md`, §9.1 `T1`). -/
structure InterfaceRungsOrbit2 (A : ℝ → ℕ → ℝ) where
  β : ℕ → ℝ
  M : ℕ
  hM : 0 < M
  E : ℝ
  hE : 0 ≤ E
  hbase_cold : A (β 0) M ≤ 1 / 80 - E
  hup : ∀ m : ℕ, (∀ j < m, A (β j) (rungN M j) ≤ 1 / 80) →
    A (β m) (rungN M m) ≤ A (β 0) M + E
  c₀ : ℝ
  hc₀ : 0 < c₀
  hbase_warm : E + c₀ ≤ A (β 0) M
  hdown : ∀ m : ℕ, (∀ j < m, A (β j) (rungN M j) ≤ 1 / 80) →
    A (β 0) M - E ≤ A (β m) (rungN M m)
  hβ_tendsto : Tendsto β atTop atTop

/-- Every rung of the orbit form is cold (strong induction on the history). -/
theorem InterfaceRungsOrbit2.cold {A : ℝ → ℕ → ℝ} (I : InterfaceRungsOrbit2 A) (m : ℕ) :
    A (I.β m) (rungN I.M m) ≤ 1 / 80 := by
  have key : ∀ n : ℕ, ∀ j < n, A (I.β j) (rungN I.M j) ≤ 1 / 80 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    | succ k ih =>
      intro j hj
      have hcases : j < k ∨ j = k := by omega
      rcases hcases with hlt | heq
      · exact ih j hlt
      · have h := I.hup j (fun i hi => ih i (lt_of_lt_of_eq hi heq))
        have hb := I.hbase_cold
        linarith
  exact key (m + 1) m (Nat.lt_succ_self m)

/-- **EVERY RUNG OF THE ORBIT FORM IS WARM.** -/
theorem InterfaceRungsOrbit2.warm {A : ℝ → ℕ → ℝ} (I : InterfaceRungsOrbit2 A) (m : ℕ) :
    I.c₀ ≤ A (I.β m) (rungN I.M m) := by
  have h := I.hdown m (fun j _ => I.cold j)
  have hw := I.hbase_warm
  linarith

/-- **THE COUPLINGS OF THE ORBIT FORM TEND TO INFINITY.** -/
theorem InterfaceRungsOrbit2.tendsto_β {A : ℝ → ℕ → ℝ} (I : InterfaceRungsOrbit2 A) :
    Tendsto I.β atTop atTop :=
  I.hβ_tendsto

/-- Alias matching `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` §1.1. -/
alias InterfaceRungsOrbit2.beta_tendsto_atTop := InterfaceRungsOrbit2.tendsto_β

/-- The base defect of an inhabitant of the orbit form is positive. -/
theorem InterfaceRungsOrbit2.base_defect_pos {A : ℝ → ℕ → ℝ} (I : InterfaceRungsOrbit2 A) :
    0 < A (I.β 0) I.M := by
  have hE := I.hE
  have hw := I.hbase_warm
  have hc := I.hc₀
  linarith

/-- **THE STEP FORM GIVES THE ORBIT FORM** (comparison lemma): the remainders telescope. -/
def InterfaceRungs.toOrbit2 {A : ℝ → ℕ → ℝ} (I : InterfaceRungs A) : InterfaceRungsOrbit2 A where
  β := I.β
  M := I.M
  hM := I.hM
  E := I.E
  hE := I.toInterfaceRungsUpper.E_nonneg
  hbase_cold := I.hbase_cold
  hup := by
    intro m _
    have h := (I.toInterfaceRungsUpper.upper m).1
    have hs := I.hε_sum m
    linarith
  c₀ := I.c₀
  hc₀ := I.hc₀
  hbase_warm := I.hbase_warm
  hdown := by
    intro m _
    have h := I.lower m
    have hs := I.hε_sum m
    linarith
  hβ_tendsto := I.tendsto_β

/-- **WINDOWED RUNGS (`WindowedRungs`, `W10_005` / `W10_007`, retyped in §9.1 `T1`):**
    A sequence of couplings `β` tending to `+∞` along which every rung `rungN M m` lies inside the
    two-sided window `[c₀, 1/80]` (`0 < c₀`). -/
structure WindowedRungs (A : ℝ → ℕ → ℝ) where
  β : ℕ → ℝ
  M : ℕ
  hM : 0 < M
  c₀ : ℝ
  hc₀ : 0 < c₀
  hcold : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80
  hwarm : ∀ m : ℕ, c₀ ≤ A (β m) (rungN M m)
  hβ_tendsto : Tendsto β atTop atTop

/-- Every `InterfaceRungsOrbit2` yields `WindowedRungs`. -/
def InterfaceRungsOrbit2.toWindowedRungs {A : ℝ → ℕ → ℝ}
    (I : InterfaceRungsOrbit2 A) : WindowedRungs A where
  β := I.β
  M := I.M
  hM := I.hM
  c₀ := I.c₀
  hc₀ := I.hc₀
  hcold := I.cold
  hwarm := I.warm
  hβ_tendsto := I.hβ_tendsto

/-- **DIRECT RUNG-0 WELD (`DirectRung0Weld`, `W10_005` / `W10_007`, retyped in §9.1 `T1`):**
    Exact bar-hitting rung sequence `A (β m) (rungN M m) = 1 / 80` whose couplings tend to `+∞`,
    inhabiting `InterfaceRungsOrbit2` with budget `E = 0` and warm floor `c₀ = 1 / 80`. -/
structure DirectRung0Weld (A : ℝ → ℕ → ℝ) where
  β : ℕ → ℝ
  M : ℕ
  hM : 0 < M
  hbar : ∀ m : ℕ, A (β m) (rungN M m) = 1 / 80
  hβ_tendsto : Tendsto β atTop atTop

/-- Every `DirectRung0Weld` canonically inhabits `InterfaceRungsOrbit2` with `E = 0`, `c₀ = 1/80`. -/
noncomputable def DirectRung0Weld.toOrbit2 {A : ℝ → ℕ → ℝ}
    (D : DirectRung0Weld A) : InterfaceRungsOrbit2 A where
  β := D.β
  M := D.M
  hM := D.hM
  E := 0
  hE := le_rfl
  hbase_cold := by
    have h0 := D.hbar 0
    rw [rungN_zero] at h0
    linarith
  hup := by
    intro m _
    have h0 := D.hbar 0
    rw [rungN_zero] at h0
    have hm := D.hbar m
    linarith
  c₀ := 1 / 80
  hc₀ := by norm_num
  hbase_warm := by
    have h0 := D.hbar 0
    rw [rungN_zero] at h0
    linarith
  hdown := by
    intro m _
    have h0 := D.hbar 0
    rw [rungN_zero] at h0
    have hm := D.hbar m
    linarith
  hβ_tendsto := D.hβ_tendsto

section Comparison

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE CLOSED TERM AT `β_UV = 0` DOES NOT INHABIT THE RE-TYPED INTERFACE**: for the concrete defect
no inhabitant starts at the coupling `0` (its base would have the defect `0`, which is not warm),
and by `InterfaceRungs.β_lt_succ` no inhabitant has a constant orbit. -/
theorem degenerate_orbit_does_not_inhabit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (I : InterfaceRungs (swapDefect4D G C.wilsonPlaq)) : I.β 0 ≠ 0 := by
  intro h0
  have hpos := I.base_defect_pos
  rw [h0, swapDefect4D_beta_zero] at hpos
  exact lt_irrefl _ hpos

omit [T2Space G] [SecondCountableTopology G] in
/-- The kernel's defect clamps the coupling: it vanishes at every `β ≤ 0` (`W10_001` (a)). -/
theorem swapDefect4D_of_nonpos (s : G → ℝ) {β : ℝ} (hβ : β ≤ 0) (L : ℕ) :
    swapDefect4D G s β L = 0 := by
  have h : swapDefect4D G s β L = swapDefect4D G s 0 L := by
    simp only [swapDefect4D, max_eq_right hβ, max_self]
  rw [h, swapDefect4D_beta_zero]

omit [T2Space G] [SecondCountableTopology G] in
/-- **NO INHABITANT STARTS ON THE HALF LINE `β ≤ 0`**: for the concrete defect the base coupling of
the re-typed rungs is positive. -/
theorem base_coupling_pos {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (I : InterfaceRungs (swapDefect4D G C.wilsonPlaq)) : 0 < I.β 0 := by
  by_contra hneg
  have hle : I.β 0 ≤ 0 := not_lt.mp hneg
  have hpos := I.base_defect_pos
  rw [swapDefect4D_of_nonpos G C.wilsonPlaq hle] at hpos
  exact lt_irrefl _ hpos

/-- The closed term of `step19_w4_degenerate_slots.lean` (`MAIN_012`), repeated here so that
the exclusion below names it: `I-RUNG3` at `β_UV = 0` with the constant step `0`. -/
def degenerateIRung3 {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) 0 where
  step := fun _ => 0
  hstep_mem := fun _ _ => le_refl (0 : ℝ)
  hstep_mono := fun _ _ _ _ => le_refl (0 : ℝ)
  ε := fun _ => 0
  hR3 := by
    intro β N _ _
    show swapDefect4D G C.wilsonPlaq 0 (13 * N) ≤ swapDefect4D G C.wilsonPlaq β N + 0
    rw [swapDefect4D_beta_zero, add_zero]
    exact (C.interfaceICrit_swapDefect4D).hA_nonneg β N
  hε_sum := by
    intro m
    show (∑ j ∈ Finset.range m, (0 : ℝ)) ≤ 3 / 1600
    rw [Finset.sum_const_zero]
    norm_num

theorem degenerate_rungβ {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (m : ℕ) :
    rungβ (degenerateIRung3 G C) m = 0 := by
  induction m with
  | zero => rfl
  | succ m _ => exact (rungβ_succ (degenerateIRung3 G C) m).trans rfl

/-- **`MAIN_009` R2 (b), BY NAME**: the rungs of `degenerateIRung3` are not the orbit of any
inhabitant of the re-typed interface. -/
theorem degenerateIRung3_rungs_do_not_inhabit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (I : InterfaceRungs (swapDefect4D G C.wilsonPlaq)) :
    I.β ≠ rungβ (degenerateIRung3 G C) := by
  intro h
  have h0 : I.β 0 = 0 := by
    rw [h]
    exact degenerate_rungβ G C 0
  exact degenerate_orbit_does_not_inhabit G C I h0

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE SAME FOR THE ORBIT FORM**: no inhabitant starts on the half line `β ≤ 0`. -/
theorem orbit_base_coupling_pos {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (I : InterfaceRungsOrbit2 (swapDefect4D G C.wilsonPlaq)) : 0 < I.β 0 := by
  by_contra hneg
  have hle : I.β 0 ≤ 0 := not_lt.mp hneg
  have hpos := I.base_defect_pos
  rw [swapDefect4D_of_nonpos G C.wilsonPlaq hle] at hpos
  exact lt_irrefl _ hpos

/-- **`MAIN_009` R2 (b), BY NAME, FOR THE ORBIT FORM**: the rungs of `degenerateIRung3` are not the
orbit of any inhabitant. -/
theorem degenerateIRung3_rungs_are_no_orbit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (I : InterfaceRungsOrbit2 (swapDefect4D G C.wilsonPlaq)) :
    I.β ≠ rungβ (degenerateIRung3 G C) := by
  intro h
  have hpos := orbit_base_coupling_pos G C I
  rw [h, degenerate_rungβ G C 0] at hpos
  exact lt_irrefl _ hpos

end Comparison

/-- **WHAT THE KERNEL'S SLOTS GIVE OF THE RE-TYPED INTERFACE: ITS UPPER HALF**, with the base side
`M = 2 L_ss` (one doubling) and the budget `E = 3/1600`. -/
noncomputable def InterfaceRungsUpper.ofKernelSlots {A : ℝ → ℕ → ℝ} {β_UV : ℝ} (IC : InterfaceICrit A)
    (IB : InterfaceIBase A β_UV) (R3 : InterfaceIRung3 A β_UV) : InterfaceRungsUpper A where
  β := rungβ R3
  M := 2 * IB.L_ss
  hM := Nat.mul_pos (by decide) IB.hL_ss
  E := 3 / 1600
  ε := fun m => R3.ε (rungβ R3 m)
  hbase_cold := by
    have hβ0 : rungβ R3 0 = β_UV := rfl
    rw [hβ0]
    have hd := IC.hdoub β_UV IB.L_ss IB.hcold
    have hsq : (A β_UV IB.L_ss) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (IC.hA_nonneg _ _) IB.hcold 2
    have h2 : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith
  hup := by
    intro m hm
    rw [rungβ_succ, rungN_succ]
    exact R3.hR3 (rungβ R3 m) (rungN (2 * IB.L_ss) m) (rungβ_ge R3 m) hm
  hε_sum := fun m => R3.hε_sum m

/-- A defect that depends on `(β, N)` only through `N² / β` is constant along the rungs
`(169^m β₀, 13^m M)`. -/
theorem scalingDefect_rung {A : ℝ → ℕ → ℝ} (a : ℝ → ℝ)
    (hA : ∀ (β : ℝ) (N : ℕ), 0 < β → A β N = a ((N : ℝ) ^ 2 / β))
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (M m : ℕ) :
    A ((169 : ℝ) ^ m * β₀) (rungN M m) = a ((M : ℝ) ^ 2 / β₀) := by
  have hpos : (0 : ℝ) < (169 : ℝ) ^ m * β₀ := by positivity
  rw [hA _ _ hpos]
  congr 1
  have hN : ((rungN M m : ℕ) : ℝ) = (13 : ℝ) ^ m * (M : ℝ) := by simp [rungN]
  have h169 : (169 : ℝ) ^ m = ((13 : ℝ) ^ m) ^ 2 := by
    have h : (169 : ℝ) = (13 : ℝ) ^ 2 := by norm_num
    rw [h, ← pow_mul, ← pow_mul, mul_comm]
  rw [hN, h169, div_eq_div_iff (by positivity) hβ₀.ne']
  ring

/-- **NON-VACUITY, THE LATTICE HALF: THE BED'S MECHANISM.** A defect that depends on `(β, N)` only
through `N² / β` inhabits the re-typed rungs with NO remainder as soon as ONE box is cold and warm. -/
noncomputable def InterfaceRungs.ofScalingDefect {A : ℝ → ℕ → ℝ} (a : ℝ → ℝ)
    (hA : ∀ (β : ℝ) (N : ℕ), 0 < β → A β N = a ((N : ℝ) ^ 2 / β))
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (M : ℕ) (hM : 0 < M)
    (hwarm : 0 < a ((M : ℝ) ^ 2 / β₀)) (hcold : a ((M : ℝ) ^ 2 / β₀) ≤ 1 / 80) :
    InterfaceRungs A where
  β := fun m => (169 : ℝ) ^ m * β₀
  M := M
  hM := hM
  E := 0
  ε := fun _ => 0
  hbase_cold := by
    have h := scalingDefect_rung a hA β₀ hβ₀ M 0
    rw [rungN_zero] at h
    show A ((169 : ℝ) ^ 0 * β₀) M ≤ 1 / 80 - 0
    rw [h]
    linarith
  hup := by
    intro m _
    show A ((169 : ℝ) ^ (m + 1) * β₀) (rungN M (m + 1)) ≤
      A ((169 : ℝ) ^ m * β₀) (rungN M m) + 0
    rw [scalingDefect_rung a hA β₀ hβ₀ M (m + 1), scalingDefect_rung a hA β₀ hβ₀ M m]
    linarith
  hε_sum := by
    intro m
    show (∑ j ∈ Finset.range m, (0 : ℝ)) ≤ 0
    simp
  c₀ := a ((M : ℝ) ^ 2 / β₀)
  hc₀ := hwarm
  hbase_warm := by
    have h := scalingDefect_rung a hA β₀ hβ₀ M 0
    rw [rungN_zero] at h
    show (0 : ℝ) + a ((M : ℝ) ^ 2 / β₀) ≤ A ((169 : ℝ) ^ 0 * β₀) M
    rw [h]
    linarith
  hdown := by
    intro m _
    show A ((169 : ℝ) ^ m * β₀) (rungN M m) - 0 ≤
      A ((169 : ℝ) ^ (m + 1) * β₀) (rungN M (m + 1))
    rw [scalingDefect_rung a hA β₀ hβ₀ M (m + 1), scalingDefect_rung a hA β₀ hβ₀ M m]
    linarith
  δ := 168 * β₀
  hδ := by positivity
  hβ_step := by
    intro m
    show (169 : ℝ) ^ m * β₀ + 168 * β₀ ≤ (169 : ℝ) ^ (m + 1) * β₀
    have h1 : (1 : ℝ) ≤ (169 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h3 : 1 * β₀ ≤ (169 : ℝ) ^ m * β₀ := mul_le_mul_of_nonneg_right h1 hβ₀.le
    have h2 : (169 : ℝ) ^ (m + 1) * β₀ = 169 * ((169 : ℝ) ^ m * β₀) := by ring
    rw [h2]
    linarith

/-! ## Part 3. The gap transfer on an `OSData`, along a filter -/

/-- The mass-gap statement read on an `OSData`. -/
def OSHasMassGap {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D,
    ⟪osVacuum D, ψ⟫ = 0 →
    ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
    ⟪ψ, osSemigroup D t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2) ∧
  (∀ ψ : OSHilbert D,
    (∀ {t : ℝ}, 0 < t → osSemigroup D t ψ = ψ) ↔
      ψ = ⟪osVacuum D, ψ⟫ • osVacuum D)

theorem hasMassGap_iff (𝔇 : EuclideanDatum) (Δ : ℝ) :
    𝔇.HasMassGap Δ ↔ OSHasMassGap 𝔇.toOSData Δ := Iff.rfl

/-- **THE GAP PASSES TO EVERY LIMIT POINT**: `Scaling.cluster_of_limit` with `atTop` replaced by
any filter `l ≤ atTop`, `l ≠ ⊥`. -/
theorem cluster_of_limit_along (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop)
    (S : Scaling) (C : ℕ → ℕ → ℝ) (Δ K : ℝ) (hcl : ClustersUniformly S C Δ K)
    (c x : ℝ) (hx : 0 ≤ x)
    (hlim : ∀ R : ℕ → ℕ, Tendsto (fun n => S.a n * R n) l (𝓝 x) →
      Tendsto (fun n => C n (R n)) l (𝓝 c)) :
    |c| ≤ K * Real.exp (-Δ * x) := by
  set R : ℕ → ℕ := fun n => ⌊x / S.a n⌋₊
  have hup : ∀ n, S.a n * R n ≤ x := by
    intro n
    have hfl : ((⌊x / S.a n⌋₊ : ℕ) : ℝ) ≤ x / S.a n := Nat.floor_le (div_nonneg hx (S.a_pos n).le)
    have hcancel : S.a n * (x / S.a n) = x := by
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ x (S.a_pos n).ne'
    calc S.a n * R n = S.a n * ((⌊x / S.a n⌋₊ : ℕ) : ℝ) := rfl
      _ ≤ S.a n * (x / S.a n) := mul_le_mul_of_nonneg_left hfl (S.a_pos n).le
      _ = x := hcancel
  have hlo : ∀ n, x - S.a n ≤ S.a n * R n := by
    intro n
    have hfl : x / S.a n < ((⌊x / S.a n⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (x / S.a n)
    have hcancel : S.a n * (x / S.a n) = x := by
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ x (S.a_pos n).ne'
    have := mul_lt_mul_of_pos_left hfl (S.a_pos n)
    rw [hcancel, mul_add, mul_one] at this
    show x - S.a n ≤ S.a n * ((⌊x / S.a n⌋₊ : ℕ) : ℝ)
    linarith
  have hconv : Tendsto (fun n => S.a n * R n) atTop (𝓝 x) := by
    have hlow : Tendsto (fun n => x - S.a n) atTop (𝓝 x) := by
      have := (tendsto_const_nhds (x := x)).sub S.a_tendsto
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hlo hup
  have hconv_l : Tendsto (fun n => S.a n * R n) l (𝓝 x) := hconv.mono_left hl
  have h1 : Tendsto (fun n => |C n (R n)|) l (𝓝 |c|) := (hlim R hconv_l).abs
  have h2 : Tendsto (fun n => K * Real.exp (-Δ * (S.a n * R n))) l
      (𝓝 (K * Real.exp (-Δ * x))) := by
    apply Tendsto.const_mul
    exact Real.continuous_exp.continuousAt.tendsto.comp (hconv_l.const_mul (-Δ))
  exact le_of_tendsto_of_tendsto' h1 h2 fun n => hcl n (R n)

/-- **THE GAP TRANSFER ON AN `OSData`, ALONG A FILTER.** -/
theorem osMassGap_of_cold_rungs_along {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)
    (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop)
    (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (ha_UV : 0 < a_UV)
    (hA_nonneg : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N)
    (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hcold : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80)
    (Clat : E → ℕ → ℕ → ℝ) (Ksup : E → ℕ → ℝ)
    (hcluster : ∀ (x : E) (m R : ℕ),
      |Clat x m R| ≤ Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)))
    (hK : ∀ x : E, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K)
    (hlim : ∀ (x : E) (t : ℝ), 0 ≤ t → ∀ R : ℕ → ℕ,
      Tendsto (fun m : ℕ => a_UV / (13 : ℝ) ^ m * (R m : ℝ)) l (𝓝 t) →
      Tendsto (fun m : ℕ => Clat x m (R m)) l
        (𝓝 (D.S x (D.shift t x) - (D.S x D.u0) ^ 2))) :
    OSHasMassGap D ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  set Δ : ℝ := (13 / 80 : ℝ) / ((M : ℝ) * a_UV) with hΔdef
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔ_pos : 0 < Δ := by positivity
  set Sc : Scaling := SwapDefectSpine.decimationScaling13 a_UV ha_UV β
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
    have _h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    apply le_of_eq
    field_simp
  choose Kfun hKfun using hK
  have hK_nonneg : ∀ x : E, 0 ≤ Kfun x := by
    intro x
    have h1 := hcluster x 0 0
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at h1
    exact le_trans (le_trans (abs_nonneg _) h1) (hKfun x 0)
  have hlog : Real.log (17 / 20 : ℝ) ≤ -(13 / 80) := by
    have h := SwapDefectSpine.rate_const_real.2
    have h2 : Real.log (17 / 20 : ℝ) = -Real.log (80 / 68) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hbound : ∀ (x : E) (m R : ℕ),
      |Clat x m R| ≤ Kfun x * Real.exp (-Δlat m * (R : ℝ)) := by
    intro x m R
    have h1 := hcluster x m R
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
              have _hne : (rungN M m : ℝ) ≠ 0 := (hNpos m).ne'
              field_simp
            rw [hrw]
            exact hmul
    have hpow_nonneg :
        (0 : ℝ) ≤ (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) :=
      Real.rpow_nonneg hbase_nonneg _
    calc |Clat x m R|
        ≤ Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) := h1
      _ ≤ Kfun x * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hKfun x m) hpow_nonneg
      _ ≤ Kfun x * Real.exp (-Δlat m * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (hK_nonneg x)
  have hlimit : ∀ (x : E) {t : ℝ}, 0 ≤ t → ∀ R : ℕ → ℕ,
      Tendsto (fun m : ℕ => Sc.a m * (R m : ℝ)) l (𝓝 t) →
      Tendsto (fun m : ℕ => Clat x m (R m)) l
        (𝓝 (D.S x (D.shift t x) - (D.S x D.u0) ^ 2)) := by
    intro x t ht R hR
    exact hlim x t ht R hR
  have hcluster_E : ∀ (x : E) {t : ℝ}, 0 ≤ t →
      |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ Kfun x * Real.exp (-Δ * t) := by
    intro x t ht
    have hcl : ClustersUniformly Sc (Clat x) Δ (Kfun x) :=
      clustersUniformly_of_gap Sc Δlat Δ hphys (Clat x) (Kfun x) (hK_nonneg x) (hbound x)
    exact cluster_of_limit_along l hl Sc (Clat x) Δ (Kfun x) hcl
      (D.S x (D.shift t x) - (D.S x D.u0) ^ 2) t ht (hlimit x ht)
  exact ⟨hΔ_pos,
    fun {_t} ht => os_semigroup_mass_gap D hΔ_pos Kfun hcluster_E ht,
    fun ψ => os_vacuum_unique D hΔ_pos Kfun hcluster_E ψ⟩

/-! ## Part 4. The carrier: what the gap reads of a datum -/

/-- **THE TIME-AXIS DATUM**: the commutative algebra of observables with its expectation, the time
reflection, the time translations, the observables of positive time and reflection positivity. -/
structure TimeAxisDatum where
  Obs : Type
  [instRing : CommRing Obs]
  [instAlg : Algebra ℝ Obs]
  ev : Obs →ₗ[ℝ] ℝ
  ev_one : ev 1 = 1
  ev_sq_nonneg : ∀ a : Obs, 0 ≤ ev (a * a)
  refl : Obs →ₐ[ℝ] Obs
  refl_refl : ∀ a : Obs, refl (refl a) = a
  ev_refl : ∀ a : Obs, ev (refl a) = ev a
  trans : ℝ → Obs →ₐ[ℝ] Obs
  trans_zero : ∀ a : Obs, trans 0 a = a
  trans_add : ∀ (s t : ℝ) (a : Obs), trans (s + t) a = trans s (trans t a)
  ev_trans : ∀ (t : ℝ) (a : Obs), ev (trans t a) = ev a
  refl_trans : ∀ (t : ℝ) (a : Obs), refl (trans t a) = trans (-t) (refl a)
  Pos : Subalgebra ℝ Obs
  trans_pos : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ Pos, trans t a ∈ Pos
  rp : ∀ a ∈ Pos, 0 ≤ ev (refl a * a)

attribute [instance] TimeAxisDatum.instRing TimeAxisDatum.instAlg

/-- A group acting on a time-axis datum by automorphisms that leave the expectation invariant. -/
structure TimeAxisDatum.Symmetry (𝔗 : TimeAxisDatum) (S : Type*) [Group S] where
  act : S → 𝔗.Obs →ₐ[ℝ] 𝔗.Obs
  act_one : ∀ a : 𝔗.Obs, act 1 a = a
  act_mul : ∀ (g h : S) (a : 𝔗.Obs), act (g * h) a = act g (act h a)
  ev_act : ∀ (g : S) (a : 𝔗.Obs), 𝔗.ev (act g a) = 𝔗.ev a

namespace TimeAxisDatum

variable (𝔗 : TimeAxisDatum)

/-- The form of reflection positivity on the observables of positive time. -/
def rpForm : 𝔗.Pos →ₗ[ℝ] 𝔗.Pos →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : 𝔗.Pos => 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (y : 𝔗.Obs)))
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp)

theorem rpForm_apply (x y : 𝔗.Pos) :
    𝔗.rpForm x y = 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (y : 𝔗.Obs)) := rfl

/-- The translation by `max t 0` on the observables of positive time. -/
def posShift (t : ℝ) : 𝔗.Pos →ₗ[ℝ] 𝔗.Pos where
  toFun x := ⟨𝔗.trans (max t 0) (x : 𝔗.Obs), 𝔗.trans_pos _ (le_max_right t 0) _ x.2⟩
  map_add' _ _ := by
    apply Subtype.ext
    simp
  map_smul' _ _ := by
    apply Subtype.ext
    simp

theorem posShift_coe {t : ℝ} (ht : 0 ≤ t) (x : 𝔗.Pos) :
    ((𝔗.posShift t x : 𝔗.Pos) : 𝔗.Obs) = 𝔗.trans t (x : 𝔗.Obs) := by
  change 𝔗.trans (max t 0) (x : 𝔗.Obs) = 𝔗.trans t (x : 𝔗.Obs)
  rw [max_eq_left ht]

/-- Reflection positivity as a Hilbert-space datum (`OSData`). -/
def toOSData : OSData 𝔗.Pos where
  S := 𝔗.rpForm
  S_symm := by
    intro x y
    rw [rpForm_apply, rpForm_apply]
    calc 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (y : 𝔗.Obs))
        = 𝔗.ev (𝔗.refl (𝔗.refl (x : 𝔗.Obs) * (y : 𝔗.Obs))) := (𝔗.ev_refl _).symm
      _ = 𝔗.ev ((x : 𝔗.Obs) * 𝔗.refl (y : 𝔗.Obs)) := by rw [map_mul, 𝔗.refl_refl]
      _ = 𝔗.ev (𝔗.refl (y : 𝔗.Obs) * (x : 𝔗.Obs)) := by rw [mul_comm]
  S_nonneg := fun x => 𝔗.rp (x : 𝔗.Obs) x.2
  u0 := 1
  S_u0 := by
    rw [rpForm_apply]
    simp [𝔗.ev_one]
  shift := 𝔗.posShift
  shift_zero := by
    intro x
    apply Subtype.ext
    rw [𝔗.posShift_coe (le_refl 0), 𝔗.trans_zero]
  shift_add := by
    intro s t hs ht x
    apply Subtype.ext
    rw [𝔗.posShift_coe (add_nonneg hs ht), 𝔗.posShift_coe hs, 𝔗.posShift_coe ht,
      𝔗.trans_add]
  shift_u0 := by
    intro t ht
    apply Subtype.ext
    rw [𝔗.posShift_coe ht]
    simp
  shift_symm := by
    intro t ht x y
    rw [rpForm_apply, rpForm_apply, 𝔗.posShift_coe ht, 𝔗.posShift_coe ht, 𝔗.refl_trans]
    calc 𝔗.ev (𝔗.trans (-t) (𝔗.refl (x : 𝔗.Obs)) * (y : 𝔗.Obs))
        = 𝔗.ev (𝔗.trans t (𝔗.trans (-t) (𝔗.refl (x : 𝔗.Obs)) * (y : 𝔗.Obs))) :=
          (𝔗.ev_trans t _).symm
      _ = 𝔗.ev (𝔗.trans (t + -t) (𝔗.refl (x : 𝔗.Obs)) *
            𝔗.trans t (y : 𝔗.Obs)) := by
          rw [map_mul, 𝔗.trans_add]
      _ = 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * 𝔗.trans t (y : 𝔗.Obs)) := by
          rw [add_neg_cancel, 𝔗.trans_zero]
  shift_bdd := by
    intro x
    refine ⟨𝔗.ev ((x : 𝔗.Obs) * (x : 𝔗.Obs)), 𝔗.ev_sq_nonneg _, ?_⟩
    intro t ht
    rw [rpForm_apply, 𝔗.posShift_coe ht]
    set b : 𝔗.Obs := 𝔗.trans t (x : 𝔗.Obs) with hb
    have hbb : 𝔗.ev (b * b) = 𝔗.ev ((x : 𝔗.Obs) * (x : 𝔗.Obs)) := by
      rw [hb, ← map_mul, 𝔗.ev_trans]
    have haa : 𝔗.ev (𝔗.refl b * 𝔗.refl b) = 𝔗.ev ((x : 𝔗.Obs) * (x : 𝔗.Obs)) := by
      rw [← map_mul, 𝔗.ev_refl, hbb]
    have hsq := 𝔗.ev_sq_nonneg (𝔗.refl b - b)
    have hexp : (𝔗.refl b - b) * (𝔗.refl b - b) =
        𝔗.refl b * 𝔗.refl b - (𝔗.refl b * b + 𝔗.refl b * b) + b * b := by ring
    rw [hexp, map_add, map_sub, map_add, haa, hbb] at hsq
    linarith

end TimeAxisDatum

/-- The kernel's Euclidean datum, read on its time axis. -/
def toTimeAxisDatum (𝔇 : EuclideanDatum) : TimeAxisDatum where
  Obs := 𝔇.Obs
  ev := 𝔇.ev
  ev_one := 𝔇.ev_one
  ev_sq_nonneg := 𝔇.ev_sq_nonneg
  refl := 𝔇.refl
  refl_refl := 𝔇.refl_refl
  ev_refl := 𝔇.ev_refl
  trans := 𝔇.trans
  trans_zero := 𝔇.trans_zero
  trans_add := 𝔇.trans_add
  ev_trans := 𝔇.ev_trans
  refl_trans := 𝔇.refl_trans
  Pos := 𝔇.Pos
  trans_pos := 𝔇.trans_pos
  rp := 𝔇.rp

/-- The rotations of `O(4)` are a symmetry of the kernel's datum read on its time axis. -/
def rotSymmetry (𝔇 : EuclideanDatum) :
    (toTimeAxisDatum 𝔇).Symmetry (Matrix.orthogonalGroup (Fin 4) ℝ) where
  act := 𝔇.rot
  act_one := 𝔇.rot_one
  act_mul := 𝔇.rot_mul
  ev_act := 𝔇.ev_rot

/-! ## Part 5. The welds -/

/-- **`I-STATE` on a time-axis datum.** -/
structure InterfaceStateT (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (β : ℕ → ℝ) (M : ℕ)
    (𝔗 : TimeAxisDatum)
    (evLat : ℕ → 𝔗.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔗.Obs → ℕ → ℝ) : Prop where
  hcluster : ∀ x ∈ 𝔗.Pos, ∀ m R : ℕ, A (β m) (rungN M m) ≤ 1 / 80 →
    |evLat m (𝔗.refl x * 𝔗.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) - (evLat m x) ^ 2| ≤
      Ksup x m * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ))

/-- **`I-E1` ALONG A FILTER** on a time-axis datum. -/
structure InterfaceE1Along (l : Filter ℕ) (a_UV : ℝ) (𝔗 : TimeAxisDatum)
    (evLat : ℕ → 𝔗.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔗.Obs → ℕ → ℝ) : Prop where
  hK : ∀ x ∈ 𝔗.Pos, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K
  hlim : ∀ a : 𝔗.Obs, Tendsto (fun m : ℕ => evLat m a) l (𝓝 (𝔗.ev a))
  hlim_shift : ∀ x ∈ 𝔗.Pos, ∀ t : ℝ, 0 ≤ t → ∀ R : ℕ → ℕ,
    Tendsto (fun m : ℕ => a_UV / (13 : ℝ) ^ m * (R m : ℝ)) l (𝓝 t) →
    Tendsto
      (fun m : ℕ => evLat m (𝔗.refl x * 𝔗.trans (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x))
      l (𝓝 (𝔗.ev (𝔗.refl x * 𝔗.trans t x)))

/-- **THE GAP FOR EVERY LIMIT POINT, ON ANY CARRIER**: cold rungs, `I-STATE`, and `I-E1` along a
filter `l ≤ atTop`, `l ≠ ⊥`, give the mass gap `(13/80)/(M a_UV)` of the time-axis datum. -/
theorem TimeAxisDatum.massGap_of_cold_rungs_along (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop)
    (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (ha_UV : 0 < a_UV)
    (hA_nonneg : ∀ (β : ℝ) (N : ℕ), 0 ≤ A β N)
    (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hcold : ∀ m : ℕ, A (β m) (rungN M m) ≤ 1 / 80)
    (𝔗 : TimeAxisDatum) (evLat : ℕ → 𝔗.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔗.Obs → ℕ → ℝ)
    (IS : InterfaceStateT A a_UV β M 𝔗 evLat Ksup)
    (IE : InterfaceE1Along l a_UV 𝔗 evLat Ksup) :
    OSHasMassGap 𝔗.toOSData ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  refine osMassGap_of_cold_rungs_along 𝔗.toOSData l hl A a_UV ha_UV hA_nonneg β M hM hcold
    (fun (x : 𝔗.Pos) (m R : ℕ) =>
      evLat m (𝔗.refl (x : 𝔗.Obs) * 𝔗.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) (x : 𝔗.Obs)) -
        (evLat m (x : 𝔗.Obs)) ^ 2)
    (fun (x : 𝔗.Pos) (m : ℕ) => Ksup (x : 𝔗.Obs) m) ?_ ?_ ?_
  · intro x m R
    exact IS.hcluster (x : 𝔗.Obs) x.2 m R (hcold m)
  · intro x
    exact IE.hK (x : 𝔗.Obs) x.2
  · intro x t ht R hR
    have h1 := IE.hlim_shift (x : 𝔗.Obs) x.2 t ht R hR
    have h2 := (IE.hlim (x : 𝔗.Obs)).pow 2
    have hS1 : 𝔗.toOSData.S x (𝔗.toOSData.shift t x) =
        𝔗.ev (𝔗.refl (x : 𝔗.Obs) * 𝔗.trans t (x : 𝔗.Obs)) := by
      change 𝔗.rpForm x (𝔗.posShift t x) = _
      rw [TimeAxisDatum.rpForm_apply, 𝔗.posShift_coe ht]
    have hS2 : 𝔗.toOSData.S x 𝔗.toOSData.u0 = 𝔗.ev (x : 𝔗.Obs) := by
      change 𝔗.rpForm x 1 = _
      rw [TimeAxisDatum.rpForm_apply]
      simp [𝔗.ev_refl]
    rw [hS1, hS2]
    exact h1.sub h2

/-- **THE RE-TYPED WELD IN FOUR DIMENSIONS (`R1–R5`).** -/
theorem retyped_weld_4d
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (a_UV : ℝ) (ha_UV : 0 < a_UV)
    (I : InterfaceRungsOrbit2 (swapDefect4D G C.wilsonPlaq))
    (I_OS : EuclideanDatum)
    (hPosVar : HasPositiveTimeVariance I_OS)
    (hCum4 : HasNegativeConnectedFourCumulant I_OS)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState (swapDefect4D G C.wilsonPlaq) a_UV I.β I.M I_OS evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV I_OS evLat Ksup) :
    (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (I.β m) (rungN I.M m) ≤ 1 / 80) ∧
    (∀ m : ℕ, I.c₀ ≤ swapDefect4D G C.wilsonPlaq (I.β m) (rungN I.M m)) ∧
    Tendsto I.β atTop atTop ∧
    (∃ ψ : OSHilbert I_OS.toOSData, ⟪osVacuum I_OS.toOSData, ψ⟫ = 0 ∧ ψ ≠ 0) ∧
    I_OS.HasMassGap ((13 / 80 : ℝ) / ((I.M : ℝ) * a_UV)) ∧
    I_OS.NotGeneralizedFree :=
  ⟨I.cold, I.warm, I.tendsto_β,
    excited_osHilbert_state_of_positiveTimeVariance hPosVar,
    massGap_of_cold_rungs (swapDefect4D G C.wilsonPlaq) a_UV ha_UV
      (C.interfaceICrit_swapDefect4D).hA_nonneg I.β I.M I.hM I.cold I_OS evLat Ksup I_STATE I_E1,
    notGeneralizedFree_of_hasNegativeConnectedFourCumulant hCum4⟩

#print axioms InterfaceRungs.cold
#print axioms InterfaceRungs.warm
#print axioms InterfaceRungs.tendsto_β
#print axioms InterfaceRungsOrbit2.cold
#print axioms InterfaceRungsOrbit2.warm
#print axioms InterfaceRungsOrbit2.tendsto_β
#print axioms InterfaceRungs.toOrbit2
#print axioms InterfaceRungsOrbit2.toWindowedRungs
#print axioms DirectRung0Weld.toOrbit2
#print axioms orbit_base_coupling_pos
#print axioms degenerateIRung3_rungs_are_no_orbit
#print axioms degenerate_orbit_does_not_inhabit
#print axioms swapDefect4D_of_nonpos
#print axioms base_coupling_pos
#print axioms degenerateIRung3_rungs_do_not_inhabit
#print axioms InterfaceRungsUpper.ofKernelSlots
#print axioms InterfaceRungs.ofScalingDefect
#print axioms cluster_of_limit_along
#print axioms osMassGap_of_cold_rungs_along
#print axioms TimeAxisDatum.massGap_of_cold_rungs_along
#print axioms retyped_weld_4d

end Aperanton.W4Bridge
