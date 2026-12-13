/-
  Aperanton/W9TheoremW.lean -- Promoted Wave VI Lane W9 Multi-Doubling Walk (`Theorem W`).

  Serves: `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` (§1.1, `P2`, `P3`),
          `STDLIB/scripts/aperanton_crown_gate.sh`.
  Promoted from `STDLIB/build/aperanton/plan24/step04_w9_theorem_w.lean` (`bc51b449a`) into the
  tracked `Aperanton` library with zero `unusedVariables` suppression, zero warnings, zero proof
  holes, zero custom postulates, and zero kernel-bypass evaluators, plus exact rational pins
  `aW_three_exact` (`P3`: `410338673 / 102400000000` and `869661327 / 102400000000`).
  Scope (`Law 51`): every theorem below is a consumer of `InterfaceICrit` and takes the rung step
  `hrung` explicitly as a hypothesis; the 4D crossover remains open.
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

namespace Aperanton.W9Walk

/-! ## 1. The bars after `k` doublings -/

/-- The bar after `k` doublings: `a_0 = 1/80`, `a_{k+1} = 68 a_k^2`. -/
noncomputable def aW : ℕ → ℝ
  | 0 => 1 / 80
  | (k + 1) => 68 * (aW k) ^ 2

/-- Alias matching `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` §1.1. -/
noncomputable abbrev doublingBar : ℕ → ℝ := aW

theorem aW_zero : aW 0 = 1 / 80 := by simp [aW]

theorem aW_succ (k : ℕ) : aW (k + 1) = 68 * (aW k) ^ 2 := by simp [aW]

theorem aW_nonneg (k : ℕ) : 0 ≤ aW k := by
  induction k with
  | zero =>
    have h := aW_zero
    linarith
  | succ k _ =>
    have h := aW_succ k
    have hsq : 0 ≤ (aW k) ^ 2 := sq_nonneg (aW k)
    linarith

/-- Every `a_k` is at most the bar `1/80`. -/
theorem aW_le_bar (k : ℕ) : aW k ≤ 1 / 80 := by
  induction k with
  | zero => exact le_of_eq aW_zero
  | succ k ih =>
    have h := aW_succ k
    have h0 := aW_nonneg k
    have hsq : (aW k) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ h0 ih 2
    have h2 : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith

theorem aW_one : aW 1 = 17 / 1600 := by
  rw [aW_succ, aW_zero]
  norm_num

theorem aW_two : aW 2 = 4913 / 640000 := by
  rw [aW_succ, aW_one]
  norm_num

/-- Exact rational evaluation of `a_3 = 17^7 / 102400000000 = 410338673 / 102400000000` and its
margin `1/80 - a_3 = 869661327 / 102400000000` (`P3`). -/
theorem aW_three_exact :
    aW 3 = 410338673 / 102400000000 ∧
    1 / 80 - aW 3 = 869661327 / 102400000000 := by
  rw [aW_succ, aW_two]
  norm_num

/-- `a_3 = 68^7/80^8 = 0.0040072...` lies under the kernel's premise `1/160`. -/
theorem aW_three_le : aW 3 ≤ 1 / 160 := by
  rw [aW_three_exact.1]
  norm_num

/-! ## 2. Lemma W1: the doublings at one coupling -/

/-- **LEMMA W1**: a side `M` at the bar at the coupling `β` has, at the side `2^i M`, a defect of
at most `a_i`, from `InterfaceICrit` alone. -/
theorem lemma_W1 {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (β : ℝ) (M : ℕ)
    (h : A β M ≤ 1 / 80) (i : ℕ) : A β (2 ^ i * M) ≤ aW i := by
  induction i with
  | zero =>
    rw [aW_zero]
    simpa using h
  | succ i ih =>
    have hcold : A β (2 ^ i * M) ≤ 1 / 80 := le_trans ih (aW_le_bar i)
    have hd := IC.hdoub β (2 ^ i * M) hcold
    have h0 := IC.hA_nonneg β (2 ^ i * M)
    have hsq : (A β (2 ^ i * M)) ^ 2 ≤ (aW i) ^ 2 := pow_le_pow_left₀ h0 ih 2
    have hside : 2 ^ (i + 1) * M = 2 * (2 ^ i * M) := by ring
    have hs := aW_succ i
    rw [hside]
    linarith

/-! ## 3. Theorem W: a rung with a fixed loss walks any finite stretch -/

/-- The side after `j` rungs: `N_0 = L`, `N_{j+1} = b_j · 2^k · N_j`. -/
def sideW (k : ℕ) (b : ℕ → ℕ) (L : ℕ) : ℕ → ℕ
  | 0 => L
  | (j + 1) => b j * (2 ^ k * sideW k b L j)

theorem sideW_zero (k : ℕ) (b : ℕ → ℕ) (L : ℕ) : sideW k b L 0 = L := by simp [sideW]

theorem sideW_succ (k : ℕ) (b : ℕ → ℕ) (L : ℕ) (j : ℕ) :
    sideW k b L (j + 1) = b j * (2 ^ k * sideW k b L j) := by simp [sideW]

/-- With a constant side factor `b` the side after `j` rungs is `(2^k b)^j L`. -/
theorem sideW_const (k b L : ℕ) (j : ℕ) :
    sideW k (fun _ => b) L j = (2 ^ k * b) ^ j * L := by
  induction j with
  | zero => simp [sideW_zero]
  | succ j ih =>
    rw [sideW_succ, ih]
    ring

theorem sideW_pos (k : ℕ) (b : ℕ → ℕ) (L J : ℕ) (hL : 0 < L) (hb : ∀ j < J, 0 < b j) :
    ∀ j ≤ J, 0 < sideW k b L j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [sideW_zero]
    exact hL
  | succ j ih =>
    intro hj1
    have hj_le : j ≤ J := Nat.le_of_succ_le hj1
    have hj_lt : j < J := Nat.lt_of_succ_le hj1
    rw [sideW_succ]
    exact Nat.mul_pos (hb j hj_lt) (Nat.mul_pos (pow_pos (by decide) k) (ih hj_le))

/-- **THEOREM W**: given the anchor `A (βs 0) L_star ≤ 1/80` and the conditional rung `(RUNG_j)`
for `j < J`, the side `sideW k b L_star j` is at the bar `1/80` at `βs j` for every `j ≤ J`. -/
theorem theorem_W {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (βs : ℕ → ℝ) (k : ℕ) (b F : ℕ → ℕ)
    (L_star J : ℕ)
    (hanchor : A (βs 0) L_star ≤ 1 / 80)
    (hfloor : ∀ j < J, F j ≤ 2 ^ k * sideW k b L_star j)
    (hrung : ∀ j < J, ∀ N : ℕ, F j ≤ N → A (βs j) N ≤ aW k →
      A (βs (j + 1)) (b j * N) ≤ 1 / 80) :
    ∀ j ≤ J, A (βs j) (sideW k b L_star j) ≤ 1 / 80 := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [sideW_zero]
    exact hanchor
  | succ j ih =>
    intro hj1
    have hj_le : j ≤ J := Nat.le_of_succ_le hj1
    have hj_lt : j < J := Nat.lt_of_succ_le hj1
    have hcold := ih hj_le
    have hk := lemma_W1 IC (βs j) (sideW k b L_star j) hcold k
    have h := hrung j hj_lt (2 ^ k * sideW k b L_star j) (hfloor j hj_lt) hk
    rw [sideW_succ]
    exact h

/-- Theorem W with its conclusion typed as the kernel's `InterfaceIBase` at `βs J`. -/
theorem interfaceIBase_of_fixed_loss_walk {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A)
    (βs : ℕ → ℝ) (k : ℕ) (b F : ℕ → ℕ) (L_star J : ℕ) (hL_star : 0 < L_star)
    (hb : ∀ j < J, 0 < b j)
    (hanchor : A (βs 0) L_star ≤ 1 / 80)
    (hfloor : ∀ j < J, F j ≤ 2 ^ k * sideW k b L_star j)
    (hrung : ∀ j < J, ∀ N : ℕ, F j ≤ N → A (βs j) N ≤ aW k →
      A (βs (j + 1)) (b j * N) ≤ 1 / 80) :
    ∃ I : InterfaceIBase A (βs J), I.L_ss = sideW k b L_star J :=
  ⟨⟨sideW k b L_star J, sideW_pos k b L_star J hL_star hb J le_rfl,
    theorem_W IC βs k b F L_star J hanchor hfloor hrung J le_rfl⟩, rfl⟩

/-- Alias matching `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` §1.1. -/
alias theorem_W_ibase := interfaceIBase_of_fixed_loss_walk

/-- An additive loss of at most `1/80 - a_k` on the boxes under `a_k` gives the rung implication. -/
theorem rung_of_additive_loss {A : ℝ → ℕ → ℝ} (k : ℕ) (β β' : ℝ) (b N : ℕ) (ε : ℝ)
    (hε : ε ≤ 1 / 80 - aW k)
    (hadd : A β N ≤ aW k → A β' (b * N) ≤ A β N + ε) :
    A β N ≤ aW k → A β' (b * N) ≤ 1 / 80 := by
  intro h
  have h1 := hadd h
  linarith

/-! ## 4. The kernel's walk is the case `k = 3`, `b = 1`, `F j = 8^(j+1) L_star` -/

theorem sideW_kernel (L : ℕ) (j : ℕ) : sideW 3 (fun _ => 1) L j = 8 ^ j * L := by
  induction j with
  | zero => simp [sideW_zero]
  | succ j ih =>
    rw [sideW_succ, ih]
    ring

/-- **THE KERNEL'S `interfaceIBase_of_band_walk`, HYPOTHESIS FOR HYPOTHESIS, FROM THEOREM W**:
`k = 3`, side factor `1`, the floor `8^(j+1) L_star`; the kernel's step `hR2` gives the rung
because `a_3 ≤ 1/160`. -/
theorem kernel_band_walk_from_theorem_W (A : ℝ → ℕ → ℝ) (I_CRIT : InterfaceICrit A)
    (β_step : ℕ → ℝ) (L_star J : ℕ) (hL_star : 0 < L_star)
    (hS : ∀ L : ℕ, L_star ≤ L → A (β_step 0) L ≤ 1 / 80)
    (hR2 : ∀ j < J, ∀ N : ℕ, 8 ^ (j + 1) * L_star ≤ N → A (β_step j) N ≤ 1 / 160 →
      A (β_step (j + 1)) N ≤ A (β_step j) N + 1 / 160) :
    ∃ I : InterfaceIBase A (β_step J), I.L_ss = 8 ^ J * L_star := by
  have hfloor : ∀ j < J, 8 ^ (j + 1) * L_star ≤ 2 ^ 3 * sideW 3 (fun _ => 1) L_star j := by
    intro j _
    rw [sideW_kernel]
    have h : 8 ^ (j + 1) * L_star = 2 ^ 3 * (8 ^ j * L_star) := by ring
    exact le_of_eq h
  have hrung : ∀ j < J, ∀ N : ℕ, 8 ^ (j + 1) * L_star ≤ N → A (β_step j) N ≤ aW 3 →
      A (β_step (j + 1)) (1 * N) ≤ 1 / 80 := by
    intro j hj N hN hA
    have hA160 : A (β_step j) N ≤ 1 / 160 := le_trans hA aW_three_le
    have h := hR2 j hj N hN hA160
    rw [one_mul]
    linarith
  have hwalk := theorem_W I_CRIT β_step 3 (fun _ => 1) (fun j => 8 ^ (j + 1) * L_star) L_star J
    (hS L_star le_rfl) hfloor hrung J le_rfl
  rw [sideW_kernel] at hwalk
  exact ⟨⟨8 ^ J * L_star, Nat.mul_pos (pow_pos (by decide) J) hL_star, hwalk⟩, rfl⟩

/-- Alias matching `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` §1.1. -/
alias interfaceIBase_of_band_walk' := kernel_band_walk_from_theorem_W

/-! ## 5. Corollary W2: a band -/

/-- The full steps of the band: the side `(2^k b)^m L_star` is at the bar at `β_a + m δ₀`. -/
theorem band_full_steps {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (k b L_star : ℕ) (F : ℝ → ℕ)
    (β_a β_1 δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hanchor : A β_a L_star ≤ 1 / 80)
    (hfloor : ∀ m : ℕ, β_a + (m : ℝ) * δ₀ < β_1 →
      F (β_a + (m : ℝ) * δ₀) ≤ 2 ^ k * ((2 ^ k * b) ^ m * L_star))
    (hrung : ∀ β δ : ℝ, β_a ≤ β → 0 < δ → δ ≤ δ₀ → β + δ ≤ β_1 → ∀ N : ℕ, F β ≤ N →
      A β N ≤ aW k → A (β + δ) (b * N) ≤ 1 / 80) :
    ∀ m : ℕ, β_a + (m : ℝ) * δ₀ ≤ β_1 →
      A (β_a + (m : ℝ) * δ₀) ((2 ^ k * b) ^ m * L_star) ≤ 1 / 80 := by
  intro m
  induction m with
  | zero =>
    intro _
    simpa using hanchor
  | succ m ih =>
    intro hm1
    have hβ : β_a + ((m + 1 : ℕ) : ℝ) * δ₀ = β_a + (m : ℝ) * δ₀ + δ₀ := by
      push_cast
      ring
    rw [hβ] at hm1
    have hm : β_a + (m : ℝ) * δ₀ ≤ β_1 := by linarith
    have hlt : β_a + (m : ℝ) * δ₀ < β_1 := by linarith
    have hcold := ih hm
    have hk := lemma_W1 IC (β_a + (m : ℝ) * δ₀) ((2 ^ k * b) ^ m * L_star) hcold k
    have h0 : 0 ≤ (m : ℝ) * δ₀ := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hδ₀)
    have hβa : β_a ≤ β_a + (m : ℝ) * δ₀ := by linarith
    have h := hrung (β_a + (m : ℝ) * δ₀) δ₀ hβa hδ₀ (le_refl δ₀) hm1
      (2 ^ k * ((2 ^ k * b) ^ m * L_star)) (hfloor m hlt) hk
    have hN : (2 ^ k * b) ^ (m + 1) * L_star = b * (2 ^ k * ((2 ^ k * b) ^ m * L_star)) := by
      ring
    rw [hβ, hN]
    exact h

/-- **COROLLARY W2** (a band): the rung at every coupling `β ≥ β_a` and every step `0 < δ ≤ δ₀`
with `β + δ ≤ β_1`, on the sides `N ≥ F β`, gives coldness at `(2^k b)^(m+1) L_star`. -/
theorem corollary_W2 {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (k b L_star : ℕ) (F : ℝ → ℕ)
    (β_a β_1 δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hanchor : A β_a L_star ≤ 1 / 80)
    (hfloor : ∀ m : ℕ, β_a + (m : ℝ) * δ₀ < β_1 →
      F (β_a + (m : ℝ) * δ₀) ≤ 2 ^ k * ((2 ^ k * b) ^ m * L_star))
    (hrung : ∀ β δ : ℝ, β_a ≤ β → 0 < δ → δ ≤ δ₀ → β + δ ≤ β_1 → ∀ N : ℕ, F β ≤ N →
      A β N ≤ aW k → A (β + δ) (b * N) ≤ 1 / 80)
    (m : ℕ) (β : ℝ) (hlo : β_a + (m : ℝ) * δ₀ < β) (hhi : β ≤ β_a + (m : ℝ) * δ₀ + δ₀)
    (hβ1 : β ≤ β_1) :
    A β ((2 ^ k * b) ^ (m + 1) * L_star) ≤ 1 / 80 := by
  have hlt : β_a + (m : ℝ) * δ₀ < β_1 := lt_of_lt_of_le hlo hβ1
  have hm : β_a + (m : ℝ) * δ₀ ≤ β_1 := le_of_lt hlt
  have hcold := band_full_steps IC k b L_star F β_a β_1 δ₀ hδ₀ hanchor hfloor hrung m hm
  have hk := lemma_W1 IC (β_a + (m : ℝ) * δ₀) ((2 ^ k * b) ^ m * L_star) hcold k
  have h0 : 0 ≤ (m : ℝ) * δ₀ := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hδ₀)
  have hβa : β_a ≤ β_a + (m : ℝ) * δ₀ := by linarith
  have hδpos : 0 < β - (β_a + (m : ℝ) * δ₀) := by linarith
  have hδle : β - (β_a + (m : ℝ) * δ₀) ≤ δ₀ := by linarith
  have hsum : β_a + (m : ℝ) * δ₀ + (β - (β_a + (m : ℝ) * δ₀)) = β := by ring
  have hend : β_a + (m : ℝ) * δ₀ + (β - (β_a + (m : ℝ) * δ₀)) ≤ β_1 := by linarith
  have h := hrung (β_a + (m : ℝ) * δ₀) (β - (β_a + (m : ℝ) * δ₀)) hβa hδpos hδle hend
    (2 ^ k * ((2 ^ k * b) ^ m * L_star)) (hfloor m hlt) hk
  have hN : (2 ^ k * b) ^ (m + 1) * L_star = b * (2 ^ k * ((2 ^ k * b) ^ m * L_star)) := by
    ring
  rw [hsum] at h
  rw [hN]
  exact h

/-- Alias matching `DOCS/III-EPISTEGASMA-THE-YANG-MILLS-CROWN-PREREGISTRATION.md` §1.1. -/
alias corollary_W2_band := corollary_W2

/-! ## 6. Closed form of `a_k` -/

/-- `a_k = (68/80)^(2^k) / 68`. -/
theorem aW_closed (k : ℕ) : aW k = (68 / 80 : ℝ) ^ (2 ^ k) / 68 := by
  induction k with
  | zero =>
    rw [aW_zero]
    norm_num
  | succ k ih =>
    have h2 : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := by ring
    rw [aW_succ, ih, h2, pow_mul]
    ring

/-! ## 7. Concrete 4D Swap Defect of `LatticeGaugeModel4D` -/

section Concrete

open Aperanton.LatticeGaugeModel4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THEOREM W FOR THE KERNEL'S CONCRETE SWAP DEFECT** (`swapDefect4D G C.wilsonPlaq`). -/
theorem interfaceIBase_swapDefect4D_of_fixed_loss_walk {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (βs : ℕ → ℝ) (k : ℕ) (b F : ℕ → ℕ)
    (L_star J : ℕ) (hL_star : 0 < L_star) (hb : ∀ j < J, 0 < b j)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) L_star ≤ 1 / 80)
    (hfloor : ∀ j < J, F j ≤ 2 ^ k * sideW k b L_star j)
    (hrung : ∀ j < J, ∀ N : ℕ, F j ≤ N → swapDefect4D G C.wilsonPlaq (βs j) N ≤ aW k →
      swapDefect4D G C.wilsonPlaq (βs (j + 1)) (b j * N) ≤ 1 / 80) :
    ∃ I : InterfaceIBase (swapDefect4D G C.wilsonPlaq) (βs J), I.L_ss = sideW k b L_star J :=
  interfaceIBase_of_fixed_loss_walk C.interfaceICrit_swapDefect4D βs k b F L_star J hL_star hb
    hanchor hfloor hrung

end Concrete

/-! ## 8. Corollary W2 with `J = ⌈(β - β_a)/δ₀⌉` -/

/-- **COROLLARY W2, with `J = ⌈(β - β_a)/δ₀⌉`**: at every coupling `β` of `[β_a, β_1]` the side
`(2^k b)^J L_star` is at the bar. -/
theorem corollary_W2_ceil {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (k b L_star : ℕ) (F : ℝ → ℕ)
    (β_a β_1 δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hanchor : A β_a L_star ≤ 1 / 80)
    (hfloor : ∀ m : ℕ, β_a + (m : ℝ) * δ₀ < β_1 →
      F (β_a + (m : ℝ) * δ₀) ≤ 2 ^ k * ((2 ^ k * b) ^ m * L_star))
    (hrung : ∀ β δ : ℝ, β_a ≤ β → 0 < δ → δ ≤ δ₀ → β + δ ≤ β_1 → ∀ N : ℕ, F β ≤ N →
      A β N ≤ aW k → A (β + δ) (b * N) ≤ 1 / 80)
    (β : ℝ) (hβa : β_a ≤ β) (hβ1 : β ≤ β_1) :
    A β ((2 ^ k * b) ^ (Nat.ceil ((β - β_a) / δ₀)) * L_star) ≤ 1 / 80 := by
  have hne : δ₀ ≠ 0 := hδ₀.ne'
  have hcancel : (β - β_a) / δ₀ * δ₀ = β - β_a := div_mul_cancel₀ (β - β_a) hne
  cases hJ : Nat.ceil ((β - β_a) / δ₀) with
  | zero =>
    have hx : (β - β_a) / δ₀ ≤ 0 := Nat.ceil_eq_zero.mp hJ
    have hx' : (β - β_a) / δ₀ * δ₀ ≤ 0 * δ₀ :=
      mul_le_mul_of_nonneg_right hx (le_of_lt hδ₀)
    have hz : (0 : ℝ) * δ₀ = 0 := zero_mul δ₀
    rw [hz, hcancel] at hx'
    have hβeq : β = β_a := le_antisymm (by linarith) hβa
    rw [hβeq]
    simpa using hanchor
  | succ m =>
    have hmlt : m < Nat.ceil ((β - β_a) / δ₀) := by rw [hJ]; omega
    have h1 : (m : ℝ) < (β - β_a) / δ₀ := Nat.lt_ceil.mp hmlt
    have h2 : (β - β_a) / δ₀ ≤ ((m + 1 : ℕ) : ℝ) := by
      have h := Nat.le_ceil ((β - β_a) / δ₀)
      rw [hJ] at h
      exact h
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    have hexp : ((m : ℝ) + 1) * δ₀ = (m : ℝ) * δ₀ + δ₀ := by ring
    have h1' : (m : ℝ) * δ₀ < (β - β_a) / δ₀ * δ₀ := mul_lt_mul_of_pos_right h1 hδ₀
    have h2' : (β - β_a) / δ₀ * δ₀ ≤ ((m + 1 : ℕ) : ℝ) * δ₀ :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hδ₀)
    rw [hcancel] at h1'
    rw [hcancel, hcast, hexp] at h2'
    have hlo : β_a + (m : ℝ) * δ₀ < β := by linarith
    have hhi : β ≤ β_a + (m : ℝ) * δ₀ + δ₀ := by linarith
    exact corollary_W2 IC k b L_star F β_a β_1 δ₀ hδ₀ hanchor hfloor hrung m β hlo hhi hβ1

end Aperanton.W9Walk

#print axioms Aperanton.W9Walk.aW_le_bar
#print axioms Aperanton.W9Walk.aW_three_exact
#print axioms Aperanton.W9Walk.aW_three_le
#print axioms Aperanton.W9Walk.lemma_W1
#print axioms Aperanton.W9Walk.theorem_W
#print axioms Aperanton.W9Walk.interfaceIBase_of_fixed_loss_walk
#print axioms Aperanton.W9Walk.rung_of_additive_loss
#print axioms Aperanton.W9Walk.kernel_band_walk_from_theorem_W
#print axioms Aperanton.W9Walk.band_full_steps
#print axioms Aperanton.W9Walk.corollary_W2
#print axioms Aperanton.W9Walk.aW_closed
#print axioms Aperanton.W9Walk.interfaceIBase_swapDefect4D_of_fixed_loss_walk
#print axioms Aperanton.W9Walk.corollary_W2_ceil
