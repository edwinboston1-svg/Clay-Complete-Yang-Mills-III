/-
  Aperanton/OffDiagWordGrowth4D.lean -- THE GROWTH OF THE VECTORS OF THE CHAINS OF THE DATUM
  (row G11 of the page's section 50, in the form staked in 50.13).

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 50.6 (row G11)
  and 50.13 (staked alone, `fc796c77bf`, before any line of this file).

  The statement.  For a family `S` with the laws of a limit (`OffDiagLimitLaws C₀ S`, `1 ≤ C₀`),
  `μ > 0`, and every `μ`-good chain `P`:

      ‖chainVec P‖ ≤ (1 + (2μ)⁻¹)² · ∏_k (4 C₀ (1 + (2μ)⁻¹)⁴ ‖P.f k‖_{L¹}) · ((P.r)!)²,

  `chainVec P` the vector of `P` in the complexified space of the datum of `S`
  (`norm_chainVec_le`).  At the chain of a word of `m + 1` letters of margin at least `μ`, at all
  gaps: `norm_chainVec_wordChain_le`, the bound of row G11.

   `l1n f`: the `L¹` norm of a one-point function; the time translations and the time reflection
      do not move it (`l1n_shiftFn`, `l1n_reflFn`).
   `MuGood μ P`: the chain `P` has slabs `[lo_k, hi_k]` with `μ ≤ lo_k` and `2μ ≤ lo_j − hi_i`
      for `i < j`.  The vacuum is (`muGood_vac`); a shift keeps it (`muGood_shiftT`); a letter of
      margin at least `μ` before a `μ`-good chain is `μ`-good (`muGood_pre`); the chain of a word
      is (`muGood_wordChain`).
   `pair_shell_of_muGood`: the reflected product of two `μ`-good chains is supported in the shell
      at the separation `2μ`.
   `integral_norm_pair`: the `L¹` norm of the reflected product of two chains is the product of
      the `L¹` norms of their functions.
   `chainVec`, with `inner_chainVec` (the inner product of two vectors is `kern`) and
      `norm_sq_chainVec` (the square of the norm is `Re pairVal S P P`).
   `chainWt A P = ∏_k (A · ‖P.f k‖_{L¹})`, with its values at the vacuum, at a letter before a
      chain, at a shift and at the chain of a word.

  The slabs of `PChain.toChain` are chosen witnesses and nothing is proved about them: the
  predicate `MuGood` carries its own slabs, and the factors of the reflected product depend on the
  functions of the chains alone.

  NOT proved here: W0 and W1, for any family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeGapWall4D
import Aperanton.OffDiagCompactnessBall4D
import Aperanton.OSSeparable4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagTimeGap

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime

noncomputable section

/-! ## The `L¹` norm of a one-point function -/

/-- The `L¹` norm of a one-point test function. -/
def l1n (f : SchwartzMap Spacetime4 ℂ) : ℝ := ∫ v : Spacetime4, ‖f v‖

lemma l1n_nonneg (f : SchwartzMap Spacetime4 ℂ) : 0 ≤ l1n f :=
  integral_nonneg fun v ↦ norm_nonneg _

/-- A translation in time does not move the `L¹` norm. -/
lemma l1n_shiftFn (t : ℝ) (f : SchwartzMap Spacetime4 ℂ) : l1n (shiftFn t f) = l1n f := by
  unfold l1n
  exact integral_sub_right_eq_self (fun v : Spacetime4 ↦ ‖f v‖) (timeVec t)

/-- The time reflection does not move the `L¹` norm. -/
lemma l1n_reflFn (f : SchwartzMap Spacetime4 ℂ) : l1n (reflFn f) = l1n f := by
  unfold l1n
  exact MeasurePreserving.integral_comp' (f := timeReflEquiv4.toHomeomorph.toMeasurableEquiv)
    measurePreserving_timeRefl (fun v : Spacetime4 ↦ ‖f v‖)

/-! ## The slabs of a letter before a chain, with explicit witnesses -/

/-- A real number before a family of real numbers. -/
def consR {n : ℕ} (x : ℝ) (p : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cases x p

lemma consR_zero {n : ℕ} (x : ℝ) (p : Fin n → ℝ) : consR x p 0 = x := by
  unfold consR
  exact Fin.cases_zero

lemma consR_succ {n : ℕ} (x : ℝ) (p : Fin n → ℝ) (k : Fin n) : consR x p k.succ = p k := by
  unfold consR
  exact Fin.cases_succ k

/-- The bounds of a letter before a chain, from any bounds of the chain: the slab of the letter,
then the slabs of the chain moved by the length of the letter. -/
lemma preFn_slabBounds (L : Letter) (Q : PChain) {lo hi : Fin Q.r → ℝ} {R : ℝ}
    (hb : SlabBounds Q.f lo hi R) :
    SlabBounds (preFn L Q) (consR L.a fun k ↦ lo k + L.c) (consR L.b fun k ↦ hi k + L.c)
      (max L.R (R + |L.c|)) := by
  obtain ⟨hR, hreal, hbdd, hslab, hpos, hlh, hord⟩ := hb
  have hc := L.c_pos
  have hmaxpos : 0 < max L.R (R + |L.c|) := lt_max_of_lt_left L.hR
  have hle1 : L.R ^ 2 ≤ (max L.R (R + |L.c|)) ^ 2 :=
    pow_le_pow_left₀ L.hR.le (le_max_left _ _) 2
  have hle2 : (R + |L.c|) ^ 2 ≤ (max L.R (R + |L.c|)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hR.le (abs_nonneg _)) (le_max_right _ _) 2
  refine ⟨hmaxpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [preFn_zero]
      exact L.hreal v
    · rw [preFn_succ]
      exact hreal j (v - timeVec L.c)
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · intro v hv
      rw [preFn_zero] at hv
      exact (L.hbdd v hv).trans hle1
    · intro v hv
      rw [preFn_succ] at hv
      exact (shiftFn_bdd hR (hbdd j) L.c v hv).trans hle2
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · intro v hv
      rw [preFn_zero] at hv
      rw [consR_zero, consR_zero]
      exact L.hslab v hv
    · intro v hv
      rw [preFn_succ] at hv
      rw [consR_succ, consR_succ]
      have hs := hslab j (v - timeVec L.c) hv
      have e0 : (v - timeVec L.c) 0 = v 0 - L.c := by simp [timeVec]
      rw [e0] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [consR_zero]
      exact L.ha
    · rw [consR_succ]
      have := hpos j
      linarith
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [consR_zero, consR_zero]
      exact L.hab
    · rw [consR_succ, consR_succ]
      have := hlh j
      linarith
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro h
        exact (lt_irrefl _ h).elim
      · intro _
        rw [consR_zero, consR_succ]
        have := hpos j'
        linarith [L.hbc]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro h
        exact (Fin.not_lt_zero _ h).elim
      · intro h
        rw [consR_succ, consR_succ]
        have := hord i' j' (Fin.succ_lt_succ_iff.mp h)
        linarith

/-! ## The `μ`-good chains -/

/-- **A `μ`-GOOD CHAIN**: slabs `[lo_k, hi_k]` with `μ ≤ lo_k` and `2μ ≤ lo_j − hi_i` for
`i < j`. -/
def MuGood (μ : ℝ) (P : PChain) : Prop :=
  ∃ (lo hi : Fin P.r → ℝ) (R : ℝ), SlabBounds P.f lo hi R ∧ (∀ k, μ ≤ lo k) ∧
    ∀ i j : Fin P.r, i < j → 2 * μ ≤ lo j - hi i

/-- The vacuum is `μ`-good. -/
theorem muGood_vac (μ : ℝ) : MuGood μ vac :=
  ⟨Fin.elim0, Fin.elim0, 1, ⟨one_pos, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
    fun k ↦ k.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0⟩, fun k ↦ k.elim0, fun i ↦ i.elim0⟩

/-- A shift in time keeps a chain `μ`-good. -/
theorem muGood_shiftT {μ : ℝ} (t : ℝ) {P : PChain} (h : MuGood μ P) : MuGood μ (shiftT t P) := by
  by_cases ht : 0 ≤ t
  · rw [shiftT_of_nonneg ht]
    obtain ⟨lo, hi, R, hb, hlo, hsep⟩ := h
    obtain ⟨hR, hreal, hbdd, hslab, hpos, hlh, hord⟩ := hb
    have hRt : 0 < R + |t| := by positivity
    refine ⟨fun k ↦ lo k + t, fun k ↦ hi k + t, R + |t|, ⟨hRt, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k v
      exact hreal k (v - timeVec t)
    · intro k
      exact shiftFn_bdd hR (hbdd k) t
    · intro k v hv
      have hs := hslab k (v - timeVec t) hv
      have e0 : (v - timeVec t) 0 = v 0 - t := by simp [timeVec]
      rw [e0] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro k
      have := hpos k
      linarith
    · intro k
      have := hlh k
      linarith
    · intro i j hij
      have := hord i j hij
      linarith
    · intro k
      have := hlo k
      linarith
    · intro i j hij
      have := hsep i j hij
      linarith
  · have e : shiftT t P = P := by simp [shiftT, ht]
    rw [e]
    exact h

/-- A letter of margin at least `μ` before a `μ`-good chain is a `μ`-good chain. -/
theorem muGood_pre {μ : ℝ} (L : Letter) (hL : μ ≤ L.margin) {Q : PChain} (h : MuGood μ Q) :
    MuGood μ (pre L Q) := by
  obtain ⟨lo, hi, R, hb, hlo, hsep⟩ := h
  have hc := L.c_pos
  have hma : μ ≤ L.a := hL.trans (min_le_left _ _)
  have hmc : μ ≤ L.c - L.b := hL.trans (min_le_right _ _)
  refine ⟨consR L.a fun k ↦ lo k + L.c, consR L.b fun k ↦ hi k + L.c, max L.R (R + |L.c|),
    preFn_slabBounds L Q hb, ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [consR_zero]
      exact hma
    · rw [consR_succ]
      have := hlo j
      linarith
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro h
        exact (lt_irrefl _ h).elim
      · intro _
        rw [consR_zero, consR_succ]
        have := hlo j'
        linarith
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro h
        exact (Fin.not_lt_zero _ h).elim
      · intro h
        rw [consR_succ, consR_succ]
        have := hsep i' j' (Fin.succ_lt_succ_iff.mp h)
        linarith

/-- The chain of a word of letters of margin at least `μ` is `μ`-good, at all gaps. -/
theorem muGood_wordChain {μ : ℝ} : ∀ (m : ℕ) (L : Fin (m + 1) → Letter) (t : Fin m → ℝ),
    (∀ j, μ ≤ (L j).margin) → MuGood μ (wordChain m L t)
  | 0, L, _, hL => muGood_pre (L 0) (hL 0) (muGood_vac μ)
  | m + 1, L, t, hL =>
    muGood_pre (L 0) (hL 0)
      (muGood_shiftT (t 0) (muGood_wordChain m (Fin.tail L) (Fin.tail t) fun j ↦ hL j.succ))

/-! ## The shell of the reflected product of two `μ`-good chains -/

/-- **THE REFLECTED PRODUCT OF TWO `μ`-GOOD CHAINS IS SUPPORTED IN THE SHELL AT THE SEPARATION
`2μ`.** -/
theorem pair_shell_of_muGood {μ : ℝ} (hμ : 0 < μ) {P Q : PChain} (hP : MuGood μ P)
    (hQ : MuGood μ Q) (x : SpacetimeN (P.r + Q.r))
    (hx : (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x ≠ 0) :
    x ∈ offDiagShell4D (P.r + Q.r) (2 * μ) := by
  obtain ⟨loP, hiP, RP, hbP, hloP, hsepP⟩ := hP
  obtain ⟨loQ, hiQ, RQ, hbQ, hloQ, hsepQ⟩ := hQ
  have hslabP := hbP.2.2.2.1
  have hslabQ := hbQ.2.2.2.1
  have hfac : ∀ l : Fin (P.r + Q.r), osPairFactors P.toChain Q.toChain l (x l) ≠ 0 := by
    intro l h0
    apply hx
    refine (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain x).trans ?_
    exact Finset.prod_eq_zero (Finset.mem_univ l) h0
  -- the times of the reflected slots
  have hLt : ∀ i : Fin P.r, loP (Fin.rev i) ≤ -(x (Fin.castAdd Q.r i) 0) ∧
      -(x (Fin.castAdd Q.r i) 0) ≤ hiP (Fin.rev i) := by
    intro i
    have h' : P.f (Fin.rev i) (timeReflEquiv4 (x (Fin.castAdd Q.r i))) ≠ 0 := fun h0 ↦
      hfac (Fin.castAdd Q.r i)
        ((DFunLike.congr_fun (osPairFactors_left P.toChain Q.toChain i)
          (x (Fin.castAdd Q.r i))).trans h0)
    have hs := hslabP (Fin.rev i) _ h'
    have e0 : (timeReflEquiv4 (x (Fin.castAdd Q.r i))) 0 = -(x (Fin.castAdd Q.r i) 0) := by
      simp [timeRefl_apply]
    rw [e0] at hs
    exact hs
  -- the times of the slots
  have hRt : ∀ j : Fin Q.r, loQ j ≤ x (Fin.natAdd P.r j) 0 ∧ x (Fin.natAdd P.r j) 0 ≤ hiQ j := by
    intro j
    have h' : Q.f j (x (Fin.natAdd P.r j)) ≠ 0 := fun h0 ↦
      hfac (Fin.natAdd P.r j)
        ((DFunLike.congr_fun (osPairFactors_right P.toChain Q.toChain j)
          (x (Fin.natAdd P.r j))).trans h0)
    exact hslabQ j _ h'
  have hgap : ∀ l₁ l₂ : Fin (P.r + Q.r), l₁ < l₂ → 2 * μ ≤ x l₂ 0 - x l₁ 0 := by
    intro l₁ l₂
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) l₁
    · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ _ ↦ ?_) l₂
      · have hi : i₁ < i₂ := Fin.lt_def.mpr (Fin.lt_def.mp hlt)
        have hrev : Fin.rev i₂ < Fin.rev i₁ := Fin.rev_lt_rev.mpr hi
        have h1 := hsepP (Fin.rev i₂) (Fin.rev i₁) hrev
        linarith [(hLt i₁).1, (hLt i₂).2]
      · linarith [(hLt i₁).1, (hRt j₂).1, hloP (Fin.rev i₁), hloQ j₂]
    · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ hlt ↦ ?_) l₂
      · exfalso
        have h1 : (Fin.castAdd Q.r i₂ : Fin (P.r + Q.r)).1 < P.r := i₂.2
        have h2 : P.r ≤ (Fin.natAdd P.r j₁ : Fin (P.r + Q.r)).1 := Nat.le_add_right P.r j₁.1
        exact absurd (Fin.lt_def.mp hlt) (by omega)
      · have hj : j₁ < j₂ := Fin.lt_def.mpr (by
          have h := Fin.lt_def.mp hlt
          simp only [Fin.val_natAdd] at h
          omega)
        have h1 := hsepQ j₁ j₂ hj
        linarith [(hRt j₁).2, (hRt j₂).1]
  have hpos : 0 ≤ 2 * μ := by linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hgap i j hlt
    have hsq : (2 * μ) ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by
      nlinarith [mul_self_le_mul_self hpos h]
    exact hsq.trans (Finset.single_le_sum (f := fun ν : Fin 4 ↦ (x i ν - x j ν) ^ 2)
      (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  · have h := hgap j i hgt
    have hsq : (2 * μ) ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by
      nlinarith [mul_self_le_mul_self hpos h]
    exact hsq.trans (Finset.single_le_sum (f := fun ν : Fin 4 ↦ (x i ν - x j ν) ^ 2)
      (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ 0))

/-! ## The `L¹` norm of the reflected product -/

/-- The product of the `L¹` norms of the functions of a chain. -/
def chainL1 (P : PChain) : ℝ := ∏ k : Fin P.r, l1n (P.f k)

lemma chainL1_nonneg (P : PChain) : 0 ≤ chainL1 P :=
  Finset.prod_nonneg fun k _ ↦ l1n_nonneg _

/-- **THE `L¹` NORM OF THE REFLECTED PRODUCT OF TWO CHAINS** is the product of the `L¹` norms of
their functions. -/
theorem integral_norm_pair (P Q : PChain) :
    ∫ x : SpacetimeN (P.r + Q.r), ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖ =
      chainL1 P * chainL1 Q := by
  have e1 : ∀ x : SpacetimeN (P.r + Q.r),
      ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖ =
        ∏ k : Fin (P.r + Q.r), ‖osPairFactors P.toChain Q.toChain k (x k)‖ := by
    intro x
    rw [timeOrderedOSPairOffDiag_apply, norm_prod]
  have hl : ∀ i : Fin P.r,
      ∫ v : Spacetime4, ‖osPairFactors P.toChain Q.toChain (Fin.castAdd Q.r i) v‖ =
        l1n (P.f (Fin.rev i)) := by
    intro i
    have e : osPairFactors P.toChain Q.toChain (Fin.castAdd Q.r i) = reflFn (P.f (Fin.rev i)) :=
      osPairFactors_left P.toChain Q.toChain i
    rw [e]
    exact l1n_reflFn _
  have hr : ∀ j : Fin Q.r,
      ∫ v : Spacetime4, ‖osPairFactors P.toChain Q.toChain (Fin.natAdd P.r j) v‖ =
        l1n (Q.f j) := by
    intro j
    have e : osPairFactors P.toChain Q.toChain (Fin.natAdd P.r j) = Q.f j :=
      osPairFactors_right P.toChain Q.toChain j
    rw [e]
    rfl
  have hrev : ∏ i : Fin P.r, l1n (P.f (Fin.rev i)) = ∏ i : Fin P.r, l1n (P.f i) := by
    have e := Equiv.prod_comp Fin.revPerm (fun i : Fin P.r ↦ l1n (P.f i))
    simp only [Fin.revPerm_apply] at e
    exact e
  calc ∫ x : SpacetimeN (P.r + Q.r), ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖
      = ∫ x : SpacetimeN (P.r + Q.r),
          ∏ k : Fin (P.r + Q.r), ‖osPairFactors P.toChain Q.toChain k (x k)‖ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ e1 x)
    _ = ∏ k : Fin (P.r + Q.r), ∫ v : Spacetime4, ‖osPairFactors P.toChain Q.toChain k v‖ :=
        integral_fintype_prod_volume_eq_prod
          (fun (k : Fin (P.r + Q.r)) (v : Spacetime4) ↦ ‖osPairFactors P.toChain Q.toChain k v‖)
    _ = (∏ i : Fin P.r,
          ∫ v : Spacetime4, ‖osPairFactors P.toChain Q.toChain (Fin.castAdd Q.r i) v‖) *
        ∏ j : Fin Q.r,
          ∫ v : Spacetime4, ‖osPairFactors P.toChain Q.toChain (Fin.natAdd P.r j) v‖ :=
        Fin.prod_univ_add _
    _ = (∏ i : Fin P.r, l1n (P.f (Fin.rev i))) * ∏ j : Fin Q.r, l1n (Q.f j) :=
        congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ hl i)
          (Finset.prod_congr rfl fun j _ ↦ hr j)
    _ = chainL1 P * chainL1 Q := by
        rw [hrev]
        rfl

/-! ## The vector of a chain -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **THE VECTOR OF A CHAIN** in the complexified space of the datum. -/
def chainVec (hS : OffDiagOSHyp S) (P : PChain) : OSHilbertC (osDataOfOffDiag hS) :=
  Cx.ofReal (osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1))

/-- The inner product of the vectors of two chains is the kernel. -/
theorem inner_chainVec (hS : OffDiagOSHyp S) (P Q : PChain) :
    inner ℂ (chainVec hS P) (chainVec hS Q) = ((kern S P Q : ℝ) : ℂ) := by
  unfold chainVec
  rw [Cx.inner_ofReal, osEmbed_inner]
  show ((form S (Finsupp.single P 1) (Finsupp.single Q 1) : ℝ) : ℂ) = ((kern S P Q : ℝ) : ℂ)
  rw [form_single, one_mul, one_mul]

/-- The square of the norm of the vector of a chain is the real part of the family on the
reflected product of the chain with itself. -/
theorem norm_sq_chainVec (hS : OffDiagOSHyp S) (P : PChain) :
    ‖chainVec hS P‖ ^ 2 = (pairVal S P P).re := by
  unfold chainVec
  rw [Cx.norm_ofReal, osEmbed_norm_sq]
  show form S (Finsupp.single P 1) (Finsupp.single P 1) = (pairVal S P P).re
  rw [form_single, one_mul, one_mul]
  unfold kern
  ring

/-! ## The weight of a chain -/

/-- The weight of a chain: the product over its points of `A` times the `L¹` norm. -/
def chainWt (A : ℝ) (P : PChain) : ℝ := ∏ k : Fin P.r, (A * l1n (P.f k))

lemma chainWt_eq (A : ℝ) (P : PChain) : chainWt A P = A ^ P.r * chainL1 P := by
  unfold chainWt chainL1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma chainWt_vac (A : ℝ) : chainWt A vac = 1 := by
  unfold chainWt
  exact Fin.prod_univ_zero _

lemma chainWt_pre (A : ℝ) (L : Letter) (Q : PChain) :
    chainWt A (pre L Q) = A * l1n L.g * chainWt A Q := by
  unfold chainWt
  show ∏ k : Fin (Q.r + 1), (A * l1n (preFn L Q k)) = A * l1n L.g * ∏ k : Fin Q.r, (A * l1n (Q.f k))
  rw [Fin.prod_univ_succ, preFn_zero]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [preFn_succ, l1n_shiftFn]

lemma chainWt_shiftT (A : ℝ) (t : ℝ) (Q : PChain) : chainWt A (shiftT t Q) = chainWt A Q := by
  by_cases ht : 0 ≤ t
  · rw [shiftT_of_nonneg ht]
    unfold chainWt
    show ∏ k : Fin Q.r, (A * l1n (shiftFn t (Q.f k))) = ∏ k : Fin Q.r, (A * l1n (Q.f k))
    exact Finset.prod_congr rfl fun k _ ↦ by rw [l1n_shiftFn]
  · have e : shiftT t Q = Q := by simp [shiftT, ht]
    rw [e]

/-- The weight of the chain of a word is the product of the weights of its letters. -/
theorem chainWt_wordChain (A : ℝ) : ∀ (m : ℕ) (L : Fin (m + 1) → Letter) (t : Fin m → ℝ),
    chainWt A (wordChain m L t) = ∏ j : Fin (m + 1), (A * l1n (L j).g)
  | 0, L, t => by
    show chainWt A (pre (L 0) vac) = ∏ j : Fin (0 + 1), (A * l1n (L j).g)
    rw [chainWt_pre, chainWt_vac, mul_one]
    exact (Fin.prod_univ_one (fun j : Fin (0 + 1) ↦ A * l1n (L j).g)).symm
  | m + 1, L, t => by
    have e : ∏ j : Fin (m + 1 + 1), (A * l1n (L j).g) =
        A * l1n (L 0).g * ∏ j : Fin (m + 1), (A * l1n (L j.succ).g) := Fin.prod_univ_succ _
    show chainWt A (pre (L 0) (shiftT (t 0) (wordChain m (Fin.tail L) (Fin.tail t)))) =
      ∏ j : Fin (m + 1 + 1), (A * l1n (L j).g)
    rw [chainWt_pre, chainWt_shiftT, chainWt_wordChain A m (Fin.tail L) (Fin.tail t), e]
    rfl

/-! ## The growth -/

/-- The constant in front of the growth: `(1 + (2μ)⁻¹)²`. -/
def growC (μ : ℝ) : ℝ := (1 + (2 * μ)⁻¹) ^ 2

/-- The factor of one point in the growth: `4 C₀ (1 + (2μ)⁻¹)⁴`. -/
def growA (C₀ μ : ℝ) : ℝ := 4 * C₀ * (1 + (2 * μ)⁻¹) ^ 4

lemma one_le_growC {μ : ℝ} (hμ : 0 < μ) : 1 ≤ growC μ := by
  unfold growC
  have hy0 : 0 ≤ (2 * μ)⁻¹ := inv_nonneg.mpr (by linarith)
  exact one_le_pow₀ (by linarith)

lemma growA_nonneg {C₀ μ : ℝ} (hC₀ : 1 ≤ C₀) (hμ : 0 < μ) : 0 ≤ growA C₀ μ := by
  unfold growA
  have hy0 : 0 ≤ (2 * μ)⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : 0 ≤ (1 + (2 * μ)⁻¹) ^ 4 := pow_nonneg (by linarith) 4
  have h2 : (0 : ℝ) ≤ 4 * C₀ := by linarith
  exact mul_nonneg h2 h1

/-- `1 + y^{m+1} ≤ (1 + y)^{m+1}` for `y ≥ 0`. -/
lemma one_add_pow_le (y : ℝ) (hy : 0 ≤ y) : ∀ m : ℕ, 1 + y ^ (m + 1) ≤ (1 + y) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := one_add_pow_le y hy m
    have h1 : 0 ≤ y ^ (m + 1) := pow_nonneg hy _
    have h2 : (0 : ℝ) ≤ 1 + y := by linarith
    calc 1 + y ^ (m + 1 + 1) ≤ (1 + y) * (1 + y ^ (m + 1)) := by
          rw [pow_succ y (m + 1)]
          nlinarith [mul_nonneg hy h1]
      _ ≤ (1 + y) * (1 + y) ^ (m + 1) := mul_le_mul_of_nonneg_left ih h2
      _ = (1 + y) ^ (m + 1 + 1) := by
          rw [pow_succ (1 + y) (m + 1)]
          ring

/-- **THE GROWTH**: the vector of a `μ`-good chain of `n` points has norm at most
`(1 + (2μ)⁻¹)² · ∏_k (4 C₀ (1 + (2μ)⁻¹)⁴ ‖P.f k‖_{L¹}) · (n!)²`. -/
theorem norm_chainVec_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S) {μ : ℝ}
    (hμ : 0 < μ) {P : PChain} (hP : MuGood μ P) :
    ‖chainVec (hlaws.osHyp hC₀) P‖ ≤
      growC μ * chainWt (growA C₀ μ) P * ((P.r.factorial : ℕ) : ℝ) ^ 2 := by
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hy0 : 0 ≤ (2 * μ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hW0 : 0 ≤ chainL1 P := chainL1_nonneg P
  -- the exponent of the law, as a natural power
  have hz : (2 * μ) ^ (-(4 * ((P.r + P.r : ℕ) : ℤ) + 3)) =
      ((2 * μ)⁻¹) ^ (4 * (P.r + P.r) + 3) := by
    have e : (4 * ((P.r + P.r : ℕ) : ℤ) + 3) = ((4 * (P.r + P.r) + 3 : ℕ) : ℤ) := by simp
    rw [e, zpow_neg, zpow_natCast, ← inv_pow]
  -- the law on the shell
  have hl1 := hlaws.l1 (P.r + P.r) (δ := 2 * μ) (by linarith)
    (timeOrderedOSPairOffDiag P.toChain P.toChain)
    (fun x hx ↦ pair_shell_of_muGood hμ hP hP x hx)
  rw [integral_norm_pair P P, hz] at hl1
  have hre : ‖chainVec (hlaws.osHyp hC₀) P‖ ^ 2 ≤ ‖pairVal S P P‖ := by
    rw [norm_sq_chainVec]
    exact Complex.re_le_norm _
  have hpv : ‖pairVal S P P‖ ≤ C₀ ^ (P.r + P.r) * (((P.r + P.r).factorial : ℕ) : ℝ) ^ 2 *
      (1 + ((2 * μ)⁻¹) ^ (4 * (P.r + P.r) + 3)) * (chainL1 P * chainL1 P) := hl1
  -- the factorial
  have hfac : (((P.r + P.r).factorial : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (P.r + P.r) * ((P.r.factorial : ℕ) : ℝ) * ((P.r.factorial : ℕ) : ℝ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right P.r P.r)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 : (P.r + P.r).choose P.r ≤ 2 ^ (P.r + P.r) := Nat.choose_le_two_pow _ _
    have h3 : (P.r + P.r).factorial ≤ 2 ^ (P.r + P.r) * P.r.factorial * P.r.factorial := by
      rw [← h1]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    exact_mod_cast h3
  -- the power of the separation
  have h3 : 1 + ((2 * μ)⁻¹) ^ (4 * (P.r + P.r) + 3) ≤
      (1 + (2 * μ)⁻¹) ^ (4 * (P.r + P.r) + 4) := by
    have e : 4 * (P.r + P.r) + 3 = 4 * (P.r + P.r) + 2 + 1 := rfl
    rw [e]
    exact (one_add_pow_le _ hy0 _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h4 : (2 : ℝ) ^ (P.r + P.r) = 4 ^ P.r := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [chainWt_eq]
  unfold growC growA
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 + (2 * μ)⁻¹ := ⟨_, rfl⟩
  rw [← ha] at h3 ⊢
  have ha0 : 0 ≤ a := by
    rw [ha]
    linarith
  have hA0 : 0 ≤ 4 * C₀ * a ^ 4 := mul_nonneg (by linarith) (pow_nonneg ha0 4)
  have hB0 : 0 ≤ a ^ 2 * ((4 * C₀ * a ^ 4) ^ P.r * chainL1 P) *
      ((P.r.factorial : ℕ) : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg a) (mul_nonneg (pow_nonneg hA0 _) hW0)) (sq_nonneg _)
  refine (abs_le_of_sq_le_sq' ?_ hB0).2
  calc ‖chainVec (hlaws.osHyp hC₀) P‖ ^ 2 ≤ ‖pairVal S P P‖ := hre
    _ ≤ C₀ ^ (P.r + P.r) * (((P.r + P.r).factorial : ℕ) : ℝ) ^ 2 *
        (1 + ((2 * μ)⁻¹) ^ (4 * (P.r + P.r) + 3)) * (chainL1 P * chainL1 P) := hpv
    _ ≤ C₀ ^ (P.r + P.r) *
        ((2 : ℝ) ^ (P.r + P.r) * ((P.r.factorial : ℕ) : ℝ) * ((P.r.factorial : ℕ) : ℝ)) ^ 2 *
        a ^ (4 * (P.r + P.r) + 4) * (chainL1 P * chainL1 P) := by
      have hA : (((P.r + P.r).factorial : ℕ) : ℝ) ^ 2 ≤
          ((2 : ℝ) ^ (P.r + P.r) * ((P.r.factorial : ℕ) : ℝ) * ((P.r.factorial : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 2
      have hCN : 0 ≤ C₀ ^ (P.r + P.r) := pow_nonneg hC0 _
      have s1 := mul_le_mul_of_nonneg_left hA hCN
      have hc0 : 0 ≤ 1 + ((2 * μ)⁻¹) ^ (4 * (P.r + P.r) + 3) := by
        have := pow_nonneg hy0 (4 * (P.r + P.r) + 3)
        linarith
      have s2 := mul_le_mul s1 h3 hc0 (mul_nonneg hCN (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right s2 (mul_nonneg hW0 hW0)
    _ = (a ^ 2 * ((4 * C₀ * a ^ 4) ^ P.r * chainL1 P) * ((P.r.factorial : ℕ) : ℝ) ^ 2) ^ 2 := by
      rw [h4]
      ring

/-- **ROW G11, THE BOUND**: the vector of the chain of a word of `m + 1` letters of margin at
least `μ` has norm at most
`(1 + (2μ)⁻¹)² · (4 C₀ (1 + (2μ)⁻¹)⁴)^{m+1} · ∏_j ‖g_j‖_{L¹} · ((m + 1)!)²`, at all gaps. -/
theorem norm_chainVec_wordChain_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    {μ : ℝ} (hμ : 0 < μ) (m : ℕ) (L : Fin (m + 1) → Letter) (hL : ∀ j, μ ≤ (L j).margin)
    (t : Fin m → ℝ) :
    ‖chainVec (hlaws.osHyp hC₀) (wordChain m L t)‖ ≤
      growC μ * growA C₀ μ ^ (m + 1) * (∏ j : Fin (m + 1), l1n (L j).g) *
        (((m + 1).factorial : ℕ) : ℝ) ^ 2 := by
  have h := norm_chainVec_le hC₀ hlaws hμ (muGood_wordChain m L t hL)
  rw [chainWt_wordChain, wordChain_r, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h
  calc ‖chainVec (hlaws.osHyp hC₀) (wordChain m L t)‖
      ≤ growC μ * (growA C₀ μ ^ (m + 1) * ∏ j : Fin (m + 1), l1n (L j).g) *
          (((m + 1).factorial : ℕ) : ℝ) ^ 2 := h
    _ = growC μ * growA C₀ μ ^ (m + 1) * (∏ j : Fin (m + 1), l1n (L j).g) *
          (((m + 1).factorial : ℕ) : ℝ) ^ 2 := by ring

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.l1n_shiftFn
#print axioms Aperanton.OffDiagTimeGap.l1n_reflFn
#print axioms Aperanton.OffDiagTimeGap.preFn_slabBounds
#print axioms Aperanton.OffDiagTimeGap.muGood_vac
#print axioms Aperanton.OffDiagTimeGap.muGood_shiftT
#print axioms Aperanton.OffDiagTimeGap.muGood_pre
#print axioms Aperanton.OffDiagTimeGap.muGood_wordChain
#print axioms Aperanton.OffDiagTimeGap.pair_shell_of_muGood
#print axioms Aperanton.OffDiagTimeGap.integral_norm_pair
#print axioms Aperanton.OffDiagTimeGap.inner_chainVec
#print axioms Aperanton.OffDiagTimeGap.norm_sq_chainVec
#print axioms Aperanton.OffDiagTimeGap.chainWt_wordChain
#print axioms Aperanton.OffDiagTimeGap.one_add_pow_le
#print axioms Aperanton.OffDiagTimeGap.norm_chainVec_le
#print axioms Aperanton.OffDiagTimeGap.norm_chainVec_wordChain_le
