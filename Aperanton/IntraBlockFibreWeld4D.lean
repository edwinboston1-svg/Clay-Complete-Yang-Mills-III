/-
  IntraBlockFibreWeld.lean -- `49`-Bond Intra-Cell Cyclic Hessian Matrix, Doubled-Cover Gaussian
  Log-Determinant Cancellation, `L_wrap_min >= 512`, Multi-Dimensional Correlated Gaussian Bochner
  Determinant Law (`MGF1`), and Additive Peierls Large-Field `dressedSwapDefect4D` Bridge
  (Repair A, `#53` / `#54`).

  Classical Gaussian integration, Schur/cyclic trace truncation, and Balaban small/large-field
  reblocking carry `W = 0`. Zero `sorry`, zero custom `axiom`, zero `native_decide` on unbounded
  claims.

  ## What this file does not prove

  - Its statements about determinants (`doubled_cover_nonTreeHess_log_det_diff_le` and the ones
    built on it) and about Gaussian integrals (`gaussian_multidim_integral_eq_det`,
    `concrete_nonTreeHess_bochner_swap_le`) are statements about a matrix and about Lebesgue
    integrals over `I → ℝ`. No theorem here says that the weight of a blocked lattice theory is a
    Gaussian with the Hessian `nonTreeHessMat`.
  - `peierls_additive_dressedSwapDefect4D_bridge` TAKES the decomposition of both weights
    (`hPh_eq`, `hPf_eq`), the bounds on the remainder (`hRw_h_bd`, `hRw_f_bd`) and the bounds on
    the large-field part (`hElf_h_bd`, `hElf_f_bd`). It proves none of them: it says what follows
    once they hold. A bound on the remainder of a block step is the open statement of the texts
    built on this file (the page
    `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, sections 12
    and 13).
  - No cold box is proved. `(UNB)` is not proved. The four-dimensional continuum gap is not
    proved.
-/
import Aperanton.GradedBridgeReduction4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.SymanzikPolymerLatticeReblock4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D

local instance instNeZeroTwoMulWeld (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxHalf4DWeld (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L_c μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroBoxFull4DWeld (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

/-! ## Part A.1: The `49`-Bond Intra-Cell Fiber `CellNonTreeIdx` & Fine-Free Action Formulas -/

/-- Intra-cell spanning-tree predicate: `(xi, mu)` is one of the `15` spanning-tree bonds of a
    `2^4` cell iff `xi rho = false` for all axes `rho >= mu`. -/
def isCellTreeLink (p : (Fin 4 → Bool) × Fin 4) : Bool :=
  decide (∀ ρ : Fin 4, p.2 ≤ ρ → p.1 ρ = false)

/-- The `49` dynamical non-tree directed-bond positions inside a single `2^4` cell (`64 - 15`). -/
abbrev CellNonTreeIdx : Type :=
  { p : (Fin 4 → Bool) × Fin 4 // isCellTreeLink p = false }

/-- Every `2^4` cell contains `49` non-tree directed bonds and `15` spanning-tree bonds. -/
theorem card_cellNonTreeIdx :
    Fintype.card CellNonTreeIdx = 49 ∧
    Fintype.card { p : (Fin 4 → Bool) × Fin 4 // isCellTreeLink p = true } = 15 := by
  decide

private lemma treeParentParity_tail_false (η : Fin 4 → Bool) (ρ : Fin 4)
    (hρ : lastTrueAxis η ≤ ρ) :
    treeParentParity η ρ = false := by
  by_cases h3 : η 3 = true
  · have hax : lastTrueAxis η = 3 := by simp [lastTrueAxis, h3]
    rw [hax] at hρ
    have hρ3 : ρ = 3 := le_antisymm (Fin.le_last ρ) hρ
    subst hρ3
    simp [treeParentParity, hax]
  · have h3f : η 3 = false := Bool.eq_false_iff.mpr h3
    by_cases h2 : η 2 = true
    · have hax : lastTrueAxis η = 2 := by simp [lastTrueAxis, h3f, h2]
      rw [hax] at hρ
      fin_cases ρ
      · exact absurd hρ (by decide)
      · exact absurd hρ (by decide)
      · simp [treeParentParity, hax]
      · simp [treeParentParity, hax, h3f]
    · have h2f : η 2 = false := Bool.eq_false_iff.mpr h2
      by_cases h1 : η 1 = true
      · have hax : lastTrueAxis η = 1 := by simp [lastTrueAxis, h3f, h2f, h1]
        rw [hax] at hρ
        fin_cases ρ
        · exact absurd hρ (by decide)
        · simp [treeParentParity, hax]
        · simp [treeParentParity, hax, h2f]
        · simp [treeParentParity, hax, h3f]
      · have h1f : η 1 = false := Bool.eq_false_iff.mpr h1
        have hax : lastTrueAxis η = 0 := by simp [lastTrueAxis, h3f, h2f, h1f]
        fin_cases ρ <;> simp [treeParentParity, hax, h1f, h2f, h3f]

/-- Two-sided bitmask characterization: on any doubled four-dimensional torus `Nf = 2 * Nc`, the
    fine bond `(blockSite4D x xi, mu)` belongs to `treeLinkFinset` iff
    `isCellTreeLink (xi, mu) = true`. -/
theorem blockSite4D_mem_treeLinkFinset_iff
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4) :
    (blockSite4D (Nf := Nf) x ξ, μ) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ↔
      isCellTreeLink (ξ, μ) = true := by
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    have hsite : (blockSiteEquiv hNf) (t.coarse, treeParentParity t.parity.1) =
        (blockSiteEquiv hNf) (x, ξ) := congrArg Prod.fst ht
    have hax : lastTrueAxis t.parity.1 = μ := congrArg Prod.snd ht
    have hpar : treeParentParity t.parity.1 = ξ :=
      congrArg Prod.snd ((blockSiteEquiv hNf).injective hsite)
    unfold isCellTreeLink
    rw [decide_eq_true_eq]
    intro ρ hρ
    rw [← hpar]
    exact treeParentParity_tail_false t.parity.1 ρ (hax.symm ▸ hρ)
  · intro hdec
    unfold isCellTreeLink at hdec
    exact mem_treeLinkFinset_of_tail_false x (of_decide_eq_true hdec)

/-- Canonical equivalence `(Site4D Nc × CellNonTreeIdx) ≃ NonTreeLink4D Nc Nf` decomposing all
    `49 |Nc|` non-tree fine bonds by coarse cell origin and intra-cell position. -/
def nonTreeCellEquiv {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (Site4D Nc × CellNonTreeIdx) ≃ NonTreeLink4D Nc Nf where
  toFun p :=
    ⟨(blockSite4D (Nf := Nf) p.1 p.2.1.1, p.2.1.2), fun hmem ↦ by
      have ht := (blockSite4D_mem_treeLinkFinset_iff hNf p.1 p.2.1.1 p.2.1.2).mp hmem
      exact Bool.false_ne_true (p.2.2.symm.trans ht)⟩
  invFun w :=
    let q := (blockSiteEquiv hNf).symm w.1.1
    (q.1, ⟨(q.2, w.1.2), Bool.eq_false_iff.mpr fun ht ↦ w.2 (by
      have hb : blockSite4D (Nf := Nf) q.1 q.2 = w.1.1 :=
        (blockSiteEquiv hNf).apply_symm_apply w.1.1
      have hmem := (blockSite4D_mem_treeLinkFinset_iff hNf q.1 q.2 w.1.2).mpr ht
      rw [hb] at hmem
      exact hmem)⟩)
  left_inv := fun ⟨x, k⟩ ↦ by
    have h := (blockSiteEquiv hNf).symm_apply_apply (x, k.1.1)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Prod.ext
    · exact h1
    · apply Subtype.ext
      apply Prod.ext
      · exact h2
      · rfl
  right_inv := fun w ↦ by
    apply Subtype.ext
    rcases w with ⟨⟨y, μ⟩, _⟩
    apply Prod.ext
    · exact (blockSiteEquiv hNf).apply_symm_apply y
    · rfl

/-- Coarse cell reached from `(x, xi)` after one positive fine unit step along axis `nu`. -/
def shiftCellSite {Nc : Fin 4 → ℕ} (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) : Site4D Nc :=
  bif ξ ν then shiftSite4D x ν else x

/-- Intra-cell parity reached after one positive fine unit step along axis `nu` (flips bit `nu`). -/
def shiftCellParity (ξ : Fin 4 → Bool) (ν : Fin 4) : Fin 4 → Bool :=
  Function.update ξ ν (!ξ ν)

private lemma shiftSite4D_blockSite4D_cell {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) (shiftCellSite x ξ ν) (shiftCellParity ξ ν) := by
  funext ρ
  by_cases hρ : ρ = ν
  · subst hρ
    cases hξ : ξ ρ
    · simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, blockSite4D, dblSite4D,
        fineOffset, boolStep]
    · have hL : ∀ (y : Site4D Nc) (η : Fin 4 → Bool),
          blockSite4D (Nf := Nf) y η ρ =
            ((2 * (y ρ).val + boolStep (η ρ) : ℕ) : ZMod (Nf ρ)) := by
        intro y η
        simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
      simp only [shiftCellSite, shiftCellParity, hξ, Bool.cond_true, Bool.not_true,
        shiftSite4D, Function.update_self]
      rw [hL, hL]
      simp only [Function.update_self, hξ, boolStep, Bool.cond_true, Bool.cond_false]
      let s : ℕ := (x ρ).val + 1
      have hval_add : (x ρ + 1).val = s % Nc ρ := by
        rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
        · have hx10 : (x ρ + 1).val = 0 := by
            have := ZMod.val_lt (x ρ + 1); omega
          rw [hx10, h1, Nat.mod_one]
        · have hgt1 : 1 < Nc ρ := by
            have := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ)); omega
          have : Fact (1 < Nc ρ) := ⟨hgt1⟩
          rw [ZMod.val_add, ZMod.val_one]
      rw [hval_add]
      have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
      have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (x ρ).val + 2 := by
        rw [hNf ρ]
        have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
            2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
        rw [h2, hdiv]
        dsimp [s]; ring
      have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
      push_cast at hcast ⊢
      rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
      linear_combination -hcast
  · cases hξ : ξ ν <;>
      simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, hρ, blockSite4D, dblSite4D,
        fineOffset]

/-- Evaluates a non-tree fluctuation `phi : Site4D Nc × CellNonTreeIdx → ℝ` on any of the `64`
    cell positions `(xi, rho)`, returning `0` on the `15` spanning-tree bonds. -/
def cellVal {Nc : Fin 4 → ℕ} (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) : ℝ :=
  if h : isCellTreeLink (ξ, ρ) = false then φ (x, ⟨(ξ, ρ), h⟩) else 0

private lemma extendTreeZero_blockSite4D_eq_cellVal
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm) (blockSite4D (Nf := Nf) x ξ, ρ) =
      cellVal φ x ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · have hnot : (blockSite4D (Nf := Nf) x ξ, ρ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
      intro hm
      have ht := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mp hm
      exact Bool.false_ne_true (h.symm.trans ht)
    rw [dite_eq_left h]
    unfold extendTreeZero
    rw [dite_eq_left hnot]
    change φ ((nonTreeCellEquiv hNf).symm (nonTreeCellEquiv hNf (x, ⟨(ξ, ρ), h⟩))) = _
    rw [Equiv.symm_apply_apply]
  · have ht : isCellTreeLink (ξ, ρ) = true := Bool.eq_true_of_not_eq_false h
    have hmem := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mpr ht
    rw [dite_eq_right h, extendTreeZero_mem_tree _ hmem]

/-- Fine-free plaquette curl around `(blockSite4D x xi, mu < nu)` written purely on `Site4D Nc`. -/
def cellPlaqCurl {Nc : Fin 4 → ℕ} (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ ν : Fin 4) : ℝ :=
  cellVal φ x ξ μ +
    cellVal φ (shiftCellSite x ξ μ) (shiftCellParity ξ μ) ν -
    cellVal φ (shiftCellSite x ξ ν) (shiftCellParity ξ ν) μ -
    cellVal φ x ξ ν

private lemma linPlaqCurl_eq_cellPlaqCurl
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
        (blockSite4D (Nf := Nf) x ξ, pq) =
      cellPlaqCurl φ x ξ pq.1.1 pq.1.2 := by
  unfold linPlaqCurl cellPlaqCurl
  dsimp only
  rw [shiftSite4D_blockSite4D_cell hNf x ξ pq.1.1,
    shiftSite4D_blockSite4D_cell hNf x ξ pq.1.2,
    extendTreeZero_blockSite4D_eq_cellVal hNf φ,
    extendTreeZero_blockSite4D_eq_cellVal hNf φ,
    extendTreeZero_blockSite4D_eq_cellVal hNf φ,
    extendTreeZero_blockSite4D_eq_cellVal hNf φ]

/-- Intermediate binary parity masks along permutation order `sigma` inside one `2^4` cell. -/
def fwdMask1 (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Fin 4 → Bool :=
  Function.update (fun _ ↦ false) (σ 0) (η (σ 0))

/-- Second binary parity mask along permutation order `sigma`. -/
def fwdMask2 (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Fin 4 → Bool :=
  Function.update (fwdMask1 η σ) (σ 1) (η (σ 1))

/-- Third binary parity mask along permutation order `sigma`. -/
def fwdMask3 (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Fin 4 → Bool :=
  Function.update (fwdMask2 η σ) (σ 2) (η (σ 2))

/-- Fine-free intra-cell transverse path sum from `2x` to `2x + eta` along axis order `sigma`. -/
def cellFwdTrans {Nc : Fin 4 → ℕ} (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  (bif η (σ 0) then cellVal φ x (fun _ ↦ false) (σ 0) else 0) +
    (bif η (σ 1) then cellVal φ x (fwdMask1 η σ) (σ 1) else 0) +
    (bif η (σ 2) then cellVal φ x (fwdMask2 η σ) (σ 2) else 0) +
    (bif η (σ 3) then cellVal φ x (fwdMask3 η σ) (σ 3) else 0)

/-- Fine-free stapled path sum along wire `eta in faceOffsets4D ell.2` and order `sigma`. -/
def cellStapledPath {Nc : Fin 4 → ℕ} (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  cellFwdTrans φ ℓ.1 η σ +
    (cellVal φ ℓ.1 η ℓ.2 + cellVal φ ℓ.1 (Function.update η ℓ.2 true) ℓ.2) -
    cellFwdTrans φ (shiftSite4D ℓ.1 ℓ.2) η σ

/-- Fine-free `192`-path stapled coarse-bond average on `Site4D Nc`. -/
def cellStapledAvg {Nc : Fin 4 → ℕ} (φ : Site4D Nc × CellNonTreeIdx → ℝ) (ℓ : Link4D Nc) : ℝ :=
  (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), cellStapledPath φ ℓ η σ

private lemma condStepSite_blockSite4D_cell_false {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (hζ : ζ ν = false) (b : Bool) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν b) := by
  cases b
  · simp only [condStepSite, Bool.cond_false]
    have hu : Function.update ζ ν false = ζ := by
      funext ρ; by_cases h : ρ = ν <;> simp [h, hζ]
    rw [hu]
  · simp only [condStepSite, Bool.cond_true]
    rw [shiftSite4D_blockSite4D_cell hNf x ζ ν]
    simp [shiftCellSite, shiftCellParity, hζ]

private lemma linFwdTrans_eq_cellFwdTrans
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
        (dblSite4D (Nf := Nf) x) η σ =
      cellFwdTrans φ x η σ := by
  have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hf1 : fwdMask1 η σ (σ 1) = false := by simp [fwdMask1, hne10]
  have hf2 : fwdMask2 η σ (σ 2) = false := by simp [fwdMask2, fwdMask1, hne21, hne20]
  have hy0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x (fun _ ↦ false) :=
    (blockSite4D_zeroParity x).symm
  have hy1 : condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) =
      blockSite4D (Nf := Nf) x (fwdMask1 η σ) := by
    rw [hy0]; exact condStepSite_blockSite4D_cell_false hNf x rfl (η (σ 0))
  have hy2 : condStepSite (blockSite4D (Nf := Nf) x (fwdMask1 η σ)) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := Nf) x (fwdMask2 η σ) :=
    condStepSite_blockSite4D_cell_false hNf x hf1 (η (σ 1))
  have hy3 : condStepSite (blockSite4D (Nf := Nf) x (fwdMask2 η σ)) (σ 2) (η (σ 2)) =
      blockSite4D (Nf := Nf) x (fwdMask3 η σ) :=
    condStepSite_blockSite4D_cell_false hNf x hf2 (η (σ 2))
  unfold linFwdTrans cellFwdTrans
  dsimp only
  rw [hy1, hy2, hy3, hy0]
  have hc : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      linCondStep (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
          (blockSite4D (Nf := Nf) x ζ) ν b =
        (bif b then cellVal φ x ζ ν else 0) := by
    intro ζ ν b
    cases b <;> simp [linCondStep, extendTreeZero_blockSite4D_eq_cellVal hNf φ]
  rw [hc, hc, hc, hc]

private lemma linStapledAvg_eq_cellStapledAvg
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (ℓ : Link4D Nc) :
    linStapledAvg (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) ℓ =
      cellStapledAvg φ ℓ := by
  unfold linStapledAvg cellStapledAvg
  rw [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hηf : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  unfold linStapledPath cellStapledPath linLongTwoStep
  rw [linFwdTrans_eq_cellFwdTrans hNf φ ℓ.1 η σ,
    linFwdTrans_eq_cellFwdTrans hNf φ (shiftSite4D ℓ.1 ℓ.2) η σ,
    shiftSite4D_blockSite4D_cell hNf ℓ.1 η ℓ.2]
  simp only [shiftCellSite, shiftCellParity, hηf, Bool.cond_false, Bool.not_false,
    extendTreeZero_blockSite4D_eq_cellVal hNf φ]

/-! ## Part A.2: Concrete `49 |Nc|` Hessian Matrix, Spectral Bounds, & Range-1 Locality -/

/-- Basis coefficient of `cellPlaqCurl` at coarse cell `x`, parity `xi`, plane `pq`, mode `i`. -/
def cellPlaqCoeff (Nc : Fin 4 → ℕ) [DecidableEq (Site4D Nc)]
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (i : Site4D Nc × CellNonTreeIdx) : ℝ :=
  cellPlaqCurl (Pi.single i 1) x ξ pq.1.1 pq.1.2

/-- Basis coefficient of `cellStapledAvg` at coarse link `(x, mu)` and mode `i`. -/
def cellStapledCoeff (Nc : Fin 4 → ℕ) [DecidableEq (Site4D Nc)]
    (x : Site4D Nc) (μ : Fin 4) (i : Site4D Nc × CellNonTreeIdx) : ℝ :=
  cellStapledAvg (Pi.single i 1) (x, μ)

/-- Single-cell bilinear contribution to the `49 |Nc|` intra-block Hessian from coarse cell `x`. -/
def nonTreeCellTerm (Nc : Fin 4 → ℕ) [DecidableEq (Site4D Nc)] (a : ℝ)
    (x : Site4D Nc) (i j : Site4D Nc × CellNonTreeIdx) : ℝ :=
  (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      cellPlaqCoeff Nc x ξ pq i * cellPlaqCoeff Nc x ξ pq j) +
    a * (∑ μ : Fin 4, cellStapledCoeff Nc x μ i * cellStapledCoeff Nc x μ j)

/-- Concrete `49 |Nc| × 49 |Nc|` real symmetric Hessian matrix of the gauge-fixed intra-block
    plaquette curl plus `a`-weighted `192`-path stapled average quadratic form. -/
def nonTreeHessMat (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    Matrix (Site4D Nc × CellNonTreeIdx) (Site4D Nc × CellNonTreeIdx) ℝ :=
  Matrix.of fun i j ↦ ∑ x : Site4D Nc, nonTreeCellTerm Nc a x i j

theorem nonTreeHessMat_isHermitian (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    (nonTreeHessMat Nc a).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, nonTreeHessMat, Matrix.of_apply,
    nonTreeCellTerm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  · refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun pq _ ↦ mul_comm _ _
  · congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _

private lemma cellVal_linear {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal φ x ξ ρ = ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellVal (Pi.single i 1) x ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (x, ⟨(ξ, ρ), h⟩)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp [h]

private lemma cellPlaqCurl_eq_sum_coeff {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    cellPlaqCurl φ x ξ pq.1.1 pq.1.2 =
      ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellPlaqCoeff Nc x ξ pq i := by
  unfold cellPlaqCoeff cellPlaqCurl
  rw [cellVal_linear φ x ξ pq.1.1,
    cellVal_linear φ (shiftCellSite x ξ pq.1.1) (shiftCellParity ξ pq.1.1) pq.1.2,
    cellVal_linear φ (shiftCellSite x ξ pq.1.2) (shiftCellParity ξ pq.1.2) pq.1.1,
    cellVal_linear φ x ξ pq.1.2]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma cellFwdTrans_eq_sum {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    cellFwdTrans φ x η σ =
      ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellFwdTrans (Pi.single i 1) x η σ := by
  have hb : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
      (bif b then cellVal φ x ζ ν else 0) =
        ∑ i : Site4D Nc × CellNonTreeIdx,
          φ i * (bif b then cellVal (Pi.single i 1) x ζ ν else 0) := by
    intro b ζ ν
    cases b
    · simp
    · simp [cellVal_linear φ x ζ ν]
  unfold cellFwdTrans
  rw [hb, hb, hb, hb]
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma cellStapledAvg_eq_sum_coeff {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (μ : Fin 4) :
    cellStapledAvg φ (x, μ) =
      ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellStapledCoeff Nc x μ i := by
  unfold cellStapledCoeff cellStapledAvg
  have hp : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      cellStapledPath φ (x, μ) η σ =
        ∑ i : Site4D Nc × CellNonTreeIdx,
          φ i * cellStapledPath (Pi.single i 1) (x, μ) η σ := by
    intro η _ σ
    unfold cellStapledPath
    rw [cellFwdTrans_eq_sum φ x η σ,
      cellFwdTrans_eq_sum φ (shiftSite4D x μ) η σ,
      cellVal_linear φ x η μ,
      cellVal_linear φ x (Function.update η μ true) μ]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hp η hη σ]
  have hswap : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellStapledPath (Pi.single i 1) (x, μ) η σ) =
      ∑ i : Site4D Nc × CellNonTreeIdx, φ i *
        ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          cellStapledPath (Pi.single i 1) (x, μ) η σ := by
    calc (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellStapledPath (Pi.single i 1) (x, μ) η σ)
        = ∑ η ∈ faceOffsets4D μ, ∑ i : Site4D Nc × CellNonTreeIdx,
            ∑ σ : Equiv.Perm (Fin 4), φ i * cellStapledPath (Pi.single i 1) (x, μ) η σ :=
          Finset.sum_congr rfl fun η _ ↦ Finset.sum_comm
      _ = ∑ i : Site4D Nc × CellNonTreeIdx, ∑ η ∈ faceOffsets4D μ,
            ∑ σ : Equiv.Perm (Fin 4), φ i * cellStapledPath (Pi.single i 1) (x, μ) η σ :=
          Finset.sum_comm
      _ = ∑ i : Site4D Nc × CellNonTreeIdx, φ i *
            ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              cellStapledPath (Pi.single i 1) (x, μ) η σ := by
          simp only [Finset.mul_sum]
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma quad_sum_sq_aux {I K : Type*} [Fintype I] [Fintype K]
    (φ : I → ℝ) (c : K → I → ℝ) :
    (∑ i : I, ∑ j : I, φ i * (∑ k : K, c k i * c k j) * φ j) =
      ∑ k : K, (∑ i : I, φ i * c k i) ^ 2 := by
  have h1 : ∀ k : K, (∑ i : I, φ i * c k i) ^ 2 =
      ∑ i : I, ∑ j : I, φ i * (c k i * c k j) * φ j := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc (∑ i : I, ∑ j : I, φ i * (∑ k : K, c k i * c k j) * φ j)
      = ∑ i : I, ∑ j : I, ∑ k : K, φ i * (c k i * c k j) * φ j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : I, ∑ k : K, ∑ j : I, φ i * (c k i * c k j) * φ j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : K, ∑ i : I, ∑ j : I, φ i * (c k i * c k j) * φ j := Finset.sum_comm
    _ = ∑ k : K, (∑ i : I, φ i * c k i) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ (h1 k).symm

/-- Exact quadratic-form identity for `quadFormMat (nonTreeHessMat Nc a)` in fine-free cell sums. -/
theorem quadFormMat_nonTreeHessMat_eq
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    quadFormMat (nonTreeHessMat Nc a) φ =
      (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) +
        a * (∑ x : Site4D Nc, ∑ μ : Fin 4, (cellStapledAvg φ (x, μ)) ^ 2) := by
  have hP : (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) =
      ∑ k : Site4D Nc × (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (∑ i, φ i * cellPlaqCoeff Nc k.1 k.2.1 k.2.2 i) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun pq _ ↦ by
      rw [cellPlaqCurl_eq_sum_coeff φ x ξ pq]
  have hS : (∑ x : Site4D Nc, ∑ μ : Fin 4, (cellStapledAvg φ (x, μ)) ^ 2) =
      ∑ k : Site4D Nc × Fin 4, (∑ i, φ i * cellStapledCoeff Nc k.1 k.2 i) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
      rw [cellStapledAvg_eq_sum_coeff φ x μ]
  have hentry : ∀ i j : Site4D Nc × CellNonTreeIdx, nonTreeHessMat Nc a i j =
      (∑ k : Site4D Nc × (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          cellPlaqCoeff Nc k.1 k.2.1 k.2.2 i * cellPlaqCoeff Nc k.1 k.2.1 k.2.2 j) +
        a * ∑ k : Site4D Nc × Fin 4,
          cellStapledCoeff Nc k.1 k.2 i * cellStapledCoeff Nc k.1 k.2 j := by
    intro i j
    simp only [nonTreeHessMat, Matrix.of_apply, nonTreeCellTerm, Finset.sum_add_distrib,
      Fintype.sum_prod_type, Finset.mul_sum]
  rw [hP, hS, ← quad_sum_sq_aux, ← quad_sum_sq_aux, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold quadFormMat
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hentry i j]
  ring

theorem quadFormMat_nonTreeHessMat_eq_fine
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    (W : NonTreeLink4D Nc Nf → ℝ) :
    quadFormMat (nonTreeHessMat Nc a) (W ∘ nonTreeCellEquiv hNf) =
      (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2) +
        a * (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero W) ℓ‖ ^ 2) := by
  let φ : Site4D Nc × CellNonTreeIdx → ℝ := W ∘ nonTreeCellEquiv hNf
  have hW : φ ∘ (nonTreeCellEquiv hNf).symm = W := by
    funext w; dsimp [φ]; simp
  rw [quadFormMat_nonTreeHessMat_eq a φ]
  congr 1
  · have hR : (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero W) p‖ ^ 2) =
        ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ‖linPlaqCurl (extendTreeZero W) (blockSite4D (Nf := Nf) x ξ, pq)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv hNf), Fintype.sum_prod_type]
      rfl
    rw [hR]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦
      Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [← hW, linPlaqCurl_eq_cellPlaqCurl hNf φ x ξ pq, Real.norm_eq_abs, sq_abs]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← hW, linStapledAvg_eq_cellStapledAvg hNf φ (x, μ), Real.norm_eq_abs, sq_abs]

/-- Explicit `Nc`-independent quadratic upper bound `3072 + 400 * a` for `nonTreeHessMat Nc a`. -/
def nonTreeUpperConst (a : ℝ) : ℝ :=
  3072 + 400 * a

theorem nonTreeCoercivity_lt_upperConst {a : ℝ} (ha : 0 ≤ a) :
    nonTreeCoercivityConst a < nonTreeUpperConst a ∧ 0 < nonTreeUpperConst a := by
  have hc : nonTreeCoercivityConst a ≤ 1 / 46208 := min_le_left _ _
  unfold nonTreeUpperConst
  exact ⟨by linarith, by linarith⟩

private def cellEnergySq {Nc : Fin 4 → ℕ}
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) : ℝ :=
  ∑ ξ : Fin 4 → Bool, ∑ ρ : Fin 4, (cellVal φ x ξ ρ) ^ 2

private lemma cellEnergySq_nonneg {Nc : Fin 4 → ℕ}
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) :
    0 ≤ cellEnergySq φ x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma cellVal_sq_le_cellEnergySq {Nc : Fin 4 → ℕ}
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    (cellVal φ x ξ ρ) ^ 2 ≤ cellEnergySq φ x := by
  have h1 : (cellVal φ x ξ ρ) ^ 2 ≤ ∑ r : Fin 4, (cellVal φ x ξ r) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ρ)
  exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ ξ))

private lemma cellEnergySq_sum_and_shift {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (∑ x : Site4D Nc, cellEnergySq φ x) = ∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2 ∧
    (∀ ν : Fin 4, (∑ x : Site4D Nc, cellEnergySq φ (shiftSite4D x ν)) =
      ∑ x : Site4D Nc, cellEnergySq φ x) := by
  refine ⟨?_, fun ν ↦ Fintype.sum_equiv (Equiv.addRight (Pi.single ν 1)) _ _ fun x ↦ ?_⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold cellEnergySq
    have hprod : (∑ ξ : Fin 4 → Bool, ∑ ρ : Fin 4, (cellVal φ x ξ ρ) ^ 2) =
        ∑ p : (Fin 4 → Bool) × Fin 4, (cellVal φ x p.1 p.2) ^ 2 :=
      (Fintype.sum_prod_type' _).symm
    rw [hprod]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : (Fin 4 → Bool) × Fin 4 ↦ isCellTreeLink p = false)]
    have htr0 : (∑ p ∈ Finset.univ.filter
        (fun p : (Fin 4 → Bool) × Fin 4 ↦ ¬ isCellTreeLink p = false),
          (cellVal φ x p.1 p.2) ^ 2) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hn := (Finset.mem_filter.mp hp).2
        unfold cellVal
        rw [dite_eq_right hn, zero_pow two_ne_zero]
    rw [htr0, add_zero]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : CellNonTreeIdx))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Subtype.ext rfl⟩)
      (fun p hp ↦ ?_)
    have hf := (Finset.mem_filter.mp hp).2
    unfold cellVal
    rw [dite_eq_left hf]
  · have hs : shiftSite4D x ν = x + Pi.single ν 1 := by
      funext ρ
      by_cases h : ρ = ν
      · subst h
        simp [shiftSite4D]
      · unfold shiftSite4D
        rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    rw [hs]
    rfl

private lemma nonTreeHessMat_plaq_sum_ub {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) ≤
      3072 * (∑ x : Site4D Nc, cellEnergySq φ x) := by
  have hshift_sq_le : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν ρ : Fin 4),
      (cellVal φ (shiftCellSite x ξ ν) (shiftCellParity ξ ν) ρ) ^ 2 ≤
        cellEnergySq φ x + cellEnergySq φ (shiftSite4D x ν) := fun x ξ ν ρ ↦ by
    cases hξ : ξ ν
    · simp only [shiftCellSite, hξ, Bool.cond_false]
      linarith [cellVal_sq_le_cellEnergySq φ x (shiftCellParity ξ ν) ρ,
        cellEnergySq_nonneg φ (shiftSite4D x ν)]
    · simp only [shiftCellSite, hξ, Bool.cond_true]
      linarith [cellVal_sq_le_cellEnergySq φ (shiftSite4D x ν) (shiftCellParity ξ ν) ρ,
        cellEnergySq_nonneg φ x]
  have hpt : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 ≤
        16 * cellEnergySq φ x + 4 * (∑ ν : Fin 4, cellEnergySq φ (shiftSite4D x ν)) := by
    intro x ξ pq
    let u1 := cellVal φ x ξ pq.1.1
    let u2 := cellVal φ (shiftCellSite x ξ pq.1.1) (shiftCellParity ξ pq.1.1) pq.1.2
    let u3 := cellVal φ (shiftCellSite x ξ pq.1.2) (shiftCellParity ξ pq.1.2) pq.1.1
    let u4 := cellVal φ x ξ pq.1.2
    have h4sq : (u1 + u2 - u3 - u4) ^ 2 ≤ 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) := by
      nlinarith [sq_nonneg (u1 - u2), sq_nonneg (u1 + u3), sq_nonneg (u1 + u4),
        sq_nonneg (u2 + u3), sq_nonneg (u2 + u4), sq_nonneg (u3 - u4)]
    have hne12 : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
    have hs12 : cellEnergySq φ (shiftSite4D x pq.1.1) + cellEnergySq φ (shiftSite4D x pq.1.2) ≤
        ∑ ν : Fin 4, cellEnergySq φ (shiftSite4D x ν) :=
      calc cellEnergySq φ (shiftSite4D x pq.1.1) + cellEnergySq φ (shiftSite4D x pq.1.2)
          = ∑ ν ∈ ({pq.1.1, pq.1.2} : Finset (Fin 4)), cellEnergySq φ (shiftSite4D x ν) :=
            (Finset.sum_pair (f := fun ν ↦ cellEnergySq φ (shiftSite4D x ν)) hne12).symm
        _ ≤ ∑ ν : Fin 4, cellEnergySq φ (shiftSite4D x ν) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ cellEnergySq_nonneg φ _
    have hu1 : u1 ^ 2 ≤ cellEnergySq φ x := cellVal_sq_le_cellEnergySq φ x ξ pq.1.1
    have hu2 : u2 ^ 2 ≤ cellEnergySq φ x + cellEnergySq φ (shiftSite4D x pq.1.1) :=
      hshift_sq_le x ξ pq.1.1 pq.1.2
    have hu3 : u3 ^ 2 ≤ cellEnergySq φ x + cellEnergySq φ (shiftSite4D x pq.1.2) :=
      hshift_sq_le x ξ pq.1.2 pq.1.1
    have hu4 : u4 ^ 2 ≤ cellEnergySq φ x := cellVal_sq_le_cellEnergySq φ x ξ pq.1.2
    change (u1 + u2 - u3 - u4) ^ 2 ≤ _
    linarith
  have hcard_b : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hcard_pq : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  have hS_shift := (cellEnergySq_sum_and_shift φ).2
  calc (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2)
      ≤ ∑ x : Site4D Nc, ∑ _ξ : Fin 4 → Bool, ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (16 * cellEnergySq φ x + 4 * (∑ ν : Fin 4, cellEnergySq φ (shiftSite4D x ν))) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun ξ _ ↦
          Finset.sum_le_sum fun pq _ ↦ hpt x ξ pq
    _ = ∑ x : Site4D Nc,
          96 * (16 * cellEnergySq φ x + 4 * (∑ ν : Fin 4, cellEnergySq φ (shiftSite4D x ν))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Finset.sum_const, Finset.card_univ, hcard_b, hcard_pq, nsmul_eq_mul]
        ring
    _ = 1536 * (∑ x : Site4D Nc, cellEnergySq φ x) +
          384 * (∑ ν : Fin 4, ∑ x : Site4D Nc, cellEnergySq φ (shiftSite4D x ν)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        ring
    _ = 3072 * (∑ x : Site4D Nc, cellEnergySq φ x) := by
        simp_rw [hS_shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma cellStapledPath_sq_le {Nc : Fin 4 → ℕ}
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (μ : Fin 4)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (cellStapledPath φ (x, μ) η σ) ^ 2 ≤
      60 * cellEnergySq φ x + 40 * cellEnergySq φ (shiftSite4D x μ) := by
  have hcond_sq : ∀ (y : Site4D Nc) (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
      (bif b then cellVal φ y ζ ν else 0) ^ 2 ≤ cellEnergySq φ y := fun y b ζ ν ↦ by
    cases b
    · simp [cellEnergySq_nonneg φ y]
    · exact cellVal_sq_le_cellEnergySq φ y ζ ν
  let a1 := bif η (σ 0) then cellVal φ x (fun _ ↦ false) (σ 0) else 0
  let a2 := bif η (σ 1) then cellVal φ x (fwdMask1 η σ) (σ 1) else 0
  let a3 := bif η (σ 2) then cellVal φ x (fwdMask2 η σ) (σ 2) else 0
  let a4 := bif η (σ 3) then cellVal φ x (fwdMask3 η σ) (σ 3) else 0
  let a5 := cellVal φ x η μ
  let a6 := cellVal φ x (Function.update η μ true) μ
  let b1 := bif η (σ 0) then cellVal φ (shiftSite4D x μ) (fun _ ↦ false) (σ 0) else 0
  let b2 := bif η (σ 1) then cellVal φ (shiftSite4D x μ) (fwdMask1 η σ) (σ 1) else 0
  let b3 := bif η (σ 2) then cellVal φ (shiftSite4D x μ) (fwdMask2 η σ) (σ 2) else 0
  let b4 := bif η (σ 3) then cellVal φ (shiftSite4D x μ) (fwdMask3 η σ) (σ 3) else 0
  have hcs10 : ((a1 + a2 + a3 + a4) + (a5 + a6) - (b1 + b2 + b3 + b4)) ^ 2 ≤
      10 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 +
        b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
    have hsum0 : 0 ≤ (a1 - a2) ^ 2 + (a1 - a3) ^ 2 + (a1 - a4) ^ 2 + (a1 - a5) ^ 2 +
        (a1 - a6) ^ 2 + (a1 + b1) ^ 2 + (a1 + b2) ^ 2 + (a1 + b3) ^ 2 + (a1 + b4) ^ 2 +
        (a2 - a3) ^ 2 + (a2 - a4) ^ 2 + (a2 - a5) ^ 2 + (a2 - a6) ^ 2 +
        (a2 + b1) ^ 2 + (a2 + b2) ^ 2 + (a2 + b3) ^ 2 + (a2 + b4) ^ 2 +
        (a3 - a4) ^ 2 + (a3 - a5) ^ 2 + (a3 - a6) ^ 2 +
        (a3 + b1) ^ 2 + (a3 + b2) ^ 2 + (a3 + b3) ^ 2 + (a3 + b4) ^ 2 +
        (a4 - a5) ^ 2 + (a4 - a6) ^ 2 +
        (a4 + b1) ^ 2 + (a4 + b2) ^ 2 + (a4 + b3) ^ 2 + (a4 + b4) ^ 2 +
        (a5 - a6) ^ 2 + (a5 + b1) ^ 2 + (a5 + b2) ^ 2 + (a5 + b3) ^ 2 + (a5 + b4) ^ 2 +
        (a6 + b1) ^ 2 + (a6 + b2) ^ 2 + (a6 + b3) ^ 2 + (a6 + b4) ^ 2 +
        (b1 - b2) ^ 2 + (b1 - b3) ^ 2 + (b1 - b4) ^ 2 +
        (b2 - b3) ^ 2 + (b2 - b4) ^ 2 + (b3 - b4) ^ 2 := by positivity
    linarith
  change ((a1 + a2 + a3 + a4) + (a5 + a6) - (b1 + b2 + b3 + b4)) ^ 2 ≤ _
  linarith [hcond_sq x (η (σ 0)) (fun _ ↦ false) (σ 0),
    hcond_sq x (η (σ 1)) (fwdMask1 η σ) (σ 1),
    hcond_sq x (η (σ 2)) (fwdMask2 η σ) (σ 2),
    hcond_sq x (η (σ 3)) (fwdMask3 η σ) (σ 3),
    cellVal_sq_le_cellEnergySq φ x η μ,
    cellVal_sq_le_cellEnergySq φ x (Function.update η μ true) μ,
    hcond_sq (shiftSite4D x μ) (η (σ 0)) (fun _ ↦ false) (σ 0),
    hcond_sq (shiftSite4D x μ) (η (σ 1)) (fwdMask1 η σ) (σ 1),
    hcond_sq (shiftSite4D x μ) (η (σ 2)) (fwdMask2 η σ) (σ 2),
    hcond_sq (shiftSite4D x μ) (η (σ 3)) (fwdMask3 η σ) (σ 3)]

private lemma nonTreeHessMat_stap_sum_ub {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (∑ x : Site4D Nc, ∑ μ : Fin 4, (cellStapledAvg φ (x, μ)) ^ 2) ≤
      400 * (∑ x : Site4D Nc, cellEnergySq φ x) := by
  have havg_sq : ∀ (x : Site4D Nc) (μ : Fin 4),
      (cellStapledAvg φ (x, μ)) ^ 2 ≤
        60 * cellEnergySq φ x + 40 * cellEnergySq φ (shiftSite4D x μ) := by
    intro x μ
    have hcard_p : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    let P := faceOffsets4D μ ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    have h192 : (P.card : ℝ) = 192 := by
      dsimp [P]
      rw [Finset.card_product, card_faceOffsets4D μ, Finset.card_univ, hcard_p]
      norm_num
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ ↦ (1 : ℝ))
      (fun p ↦ cellStapledPath φ (x, μ) p.1 p.2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, h192] at hcs
    have hsum_prod : (∑ p ∈ P, cellStapledPath φ (x, μ) p.1 p.2) =
        ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4), cellStapledPath φ (x, μ) η σ :=
      Finset.sum_product _ _ _
    have hsum_sq_le : (∑ p ∈ P, (cellStapledPath φ (x, μ) p.1 p.2) ^ 2) ≤
        192 * (60 * cellEnergySq φ x + 40 * cellEnergySq φ (shiftSite4D x μ)) := by
      calc (∑ p ∈ P, (cellStapledPath φ (x, μ) p.1 p.2) ^ 2)
          ≤ ∑ _p ∈ P, (60 * cellEnergySq φ x + 40 * cellEnergySq φ (shiftSite4D x μ)) :=
            Finset.sum_le_sum fun p _ ↦ cellStapledPath_sq_le φ x μ p.1 p.2
        _ = 192 * (60 * cellEnergySq φ x + 40 * cellEnergySq φ (shiftSite4D x μ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, h192]
    unfold cellStapledAvg
    rw [mul_pow, ← hsum_prod]
    nlinarith
  have hS_shift := (cellEnergySq_sum_and_shift φ).2
  calc (∑ x : Site4D Nc, ∑ μ : Fin 4, (cellStapledAvg φ (x, μ)) ^ 2)
      ≤ ∑ x : Site4D Nc, ∑ μ : Fin 4,
          (60 * cellEnergySq φ x + 40 * cellEnergySq φ (shiftSite4D x μ)) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun μ _ ↦ havg_sq x μ
    _ = 240 * (∑ x : Site4D Nc, cellEnergySq φ x) +
          40 * (∑ μ : Fin 4, ∑ x : Site4D Nc, cellEnergySq φ (shiftSite4D x μ)) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        ring
    _ = 400 * (∑ x : Site4D Nc, cellEnergySq φ x) := by
        simp_rw [hS_shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Two-sided `Nc`-independent quadratic bounds on `nonTreeHessMat Nc a`. -/
theorem nonTreeHessMat_spectral_bounds
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 < a)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    nonTreeCoercivityConst a * (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) ≤
      quadFormMat (nonTreeHessMat Nc a) φ ∧
    quadFormMat (nonTreeHessMat Nc a) φ ≤
      nonTreeUpperConst a * (∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2) := by
  let Nf : Fin 4 → ℕ := fun μ ↦ 2 * Nc μ
  have : ∀ μ : Fin 4, NeZero (Nf μ) :=
    fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  have hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ := fun _ ↦ rfl
  let W : NonTreeLink4D Nc Nf → ℝ := φ ∘ (nonTreeCellEquiv hNf).symm
  have hφW : W ∘ nonTreeCellEquiv hNf = φ := by
    funext i; dsimp [W]; simp
  have hsum_eq : (∑ w : NonTreeLink4D Nc Nf, ‖W w‖ ^ 2) =
      ∑ i : Site4D Nc × CellNonTreeIdx, (φ i) ^ 2 := by
    rw [← Equiv.sum_comp (nonTreeCellEquiv hNf) (fun w ↦ ‖W w‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(W ∘ nonTreeCellEquiv hNf) i‖ ^ 2 = (φ i) ^ 2
    rw [hφW, Real.norm_eq_abs, sq_abs]
  have hlb_raw := nonTree_plaq_stapled_quadratic_coercive hNf ha W
  rw [hsum_eq, ← quadFormMat_nonTreeHessMat_eq_fine hNf a W, hφW] at hlb_raw
  refine ⟨hlb_raw, ?_⟩
  rw [quadFormMat_nonTreeHessMat_eq a φ, ← (cellEnergySq_sum_and_shift φ).1]
  unfold nonTreeUpperConst
  nlinarith [nonTreeHessMat_plaq_sum_ub φ,
    mul_le_mul_of_nonneg_left (nonTreeHessMat_stap_sum_ub φ) ha.le]

private lemma cellVal_single_eq_zero_of_site_ne {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    {i : Site4D Nc × CellNonTreeIdx} {y : Site4D Nc} (hne : y ≠ i.1)
    (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (Pi.single i 1) y ξ ρ = 0 := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · rw [dite_eq_left h, Pi.single_eq_of_ne (fun heq ↦ hne (congrArg Prod.fst heq))]
  · rw [dite_eq_right h]

private lemma shiftCellSite_mem_pair {Nc : Fin 4 → ℕ}
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftCellSite x ξ ν = x ∨ shiftCellSite x ξ ν = shiftSite4D x ν := by
  cases h : ξ ν <;> simp [shiftCellSite, h]

private lemma cellPlaqCoeff_eq_zero_unless {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (i : Site4D Nc × CellNonTreeIdx)
    (hx : i.1 ≠ x) (hμ : i.1 ≠ shiftSite4D x pq.1.1) (hν : i.1 ≠ shiftSite4D x pq.1.2) :
    cellPlaqCoeff Nc x ξ pq i = 0 := by
  have hm1 : shiftCellSite x ξ pq.1.1 ≠ i.1 := by
    rcases shiftCellSite_mem_pair x ξ pq.1.1 with h | h <;> (rw [h]; symm; assumption)
  have hm2 : shiftCellSite x ξ pq.1.2 ≠ i.1 := by
    rcases shiftCellSite_mem_pair x ξ pq.1.2 with h | h <;> (rw [h]; symm; assumption)
  unfold cellPlaqCoeff cellPlaqCurl
  rw [cellVal_single_eq_zero_of_site_ne hx.symm,
    cellVal_single_eq_zero_of_site_ne hm1,
    cellVal_single_eq_zero_of_site_ne hm2,
    cellVal_single_eq_zero_of_site_ne hx.symm]
  ring

private lemma cellFwdTrans_single_eq_zero_of_ne {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    {i : Site4D Nc × CellNonTreeIdx} {y : Site4D Nc} (hne : y ≠ i.1)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    cellFwdTrans (Pi.single i 1) y η σ = 0 := by
  have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
      (bif b then cellVal (Pi.single i 1) y ζ ν else 0) = 0 := by
    intro b ζ ν
    cases b
    · rfl
    · exact cellVal_single_eq_zero_of_site_ne hne ζ ν
  unfold cellFwdTrans
  rw [hc, hc, hc, hc]
  ring

private lemma cellStapledCoeff_eq_zero_unless {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    (x : Site4D Nc) (μ : Fin 4) (i : Site4D Nc × CellNonTreeIdx)
    (hx : i.1 ≠ x) (hμ : i.1 ≠ shiftSite4D x μ) :
    cellStapledCoeff Nc x μ i = 0 := by
  unfold cellStapledCoeff cellStapledAvg
  suffices hs : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      cellStapledPath (Pi.single i 1) (x, μ) η σ) = 0 by
    rw [hs, mul_zero]
  refine Finset.sum_eq_zero fun η _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  unfold cellStapledPath
  rw [cellFwdTrans_single_eq_zero_of_ne hx.symm,
    cellFwdTrans_single_eq_zero_of_ne hμ.symm,
    cellVal_single_eq_zero_of_site_ne hx.symm,
    cellVal_single_eq_zero_of_site_ne hx.symm]
  ring

/-- The `3^4 = 81` nearest-neighbor coarse-cell offsets `delta : Fin 4 -> nnStepSet`. -/
def nnBoxOffsets4D : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 ↦ nnStepSet

private lemma site_offset_zero_one_of_three {Nc : Fin 4 → ℕ}
    {z x : Site4D Nc} {μ₁ μ₂ : Fin 4}
    (hz : z = x ∨ z = shiftSite4D x μ₁ ∨ z = shiftSite4D x μ₂) :
    ∃ u : Fin 4 → ℤ, (∀ ρ, u ρ = 0 ∨ u ρ = 1) ∧ z = fun ρ ↦ x ρ + (u ρ : ZMod (Nc ρ)) := by
  have hshift_eq : ∀ (y : Site4D Nc) (μ : Fin 4),
      shiftSite4D y μ = fun ρ ↦ y ρ + if ρ = μ then 1 else 0 := by
    intro y μ; funext ρ
    by_cases h : ρ = μ
    · subst h
      simp [shiftSite4D]
    · simp [shiftSite4D, h]
  rcases hz with rfl | rfl | rfl
  · exact ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, by funext ρ; simp⟩
  · refine ⟨fun ρ ↦ if ρ = μ₁ then 1 else 0, fun ρ ↦ by by_cases h : ρ = μ₁ <;> simp [h], ?_⟩
    rw [hshift_eq]; funext ρ
    by_cases h : ρ = μ₁ <;> simp [h]
  · refine ⟨fun ρ ↦ if ρ = μ₂ then 1 else 0, fun ρ ↦ by by_cases h : ρ = μ₂ <;> simp [h], ?_⟩
    rw [hshift_eq]; funext ρ
    by_cases h : ρ = μ₂ <;> simp [h]

private lemma exists_nnOffset_of_nonTreeCellTerm_ne_zero
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} {x : Site4D Nc}
    {i j : Site4D Nc × CellNonTreeIdx}
    (hne : nonTreeCellTerm Nc a x i j ≠ 0) :
    ∃ δ ∈ nnBoxOffsets4D, j.1 = fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ)) := by
  by_contra hnone
  apply hne
  unfold nonTreeCellTerm
  have hp0 : (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      cellPlaqCoeff Nc x ξ pq i * cellPlaqCoeff Nc x ξ pq j) = 0 := by
    refine Finset.sum_eq_zero fun ξ _ ↦ Finset.sum_eq_zero fun pq _ ↦ ?_
    by_cases hi : i.1 = x ∨ i.1 = shiftSite4D x pq.1.1 ∨ i.1 = shiftSite4D x pq.1.2
    · by_cases hj : j.1 = x ∨ j.1 = shiftSite4D x pq.1.1 ∨ j.1 = shiftSite4D x pq.1.2
      · exfalso
        obtain ⟨ui, hui01, hi_eq⟩ := site_offset_zero_one_of_three hi
        obtain ⟨uj, huj01, hj_eq⟩ := site_offset_zero_one_of_three hj
        refine hnone ⟨fun ρ ↦ uj ρ - ui ρ, ?_, ?_⟩
        · rw [nnBoxOffsets4D, Fintype.mem_piFinset]
          intro ρ
          simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton]
          rcases hui01 ρ with h1 | h1 <;> rcases huj01 ρ with h2 | h2 <;> omega
        · funext ρ; rw [hi_eq, hj_eq]; push_cast; ring
      · rcases not_or.mp hj with ⟨hj1, hj23⟩
        rcases not_or.mp hj23 with ⟨hj2, hj3⟩
        rw [cellPlaqCoeff_eq_zero_unless x ξ pq j hj1 hj2 hj3, mul_zero]
    · rcases not_or.mp hi with ⟨hi1, hi23⟩
      rcases not_or.mp hi23 with ⟨hi2, hi3⟩
      rw [cellPlaqCoeff_eq_zero_unless x ξ pq i hi1 hi2 hi3, zero_mul]
  have hs0 : (∑ μ : Fin 4, cellStapledCoeff Nc x μ i * cellStapledCoeff Nc x μ j) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases hi : i.1 = x ∨ i.1 = shiftSite4D x μ
    · by_cases hj : j.1 = x ∨ j.1 = shiftSite4D x μ
      · exfalso
        have hi3 : i.1 = x ∨ i.1 = shiftSite4D x μ ∨ i.1 = shiftSite4D x μ :=
          hi.imp_right Or.inl
        have hj3 : j.1 = x ∨ j.1 = shiftSite4D x μ ∨ j.1 = shiftSite4D x μ :=
          hj.imp_right Or.inl
        obtain ⟨ui, hui01, hi_eq⟩ := site_offset_zero_one_of_three hi3
        obtain ⟨uj, huj01, hj_eq⟩ := site_offset_zero_one_of_three hj3
        refine hnone ⟨fun ρ ↦ uj ρ - ui ρ, ?_, ?_⟩
        · rw [nnBoxOffsets4D, Fintype.mem_piFinset]
          intro ρ
          simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton]
          rcases hui01 ρ with h1 | h1 <;> rcases huj01 ρ with h2 | h2 <;> omega
        · funext ρ; rw [hi_eq, hj_eq]; push_cast; ring
      · rcases not_or.mp hj with ⟨hj1, hj2⟩
        rw [cellStapledCoeff_eq_zero_unless x μ j hj1 hj2, mul_zero]
    · rcases not_or.mp hi with ⟨hi1, hi2⟩
      rw [cellStapledCoeff_eq_zero_unless x μ i hi1 hi2, zero_mul]
  rw [hp0, hs0, mul_zero, add_zero]

private lemma nonTreeHessMat_eq_zero_unless_nnOffset
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    {i j : Site4D Nc × CellNonTreeIdx}
    (hne : nonTreeHessMat Nc a i j ≠ 0) :
    ∃ δ ∈ nnBoxOffsets4D, j.1 = fun ρ ↦ i.1 ρ + (δ ρ : ZMod (Nc ρ)) := by
  unfold nonTreeHessMat at hne
  simp only [Matrix.of_apply] at hne
  obtain ⟨x, _, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact exists_nnOffset_of_nonTreeCellTerm_ne_zero hx_ne

/-! ## Part A.3: Cyclic Block Realization, Doubled-Cover Log-Det Cancellation, & `L_wrap_min` -/

/-- Parametric coarse grid `(M, 2 L_c, 2 L_c, 2 L_c)` interpolating between `boxHalf4D L_c`
    (`M = L_c`) and `boxFull4D L_c` (`M = 2 * L_c`). -/
def coarseSliceBox (M L_c : ℕ) : Fin 4 → ℕ :=
  Fin.cons M (fun _ : Fin 3 ↦ 2 * L_c)

local instance instNeZeroCoarseSliceBoxZero (M L_c : ℕ) [NeZero M] :
    NeZero (coarseSliceBox M L_c 0) :=
  ⟨NeZero.ne M⟩

local instance instNeZeroCoarseSliceBox (M L_c : ℕ) [NeZero M] [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (coarseSliceBox M L_c μ) :=
  Fin.cases inferInstance (fun _ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩)

theorem coarseSliceBox_half_and_full (L_c : ℕ) :
    coarseSliceBox L_c L_c = boxHalf4D L_c ∧
    coarseSliceBox (2 * L_c) L_c = boxFull4D L_c := by
  constructor <;> (funext μ; fin_cases μ <;> rfl)

/-- Bundled spatial + intra-cell non-tree fiber `(Fin 3 -> ZMod (2 * L_c)) × CellNonTreeIdx`
    (`(2 L_c)^3 * 49 = 392 * L_c^3` degrees of freedom per temporal slice). -/
abbrev SpatialCellNonTree (L_c : ℕ) : Type :=
  (Fin 3 → ZMod (2 * L_c)) × CellNonTreeIdx

theorem card_spatialCellNonTree (L_c : ℕ) [NeZero L_c] :
    Fintype.card (SpatialCellNonTree L_c) = 392 * L_c ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card (2 * L_c), card_cellNonTreeIdx.1]
  ring

local instance instDecidableEqSliceIdx (M L_c : ℕ) :
    DecidableEq (ZMod M × SpatialCellNonTree L_c) :=
  instDecidableEqProd

/-- Canonical equivalence reindexing `Site4D (coarseSliceBox M L_c) × CellNonTreeIdx` by
    temporal slice `ZMod M` and spatial fiber `SpatialCellNonTree L_c`. -/
def sliceCellEquiv (M L_c : ℕ) :
    (ZMod M × SpatialCellNonTree L_c) ≃ (Site4D (coarseSliceBox M L_c) × CellNonTreeIdx) where
  toFun p := (Fin.cons p.1 p.2.1, p.2.2)
  invFun q := (q.1 0, (fun m : Fin 3 ↦ q.1 m.succ, q.2))
  left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by
    ext <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ by
    apply Prod.ext
    · funext μ; refine Fin.cases rfl (fun _ ↦ rfl) μ
    · rfl

/-- `nonTreeHessMat (coarseSliceBox M L_c) a` reindexed onto `ZMod M × SpatialCellNonTree L_c`. -/
def nonTreeSliceHessMat (M L_c : ℕ) [NeZero M] [NeZero L_c] (a : ℝ) :
    Matrix (ZMod M × SpatialCellNonTree L_c) (ZMod M × SpatialCellNonTree L_c) ℝ :=
  Matrix.reindex (sliceCellEquiv M L_c).symm (sliceCellEquiv M L_c).symm
    (nonTreeHessMat (coarseSliceBox M L_c) a)

theorem det_nonTreeSliceHessMat_add_mass_eq (M L_c : ℕ) [NeZero M] [NeZero L_c] (a β m : ℝ) :
    (β • nonTreeSliceHessMat M L_c a + m • (1 : Matrix (ZMod M × SpatialCellNonTree L_c)
      (ZMod M × SpatialCellNonTree L_c) ℝ)).det =
    (β • nonTreeHessMat (coarseSliceBox M L_c) a + m • 1).det := by
  have hre : β • nonTreeSliceHessMat M L_c a + m • 1 =
      Matrix.reindex (sliceCellEquiv M L_c).symm (sliceCellEquiv M L_c).symm
        (β • nonTreeHessMat (coarseSliceBox M L_c) a + m • 1) := by
    ext p q
    simp only [nonTreeSliceHessMat, Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rw [hre, Matrix.det_reindex_self]

/-- Midpoint eigenvalue scale `((beta * c_max + m) + (beta * c_min + m)) / 2`. -/
def nonTreeScaledMid (a β m : ℝ) : ℝ :=
  ((β * nonTreeUpperConst a + m) + (β * nonTreeCoercivityConst a + m)) / 2

/-- `L_c`-, `beta`-, and `m`-uniform spectral contraction factor
    `(nonTreeUpperConst a - nonTreeCoercivityConst a) /`
    `(nonTreeUpperConst a + nonTreeCoercivityConst a)`. -/
def nonTreeContractionFactor (a : ℝ) : ℝ :=
  (nonTreeUpperConst a - nonTreeCoercivityConst a) /
    (nonTreeUpperConst a + nonTreeCoercivityConst a)

theorem nonTreeContractionFactor_bounds {a : ℝ} (ha : 0 < a) :
    0 < nonTreeContractionFactor a ∧ nonTreeContractionFactor a < 1 := by
  have hc_pos := nonTreeCoercivityConst_pos ha
  obtain ⟨hlt, _⟩ := nonTreeCoercivity_lt_upperConst ha.le
  unfold nonTreeContractionFactor
  refine ⟨div_pos (sub_pos.mpr hlt) (by positivity), ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

theorem nonTreeScaledMid_pos {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m) :
    0 < nonTreeScaledMid a β m := by
  have hc_pos := nonTreeCoercivityConst_pos ha
  have hu_pos := (nonTreeCoercivity_lt_upperConst ha.le).2
  unfold nonTreeScaledMid
  nlinarith

/-- Explicit `M`-independent nearest-neighbor step block extracted at reference length `M = 4`. -/
def nonTreeCyclicStepBlock (L_c : ℕ) [NeZero L_c] (a β m : ℝ) (s : ℤ) :
    Matrix (SpatialCellNonTree L_c) (SpatialCellNonTree L_c) ℝ :=
  let c := nonTreeScaledMid a β m
  let H4 := β • nonTreeSliceHessMat 4 L_c a +
    m • (1 : Matrix (ZMod 4 × SpatialCellNonTree L_c) (ZMod 4 × SpatialCellNonTree L_c) ℝ)
  if s = 0 then
    1 - c⁻¹ • Matrix.of (fun α₁ α₂ ↦ H4 (0, α₁) (0, α₂))
  else if s = 1 then
    -(c⁻¹ • Matrix.of (fun α₁ α₂ ↦ H4 (0, α₁) (1, α₂)))
  else if s = -1 then
    -(c⁻¹ • Matrix.of (fun α₁ α₂ ↦ H4 (0, α₁) (-1, α₂)))
  else 0

private lemma shiftSite4D_add_vec {Nc : Fin 4 → ℕ} (x v : Site4D Nc) (ν : Fin 4) :
    shiftSite4D (x + v) ν = shiftSite4D x ν + v := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    unfold shiftSite4D
    simp only [Pi.add_apply, Function.update_self]
    ring
  · unfold shiftSite4D
    simp only [Pi.add_apply, Function.update_of_ne h]

private lemma shiftCellSite_add_vec {Nc : Fin 4 → ℕ} (x v : Site4D Nc)
    (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftCellSite (x + v) ξ ν = shiftCellSite x ξ ν + v := by
  cases h : ξ ν <;> simp [shiftCellSite, h, shiftSite4D_add_vec]

private lemma cellVal_single_shift_vec {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    (v : Site4D Nc) (i : Site4D Nc × CellNonTreeIdx)
    (z : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (Pi.single (i.1 + v, i.2) 1) (z + v) ξ ρ =
      cellVal (Pi.single i 1) z ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · simp only [h, ↓reduceDIte]
    by_cases heq : (z, (⟨(ξ, ρ), h⟩ : CellNonTreeIdx)) = i
    · have heq' : (z + v, (⟨(ξ, ρ), h⟩ : CellNonTreeIdx)) = (i.1 + v, i.2) := by
        rcases i with ⟨zi, ki⟩
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        rfl
      rw [heq', heq]
      simp
    · have hne' : (z + v, (⟨(ξ, ρ), h⟩ : CellNonTreeIdx)) ≠ (i.1 + v, i.2) := by
        intro h2
        apply heq
        rcases i with ⟨zi, ki⟩
        refine Prod.ext ?_ (Prod.ext_iff.mp h2).2
        exact add_right_cancel (Prod.ext_iff.mp h2).1
      rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne heq]
  · simp [h]

private lemma nonTreeCellTerm_shift_vec {Nc : Fin 4 → ℕ} [DecidableEq (Site4D Nc)]
    (a : ℝ) (v x : Site4D Nc) (i j : Site4D Nc × CellNonTreeIdx) :
    nonTreeCellTerm Nc a (x + v) (i.1 + v, i.2) (j.1 + v, j.2) =
      nonTreeCellTerm Nc a x i j := by
  have hp : ∀ (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
      (m : Site4D Nc × CellNonTreeIdx),
      cellPlaqCoeff Nc (x + v) ξ pq (m.1 + v, m.2) = cellPlaqCoeff Nc x ξ pq m := by
    intro ξ pq m
    unfold cellPlaqCoeff cellPlaqCurl
    rw [shiftCellSite_add_vec, shiftCellSite_add_vec,
      cellVal_single_shift_vec, cellVal_single_shift_vec,
      cellVal_single_shift_vec, cellVal_single_shift_vec]
  have hf : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
      (m : Site4D Nc × CellNonTreeIdx),
      cellFwdTrans (Pi.single (m.1 + v, m.2) 1) (z + v) η σ =
        cellFwdTrans (Pi.single m 1) z η σ := by
    intro z η σ m
    have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
        (bif b then cellVal (Pi.single (m.1 + v, m.2) 1) (z + v) ζ ν else 0) =
          (bif b then cellVal (Pi.single m 1) z ζ ν else 0) := by
      intro b ζ ν; cases b <;> simp [cellVal_single_shift_vec]
    unfold cellFwdTrans
    rw [hc, hc, hc, hc]
  have hs : ∀ (μ : Fin 4) (m : Site4D Nc × CellNonTreeIdx),
      cellStapledCoeff Nc (x + v) μ (m.1 + v, m.2) = cellStapledCoeff Nc x μ m := by
    intro μ m
    unfold cellStapledCoeff cellStapledAvg
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    unfold cellStapledPath
    dsimp only
    rw [shiftSite4D_add_vec, hf x η σ m, hf (shiftSite4D x μ) η σ m,
      cellVal_single_shift_vec, cellVal_single_shift_vec]
  unfold nonTreeCellTerm
  congr 1
  · refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [hp ξ pq i, hp ξ pq j]
  · congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hs μ i, hs μ j]

private lemma nonTreeSliceHessMat_time_shift (M L_c : ℕ) [NeZero M] [NeZero L_c] (a : ℝ)
    (t₁ t₂ : ZMod M) (α₁ α₂ : SpatialCellNonTree L_c) :
    nonTreeSliceHessMat M L_c a (t₁, α₁) (t₂, α₂) =
      nonTreeSliceHessMat M L_c a (0, α₁) (t₂ - t₁, α₂) := by
  unfold nonTreeSliceHessMat
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, sliceCellEquiv,
    Equiv.coe_fn_mk, nonTreeHessMat, Matrix.of_apply]
  let v : Site4D (coarseSliceBox M L_c) := Fin.cons (-t₁) 0
  have hi_v : Fin.cons (0 : ZMod M) α₁.1 = Fin.cons t₁ α₁.1 + v := by
    funext μ
    refine Fin.cases ?_ (fun m ↦ ?_) μ
    · exact (add_neg_cancel t₁).symm
    · exact (add_zero (α₁.1 m)).symm
  have hj_v : Fin.cons (t₂ - t₁) α₂.1 = Fin.cons t₂ α₂.1 + v := by
    funext μ
    refine Fin.cases ?_ (fun m ↦ ?_) μ
    · exact sub_eq_add_neg t₂ t₁
    · exact (add_zero (α₂.1 m)).symm
  rw [hi_v, hj_v]
  exact Fintype.sum_equiv (Equiv.addRight v) _ _ fun x ↦
    (nonTreeCellTerm_shift_vec a v x (Fin.cons t₁ α₁.1, α₁.2) (Fin.cons t₂ α₂.1, α₂.2)).symm

private lemma nonTreeSliceHessMat_zero_outside_nnStep
    {M L_c : ℕ} [NeZero M] [NeZero L_c] (a : ℝ)
    {d : ZMod M} (hd : ∀ s ∈ nnStepSet, d ≠ (s : ZMod M))
    (α₁ α₂ : SpatialCellNonTree L_c) :
    nonTreeSliceHessMat M L_c a (0, α₁) (d, α₂) = 0 := by
  by_contra hne
  unfold nonTreeSliceHessMat at hne
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at hne
  obtain ⟨δ, hδ, hj_eq⟩ := nonTreeHessMat_eq_zero_unless_nnOffset hne
  have hd0 := congrFun hj_eq 0
  simp only [sliceCellEquiv, Equiv.coe_fn_mk] at hd0
  change d = 0 + ((δ 0 : ℤ) : ZMod M) at hd0
  rw [zero_add] at hd0
  exact hd (δ 0) ((Fintype.mem_piFinset.mp hδ) 0) hd0

private lemma zmod_intCast_inj_on_nnStepSet {M : ℕ} (hM : 3 ≤ M)
    {s₁ s₂ : ℤ} (hs₁ : s₁ ∈ nnStepSet) (hs₂ : s₂ ∈ nnStepSet)
    (heq : (s₁ : ZMod M) = (s₂ : ZMod M)) :
    s₁ = s₂ := by
  have hdvd : (M : ℤ) ∣ (s₂ - s₁) := (ZMod.intCast_eq_intCast_iff_dvd_sub s₁ s₂ M).mp heq
  simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  by_contra hne
  obtain ⟨c, hc⟩ := hdvd
  have hM3 : (3 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hd_ne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd_le : s₂ - s₁ ≤ 2 := by omega
  have hd_ge : -2 ≤ s₂ - s₁ := by omega
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · have h2 : (M : ℤ) * c ≤ (M : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · rw [hc0, mul_zero] at hc
    exact hd_ne hc
  · have h2 : (M : ℤ) * 1 ≤ (M : ℤ) * c :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith

private def shiftSpatial3D {L_c : ℕ} (y : Fin 3 → ZMod (2 * L_c)) (ν : Fin 4) :
    Fin 3 → ZMod (2 * L_c) :=
  Fin.cases y (fun m ↦ Function.update y m (y m + 1)) ν

private lemma shiftSite4D_cons_eq {M L_c : ℕ} (t : ZMod M) (y : Fin 3 → ZMod (2 * L_c))
    (ν : Fin 4) :
    shiftSite4D (N := coarseSliceBox M L_c) (Fin.cons t y) ν =
      Fin.cons (t + if ν = 0 then 1 else 0) (shiftSpatial3D y ν) := by
  funext μ
  by_cases hμν : μ = ν
  · subst hμν
    rw [shiftSite4D, Function.update_self]
    refine Fin.cases ?_ (fun m ↦ ?_) μ
    · change t + 1 = t + if (0 : Fin 4) = 0 then 1 else 0
      rw [ite_eq_left rfl]
    · change y m + 1 = Function.update y m (y m + 1) m
      rw [Function.update_self]
  · rw [shiftSite4D, Function.update_of_ne hμν]
    revert hμν
    refine Fin.cases ?_ (fun m ↦ ?_) μ
    · intro h0
      change t = t + if ν = 0 then 1 else 0
      rw [ite_eq_right (fun h ↦ h0 h.symm), add_zero]
    · intro hm
      change y m = shiftSpatial3D y ν m
      revert hm
      refine Fin.cases ?_ (fun r ↦ ?_) ν
      · intro _
        rfl
      · intro hm
        change y m = Function.update y r (y r + 1) m
        rw [Function.update_of_ne (fun h ↦ hm (by rw [h]))]

private lemma cellVal_cons_nnStep_indep
    {M L_c : ℕ} (hM : 3 ≤ M) {u s : ℤ}
    (hu : u = -1 ∨ u = 0) (hs : s ∈ nnStepSet) {δ₀ : ℤ} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1)
    (yz : Fin 3 → ZMod (2 * L_c)) (α : SpatialCellNonTree L_c)
    (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (Nc := coarseSliceBox M L_c)
        (Pi.single (Fin.cons (s : ZMod M) α.1, α.2) 1)
        (Fin.cons (((u + δ₀ : ℤ) : ZMod M)) yz) ξ ρ =
      if h : isCellTreeLink (ξ, ρ) = false then
        if u + δ₀ = s ∧ yz = α.1 ∧ (⟨(ξ, ρ), h⟩ : CellNonTreeIdx) = α.2 then 1 else 0
      else 0 := by
  have hw_mem : u + δ₀ ∈ nnStepSet := by
    simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton]
    rcases hu with rfl | rfl <;> rcases hδ₀ with rfl | rfl <;> omega
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · simp only [h, ↓reduceDIte]
    have heq_iff :
        (((Fin.cons (((u + δ₀ : ℤ) : ZMod M)) yz : Site4D (coarseSliceBox M L_c)),
            (⟨(ξ, ρ), h⟩ : CellNonTreeIdx)) =
          ((Fin.cons (s : ZMod M) α.1 : Site4D (coarseSliceBox M L_c)), α.2)) ↔
        (u + δ₀ = s ∧ yz = α.1 ∧ (⟨(ξ, ρ), h⟩ : CellNonTreeIdx) = α.2) := by
      constructor
      · intro hp
        have hsite := (Prod.ext_iff.mp hp).1
        have hk := (Prod.ext_iff.mp hp).2
        have ht : ((u + δ₀ : ℤ) : ZMod M) = (s : ZMod M) := congrFun hsite 0
        have hy : yz = α.1 := by
          funext m
          exact congrFun hsite m.succ
        exact ⟨zmod_intCast_inj_on_nnStepSet hM hw_mem hs ht, hy, hk⟩
      · rintro ⟨h1, h2, h3⟩
        rw [h1, h2, h3]
    by_cases hcond : u + δ₀ = s ∧ yz = α.1 ∧ (⟨(ξ, ρ), h⟩ : CellNonTreeIdx) = α.2
    · rw [ite_eq_left hcond, heq_iff.mpr hcond, Pi.single_eq_same]
    · rw [ite_eq_right hcond, Pi.single_eq_of_ne (fun hp ↦ hcond (heq_iff.mp hp))]
  · simp [h]

private lemma cellPlaqCoeff_cons_indep_M
    {M L_c : ℕ} (hM : 3 ≤ M) {u s : ℤ}
    (hu : u = -1 ∨ u = 0) (hs : s ∈ nnStepSet)
    (y : Fin 3 → ZMod (2 * L_c)) (α : SpatialCellNonTree L_c)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    cellPlaqCoeff (coarseSliceBox M L_c) (Fin.cons (u : ZMod M) y) ξ pq
        (Fin.cons (s : ZMod M) α.1, α.2) =
      cellPlaqCoeff (coarseSliceBox 4 L_c) (Fin.cons (u : ZMod 4) y) ξ pq
        (Fin.cons (s : ZMod 4) α.1, α.2) := by
  have hM4 : 3 ≤ 4 := by decide
  have hval_eq : ∀ {δ₀ : ℤ} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1) (yz : Fin 3 → ZMod (2 * L_c))
      (ζ : Fin 4 → Bool) (ρ : Fin 4),
      cellVal (Nc := coarseSliceBox M L_c)
          (Pi.single (Fin.cons (s : ZMod M) α.1, α.2) 1)
          (Fin.cons (((u + δ₀ : ℤ) : ZMod M)) yz) ζ ρ =
        cellVal (Nc := coarseSliceBox 4 L_c)
          (Pi.single (Fin.cons (s : ZMod 4) α.1, α.2) 1)
          (Fin.cons (((u + δ₀ : ℤ) : ZMod 4)) yz) ζ ρ := by
    intro δ₀ hδ₀ yz ζ ρ
    rw [cellVal_cons_nnStep_indep hM hu hs hδ₀, cellVal_cons_nnStep_indep hM4 hu hs hδ₀]
  have hval0 : ∀ (ζ : Fin 4 → Bool) (ρ : Fin 4),
      cellVal (Nc := coarseSliceBox M L_c) (Pi.single (Fin.cons (s : ZMod M) α.1, α.2) 1)
          (Fin.cons (u : ZMod M) y) ζ ρ =
        cellVal (Nc := coarseSliceBox 4 L_c) (Pi.single (Fin.cons (s : ZMod 4) α.1, α.2) 1)
          (Fin.cons (u : ZMod 4) y) ζ ρ := by
    intro ζ ρ
    have h := hval_eq (δ₀ := 0) (Or.inl rfl) y ζ ρ
    rw [add_zero] at h
    exact h
  have hshiftCell : ∀ (N₀ : ℕ) (ν : Fin 4),
      shiftCellSite (Nc := coarseSliceBox N₀ L_c) (Fin.cons (u : ZMod N₀) y) ξ ν =
        Fin.cons (((u + (bif ξ ν then if ν = 0 then 1 else 0 else 0) : ℤ) : ZMod N₀))
          (bif ξ ν then shiftSpatial3D y ν else y : Fin 3 → ZMod (2 * L_c)) := by
    intro N₀ ν
    unfold shiftCellSite
    cases ξ ν
    · change (Fin.cons (u : ZMod N₀) y : Site4D (coarseSliceBox N₀ L_c)) =
        Fin.cons (((u + 0 : ℤ) : ZMod N₀)) y
      rw [add_zero]
    · change shiftSite4D (Fin.cons (u : ZMod N₀) y : Site4D (coarseSliceBox N₀ L_c)) ν =
        Fin.cons (((u + if ν = 0 then 1 else 0 : ℤ) : ZMod N₀)) (shiftSpatial3D y ν)
      rw [shiftSite4D_cons_eq]
      by_cases hν0 : ν = 0
      · rw [ite_eq_left hν0, ite_eq_left hν0, Int.cast_add, Int.cast_one]
      · rw [ite_eq_right hν0, ite_eq_right hν0, Int.cast_add, Int.cast_zero]
  have hd_01 : ∀ b : Bool, ∀ ν : Fin 4,
      (bif b then if ν = (0 : Fin 4) then (1 : ℤ) else 0 else 0) = 0 ∨
        (bif b then if ν = (0 : Fin 4) then (1 : ℤ) else 0 else 0) = 1 := by
    intro b ν; cases b <;> split_ifs <;> simp
  unfold cellPlaqCoeff cellPlaqCurl
  rw [hshiftCell M pq.1.1, hshiftCell M pq.1.2, hshiftCell 4 pq.1.1, hshiftCell 4 pq.1.2]
  rw [hval0, hval_eq (hd_01 _ _), hval_eq (hd_01 _ _), hval0]

private lemma cellStapledCoeff_cons_indep_M
    {M L_c : ℕ} (hM : 3 ≤ M) {u s : ℤ}
    (hu : u = -1 ∨ u = 0) (hs : s ∈ nnStepSet)
    (y : Fin 3 → ZMod (2 * L_c)) (α : SpatialCellNonTree L_c) (μ : Fin 4) :
    cellStapledCoeff (coarseSliceBox M L_c) (Fin.cons (u : ZMod M) y) μ
        (Fin.cons (s : ZMod M) α.1, α.2) =
      cellStapledCoeff (coarseSliceBox 4 L_c) (Fin.cons (u : ZMod 4) y) μ
        (Fin.cons (s : ZMod 4) α.1, α.2) := by
  have hM4 : 3 ≤ 4 := by decide
  have hval_eq : ∀ {δ₀ : ℤ} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1) (yz : Fin 3 → ZMod (2 * L_c))
      (ζ : Fin 4 → Bool) (ρ : Fin 4),
      cellVal (Nc := coarseSliceBox M L_c)
          (Pi.single (Fin.cons (s : ZMod M) α.1, α.2) 1)
          (Fin.cons (((u + δ₀ : ℤ) : ZMod M)) yz) ζ ρ =
        cellVal (Nc := coarseSliceBox 4 L_c)
          (Pi.single (Fin.cons (s : ZMod 4) α.1, α.2) 1)
          (Fin.cons (((u + δ₀ : ℤ) : ZMod 4)) yz) ζ ρ := by
    intro δ₀ hδ₀ yz ζ ρ
    rw [cellVal_cons_nnStep_indep hM hu hs hδ₀, cellVal_cons_nnStep_indep hM4 hu hs hδ₀]
  have hfwd_eq : ∀ {δ₀ : ℤ} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1) (yz : Fin 3 → ZMod (2 * L_c))
      (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      cellFwdTrans (Nc := coarseSliceBox M L_c)
          (Pi.single (Fin.cons (s : ZMod M) α.1, α.2) 1)
          (Fin.cons (((u + δ₀ : ℤ) : ZMod M)) yz) η σ =
        cellFwdTrans (Nc := coarseSliceBox 4 L_c)
          (Pi.single (Fin.cons (s : ZMod 4) α.1, α.2) 1)
          (Fin.cons (((u + δ₀ : ℤ) : ZMod 4)) yz) η σ := by
    intro δ₀ hδ₀ yz η σ
    have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
        (bif b then cellVal (Nc := coarseSliceBox M L_c)
            (Pi.single (Fin.cons (s : ZMod M) α.1, α.2) 1)
            (Fin.cons (((u + δ₀ : ℤ) : ZMod M)) yz) ζ ν else 0) =
          (bif b then cellVal (Nc := coarseSliceBox 4 L_c)
            (Pi.single (Fin.cons (s : ZMod 4) α.1, α.2) 1)
            (Fin.cons (((u + δ₀ : ℤ) : ZMod 4)) yz) ζ ν else 0) := by
      intro b ζ ν
      cases b
      · rfl
      · exact hval_eq hδ₀ yz ζ ν
    unfold cellFwdTrans
    rw [hc, hc, hc, hc]
  unfold cellStapledCoeff cellStapledAvg
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  unfold cellStapledPath
  dsimp only
  rw [shiftSite4D_cons_eq (u : ZMod M) y μ, shiftSite4D_cons_eq (u : ZMod 4) y μ]
  have h0 : (u : ZMod M) = (((u + 0 : ℤ) : ZMod M)) := by simp
  have h04 : (u : ZMod 4) = (((u + 0 : ℤ) : ZMod 4)) := by simp
  have h1M : (u : ZMod M) + (if μ = 0 then 1 else 0) =
      (((u + if μ = 0 then (1 : ℤ) else 0 : ℤ) : ZMod M)) := by split_ifs <;> simp
  have h14 : (u : ZMod 4) + (if μ = 0 then 1 else 0) =
      (((u + if μ = 0 then (1 : ℤ) else 0 : ℤ) : ZMod 4)) := by split_ifs <;> simp
  have hdμ : (if μ = (0 : Fin 4) then (1 : ℤ) else 0) = 0 ∨
      (if μ = (0 : Fin 4) then (1 : ℤ) else 0) = 1 := by split_ifs <;> simp
  rw [h1M, h14]
  conv_lhs => arg 1; arg 1; rw [h0]
  conv_lhs => arg 1; arg 2; arg 1; rw [h0]
  conv_lhs => arg 1; arg 2; arg 2; rw [h0]
  conv_rhs => arg 1; arg 1; rw [h04]
  conv_rhs => arg 1; arg 2; arg 1; rw [h04]
  conv_rhs => arg 1; arg 2; arg 2; rw [h04]
  rw [hfwd_eq (Or.inl rfl), hfwd_eq hdμ, hval_eq (Or.inl rfl), hval_eq (Or.inl rfl)]

private lemma nonTreeCellTerm_cons_indep_M
    {M L_c : ℕ} (hM : 3 ≤ M) (a : ℝ) {u s₁ s₂ : ℤ}
    (hu : u = -1 ∨ u = 0) (hs₁ : s₁ ∈ nnStepSet) (hs₂ : s₂ ∈ nnStepSet)
    (y : Fin 3 → ZMod (2 * L_c)) (α₁ α₂ : SpatialCellNonTree L_c) :
    nonTreeCellTerm (coarseSliceBox M L_c) a (Fin.cons (u : ZMod M) y)
        (Fin.cons (s₁ : ZMod M) α₁.1, α₁.2) (Fin.cons (s₂ : ZMod M) α₂.1, α₂.2) =
      nonTreeCellTerm (coarseSliceBox 4 L_c) a (Fin.cons (u : ZMod 4) y)
        (Fin.cons (s₁ : ZMod 4) α₁.1, α₁.2) (Fin.cons (s₂ : ZMod 4) α₂.1, α₂.2) := by
  unfold nonTreeCellTerm
  congr 1
  · refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
    rw [cellPlaqCoeff_cons_indep_M hM hu hs₁ y α₁ ξ pq,
      cellPlaqCoeff_cons_indep_M hM hu hs₂ y α₂ ξ pq]
  · congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [cellStapledCoeff_cons_indep_M hM hu hs₁ y α₁ μ,
      cellStapledCoeff_cons_indep_M hM hu hs₂ y α₂ μ]

private lemma nonTreeSliceHessMat_sum_two_slices
    {N₀ L_c : ℕ} [NeZero N₀] [NeZero L_c] (hN₀ : 3 ≤ N₀) (a : ℝ)
    (s : ℤ) (α₁ α₂ : SpatialCellNonTree L_c) :
    nonTreeSliceHessMat N₀ L_c a (0, α₁) ((s : ZMod N₀), α₂) =
      (∑ y : Fin 3 → ZMod (2 * L_c),
        nonTreeCellTerm (coarseSliceBox N₀ L_c) a (Fin.cons ((-1 : ℤ) : ZMod N₀) y)
          (Fin.cons 0 α₁.1, α₁.2) (Fin.cons (s : ZMod N₀) α₂.1, α₂.2)) +
      (∑ y : Fin 3 → ZMod (2 * L_c),
        nonTreeCellTerm (coarseSliceBox N₀ L_c) a (Fin.cons ((0 : ℤ) : ZMod N₀) y)
          (Fin.cons 0 α₁.1, α₁.2) (Fin.cons (s : ZMod N₀) α₂.1, α₂.2)) := by
  unfold nonTreeSliceHessMat
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, sliceCellEquiv,
    Equiv.coe_fn_mk, nonTreeHessMat, Matrix.of_apply]
  let siteSplit : (ZMod N₀ × (Fin 3 → ZMod (2 * L_c))) ≃ Site4D (coarseSliceBox N₀ L_c) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun x ↦ (x 0, fun m ↦ x m.succ)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by funext μ; exact Fin.cases rfl (fun _ ↦ rfl) μ }
  rw [← Equiv.sum_comp siteSplit, Fintype.sum_prod_type]
  have hne_neg1 : ((-1 : ℤ) : ZMod N₀) ≠ ((0 : ℤ) : ZMod N₀) := fun h ↦ by
    have := zmod_intCast_inj_on_nnStepSet hN₀ (by simp [nnStepSet]) (by simp [nnStepSet]) h
    omega
  have hzero_out : ∀ t : ZMod N₀,
      t ∉ ({((-1 : ℤ) : ZMod N₀), ((0 : ℤ) : ZMod N₀)} : Finset (ZMod N₀)) →
      (∑ y : Fin 3 → ZMod (2 * L_c),
        nonTreeCellTerm (coarseSliceBox N₀ L_c) a (siteSplit (t, y))
          (Fin.cons 0 α₁.1, α₁.2) (Fin.cons (s : ZMod N₀) α₂.1, α₂.2)) = 0 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Int.cast_neg, Int.cast_one,
      Int.cast_zero] at ht
    obtain ⟨ht_neg1, ht_0⟩ := ht
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    change nonTreeCellTerm (coarseSliceBox N₀ L_c) a (Fin.cons t y) _ _ = 0
    have hne0 : (Fin.cons (0 : ZMod N₀) α₁.1 : Site4D (coarseSliceBox N₀ L_c)) ≠ Fin.cons t y :=
      fun h ↦ ht_0 (congrFun h 0).symm
    have hne_sh : ∀ ν : Fin 4,
        (Fin.cons (0 : ZMod N₀) α₁.1 : Site4D (coarseSliceBox N₀ L_c)) ≠
          shiftSite4D (Fin.cons t y) ν := by
      intro ν h
      have h0 := congrFun h 0
      rw [shiftSite4D_cons_eq] at h0
      change (0 : ZMod N₀) = t + (if ν = 0 then 1 else 0) at h0
      by_cases hν0 : ν = 0
      · rw [ite_eq_left hν0] at h0
        exact ht_neg1 (by linear_combination -h0)
      · rw [ite_eq_right hν0, add_zero] at h0
        exact ht_0 h0.symm
    unfold nonTreeCellTerm
    have hp0 : (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        cellPlaqCoeff (coarseSliceBox N₀ L_c) (Fin.cons t y) ξ pq (Fin.cons 0 α₁.1, α₁.2) *
          cellPlaqCoeff (coarseSliceBox N₀ L_c) (Fin.cons t y) ξ pq
            (Fin.cons (s : ZMod N₀) α₂.1, α₂.2)) = 0 :=
      Finset.sum_eq_zero fun ξ _ ↦ Finset.sum_eq_zero fun pq _ ↦ by
        rw [cellPlaqCoeff_eq_zero_unless _ ξ pq _ hne0 (hne_sh pq.1.1) (hne_sh pq.1.2), zero_mul]
    have hs0 : (∑ μ : Fin 4,
        cellStapledCoeff (coarseSliceBox N₀ L_c) (Fin.cons t y) μ (Fin.cons 0 α₁.1, α₁.2) *
          cellStapledCoeff (coarseSliceBox N₀ L_c) (Fin.cons t y) μ
            (Fin.cons (s : ZMod N₀) α₂.1, α₂.2)) = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by
        rw [cellStapledCoeff_eq_zero_unless _ μ _ hne0 (hne_sh μ), zero_mul]
    rw [hp0, hs0, mul_zero, add_zero]
  refine Fintype.sum_eq_add _ _ hne_neg1 fun t ht ↦ hzero_out t ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ht

private lemma nonTreeSliceHessMat_nnStep_eq_M4
    {M L_c : ℕ} [NeZero M] [NeZero L_c] (hM : 3 ≤ M) (a : ℝ)
    {s : ℤ} (hs : s ∈ nnStepSet) (α₁ α₂ : SpatialCellNonTree L_c) :
    nonTreeSliceHessMat M L_c a (0, α₁) ((s : ZMod M), α₂) =
      nonTreeSliceHessMat 4 L_c a (0, α₁) ((s : ZMod 4), α₂) := by
  rw [nonTreeSliceHessMat_sum_two_slices hM a s α₁ α₂,
    nonTreeSliceHessMat_sum_two_slices (by decide : 3 ≤ 4) a s α₁ α₂]
  have h0_mem : (0 : ℤ) ∈ nnStepSet := by simp [nnStepSet]
  congr 1
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := nonTreeCellTerm_cons_indep_M hM a (Or.inl rfl) h0_mem hs y α₁ α₂
    rw [Int.cast_zero, Int.cast_zero] at h
    exact h
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := nonTreeCellTerm_cons_indep_M hM a (Or.inr rfl) h0_mem hs y α₁ α₂
    rw [Int.cast_zero, Int.cast_zero] at h ⊢
    exact h

private lemma nonTreeSliceHessMat_entry_of_nnStep
    {M L_c : ℕ} [NeZero M] [NeZero L_c] (hM : 3 ≤ M)
    {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m)
    {t₁ t₂ : ZMod M} (α₁ α₂ : SpatialCellNonTree L_c)
    {s₀ : ℤ} (hs₀ : s₀ ∈ nnStepSet) (ht₂_eq : t₂ = t₁ + (s₀ : ZMod M)) :
    β * nonTreeSliceHessMat M L_c a (0, α₁) (t₂ - t₁, α₂) +
      m * ((1 : Matrix (ZMod M × SpatialCellNonTree L_c)
        (ZMod M × SpatialCellNonTree L_c) ℝ) (t₁, α₁) (t₂, α₂)) =
    nonTreeScaledMid a β m *
      (((1 : Matrix (ZMod M × SpatialCellNonTree L_c)
          (ZMod M × SpatialCellNonTree L_c) ℝ) (t₁, α₁) (t₂, α₂)) -
        nonTreeCyclicStepBlock L_c a β m s₀ α₁ α₂) := by
  have hc_ne : nonTreeScaledMid a β m ≠ 0 := (nonTreeScaledMid_pos ha hβ hm).ne'
  have hdiff_eq : t₂ - t₁ = (s₀ : ZMod M) := by rw [ht₂_eq, add_sub_cancel_left]
  rw [hdiff_eq, nonTreeSliceHessMat_nnStep_eq_M4 hM a hs₀ α₁ α₂]
  simp only [nnStepSet, Finset.mem_insert, Finset.mem_singleton] at hs₀
  rcases hs₀ with rfl | rfl | rfl
  · have ht_ne : (t₁, α₁) ≠ (t₂, α₂) := by
      intro hp
      have ht_eq : t₁ = t₂ := (Prod.ext_iff.mp hp).1
      rw [ht₂_eq] at ht_eq
      have h01 : ((0 : ℤ) : ZMod M) = ((-1 : ℤ) : ZMod M) := by
        simpa using add_left_cancel (a := t₁) (b := 0) (c := ((-1 : ℤ) : ZMod M))
          (by simpa using ht_eq)
      have := zmod_intCast_inj_on_nnStepSet hM (by simp [nnStepSet]) (by simp [nnStepSet]) h01
      omega
    have h4_ne : ((0 : ZMod 4), α₁) ≠ ((-1 : ZMod 4), α₂) := by
      intro hp; exact absurd (Prod.ext_iff.mp hp).1 (by decide : ¬((0 : ZMod 4) = -1))
    have hblk : nonTreeCyclicStepBlock L_c a β m (-1) α₁ α₂ =
        -((nonTreeScaledMid a β m)⁻¹ * (β * nonTreeSliceHessMat 4 L_c a (0, α₁) (-1, α₂))) := by
      simp [nonTreeCyclicStepBlock, Matrix.one_apply_ne h4_ne]
    rw [hblk, Matrix.one_apply_ne ht_ne, Int.cast_neg, Int.cast_one]
    have hc : nonTreeScaledMid a β m * (nonTreeScaledMid a β m)⁻¹ = 1 := mul_inv_cancel₀ hc_ne
    linear_combination (-(β * nonTreeSliceHessMat 4 L_c a (0, α₁) (-1, α₂))) * hc
  · have ht : t₂ = t₁ := by rw [ht₂_eq, Int.cast_zero, add_zero]
    rw [ht]
    have hone_M : (1 : Matrix (ZMod M × SpatialCellNonTree L_c)
        (ZMod M × SpatialCellNonTree L_c) ℝ) (t₁, α₁) (t₁, α₂) =
        (1 : Matrix (SpatialCellNonTree L_c) (SpatialCellNonTree L_c) ℝ) α₁ α₂ := by
      by_cases hα : α₁ = α₂
      · subst hα
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne (fun h ↦ hα (Prod.ext_iff.mp h).2), Matrix.one_apply_ne hα]
    have hone_4 : (1 : Matrix (ZMod 4 × SpatialCellNonTree L_c)
        (ZMod 4 × SpatialCellNonTree L_c) ℝ) (0, α₁) (0, α₂) =
        (1 : Matrix (SpatialCellNonTree L_c) (SpatialCellNonTree L_c) ℝ) α₁ α₂ := by
      by_cases hα : α₁ = α₂
      · subst hα
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne (fun h ↦ hα (Prod.ext_iff.mp h).2), Matrix.one_apply_ne hα]
    have hblk : nonTreeCyclicStepBlock L_c a β m 0 α₁ α₂ =
        (1 : Matrix (SpatialCellNonTree L_c) (SpatialCellNonTree L_c) ℝ) α₁ α₂ -
          (nonTreeScaledMid a β m)⁻¹ * (β * nonTreeSliceHessMat 4 L_c a (0, α₁) (0, α₂) +
            m * (1 : Matrix (SpatialCellNonTree L_c) (SpatialCellNonTree L_c) ℝ) α₁ α₂) := by
      simp [nonTreeCyclicStepBlock, hone_4]
    rw [hblk, hone_M, Int.cast_zero]
    have hc : nonTreeScaledMid a β m * (nonTreeScaledMid a β m)⁻¹ = 1 := mul_inv_cancel₀ hc_ne
    linear_combination (-(β * nonTreeSliceHessMat 4 L_c a (0, α₁) (0, α₂) +
      m * (1 : Matrix (SpatialCellNonTree L_c) (SpatialCellNonTree L_c) ℝ) α₁ α₂)) * hc
  · have ht_ne : (t₁, α₁) ≠ (t₂, α₂) := by
      intro hp
      have ht_eq : t₁ = t₂ := (Prod.ext_iff.mp hp).1
      rw [ht₂_eq] at ht_eq
      have h01 : ((0 : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
        simpa using add_left_cancel (a := t₁) (b := 0) (c := ((1 : ℤ) : ZMod M))
          (by simpa using ht_eq)
      have := zmod_intCast_inj_on_nnStepSet hM (by simp [nnStepSet]) (by simp [nnStepSet]) h01
      omega
    have h4_ne : ((0 : ZMod 4), α₁) ≠ ((1 : ZMod 4), α₂) := by
      intro hp; exact absurd (Prod.ext_iff.mp hp).1 (by decide : ¬((0 : ZMod 4) = 1))
    have hblk : nonTreeCyclicStepBlock L_c a β m 1 α₁ α₂ =
        -((nonTreeScaledMid a β m)⁻¹ * (β * nonTreeSliceHessMat 4 L_c a (0, α₁) (1, α₂))) := by
      simp [nonTreeCyclicStepBlock, Matrix.one_apply_ne h4_ne]
    rw [hblk, Matrix.one_apply_ne ht_ne, Int.cast_one]
    have hc : nonTreeScaledMid a β m * (nonTreeScaledMid a β m)⁻¹ = 1 := mul_inv_cancel₀ hc_ne
    linear_combination (-(β * nonTreeSliceHessMat 4 L_c a (0, α₁) (1, α₂))) * hc

/-- Exact cyclic-block identity for `β • nonTreeSliceHessMat M L_c a + m • 1` at all `M >= 3`. -/
theorem nonTreeSliceHessMat_eq_cyclicLocalMat
    {M L_c : ℕ} [NeZero M] [NeZero L_c] (hM : 3 ≤ M)
    {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m) :
    β • nonTreeSliceHessMat M L_c a +
        m • (1 : Matrix (ZMod M × SpatialCellNonTree L_c) (ZMod M × SpatialCellNonTree L_c) ℝ) =
      nonTreeScaledMid a β m •
        ((1 : Matrix (ZMod M × SpatialCellNonTree L_c) (ZMod M × SpatialCellNonTree L_c) ℝ) -
          cyclicLocalMat M (nonTreeCyclicStepBlock L_c a β m)) := by
  ext ⟨t₁, α₁⟩ ⟨t₂, α₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    cyclicLocalMat, Matrix.of_apply]
  rw [nonTreeSliceHessMat_time_shift M L_c a t₁ t₂ α₁ α₂]
  by_cases hex : ∃ s ∈ nnStepSet, t₂ = t₁ + (s : ZMod M)
  · rcases hex with ⟨s₀, hs₀, ht₂_eq⟩
    have hsum_single :
        (∑ s ∈ nnStepSet,
          if t₂ = t₁ + (s : ZMod M) then
            nonTreeCyclicStepBlock L_c a β m s α₁ α₂
          else 0) =
        nonTreeCyclicStepBlock L_c a β m s₀ α₁ α₂ := by
      rw [Finset.sum_eq_single s₀]
      · simp [ht₂_eq]
      · intro s hs hs_ne
        have hne_t : t₂ ≠ t₁ + (s : ZMod M) := by
          intro h2
          rw [ht₂_eq] at h2
          exact hs_ne (zmod_intCast_inj_on_nnStepSet hM hs hs₀ (add_left_cancel h2).symm)
        simp [hne_t]
      · intro hnot; exact absurd hs₀ hnot
    rw [hsum_single]
    exact nonTreeSliceHessMat_entry_of_nnStep hM ha hβ hm α₁ α₂ hs₀ ht₂_eq
  · have hno_s : ∀ s ∈ nnStepSet, t₂ - t₁ ≠ (s : ZMod M) := by
      intro s hs hds
      exact hex ⟨s, hs, by linear_combination hds⟩
    have ht_ne : (t₁, α₁) ≠ (t₂, α₂) := by
      intro hp
      have ht_eq : t₁ = t₂ := (Prod.ext_iff.mp hp).1
      exact hex ⟨0, by simp [nnStepSet], by simp [ht_eq]⟩
    have hsum0 : (∑ s ∈ nnStepSet,
        if t₂ = t₁ + (s : ZMod M) then
          nonTreeCyclicStepBlock L_c a β m s α₁ α₂
        else 0) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hne : t₂ ≠ t₁ + (s : ZMod M) := fun ht2 ↦ hex ⟨s, hs, ht2⟩
        simp [hne]
    rw [nonTreeSliceHessMat_zero_outside_nnStep a hno_s α₁ α₂, hsum0,
      Matrix.one_apply_ne ht_ne]
    ring

private lemma eigenvalues_cyclicLocalMat_le_of_quad_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H T : Matrix ι ι ℝ} (hT : T.IsHermitian)
    {c_min c_max : ℝ} (hc_min : 0 < c_min) (hle : c_min ≤ c_max)
    (hHT : H = ((c_max + c_min) / 2) • (1 - T))
    (hlo : ∀ v : ι → ℝ, c_min * (∑ j : ι, (v j) ^ 2) ≤ quadFormMat H v)
    (hhi : ∀ v : ι → ℝ, quadFormMat H v ≤ c_max * (∑ j : ι, (v j) ^ 2)) :
    ∀ i : ι, |hT.eigenvalues i| ≤ (c_max - c_min) / (c_max + c_min) := by
  obtain ⟨U, hU1, _, hspec⟩ := Aperanton.ClusterTrace.spectral_data T hT
  have hTU : T * U = U * Matrix.diagonal hT.eigenvalues := by
    calc T * U = (U * Matrix.diagonal hT.eigenvalues * Uᴴ) * U := by rw [← hspec]
      _ = U * Matrix.diagonal hT.eigenvalues * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hT.eigenvalues := by rw [hU1, Matrix.mul_one]
  intro i
  let u : ι → ℝ := fun p ↦ U p i
  have hu_norm : (∑ p : ι, (u p) ^ 2) = 1 := by
    have hdiag := congrFun (congrFun hU1 i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.one_apply_eq] at hdiag
    simpa [u, sq] using hdiag
  have hTu : ∀ p : ι, (∑ r : ι, T p r * u r) = hT.eigenvalues i * u p := by
    intro p
    have hpi := congrFun (congrFun hTU p) i
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at hpi
    exact hpi.trans (mul_comm _ _)
  set c := (c_max + c_min) / 2
  have hquad_u : quadFormMat H u = c * (1 - hT.eigenvalues i) := by
    rw [hHT]
    unfold quadFormMat
    have hrow : ∀ p : ι, (∑ r : ι, u p * ((c • (1 - T)) p r) * u r) =
        c * ((u p) ^ 2 - hT.eigenvalues i * (u p) ^ 2) := by
      intro p
      have h1 : (∑ r : ι, u p * ((c • (1 - T)) p r) * u r) =
          c * u p * ((∑ r : ι, if p = r then u r else 0) - ∑ r : ι, T p r * u r) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, hTu p]
      ring
    simp_rw [hrow, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm]
    ring
  have h1 := hlo u
  have h2 := hhi u
  rw [hu_norm, mul_one, hquad_u] at h1 h2
  have hsum_pos : 0 < c_max + c_min := by linarith
  rw [abs_le]
  dsimp [c] at h1 h2
  constructor
  · rw [← neg_div, div_le_iff₀ hsum_pos]
    linarith
  · rw [le_div_iff₀ hsum_pos]
    linarith

private lemma quadFormMat_eq_dotProduct_mulVec_weld {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat Q v = dotProduct v (Q.mulVec v) := by
  unfold quadFormMat
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quadFormMat_smul_add_one {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (β m : ℝ) (v : I → ℝ) :
    quadFormMat (β • H + m • 1) v = β * quadFormMat H v + m * ∑ i : I, (v i) ^ 2 := by
  rw [quadFormMat_eq_dotProduct_mulVec_weld, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← quadFormMat_eq_dotProduct_mulVec_weld]
  congr 2
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm

private lemma nonTreeSliceHessMat_add_mass_hermitian
    (M L_c : ℕ) [NeZero M] [NeZero L_c] (a β m : ℝ) :
    (β • nonTreeSliceHessMat M L_c a +
      m • (1 : Matrix (ZMod M × SpatialCellNonTree L_c)
        (ZMod M × SpatialCellNonTree L_c) ℝ)).IsHermitian := by
  ext p q
  have hbase := congrFun (congrFun (nonTreeHessMat_isHermitian (coarseSliceBox M L_c) a)
    (sliceCellEquiv M L_c q)) (sliceCellEquiv M L_c p)
  simp only [Matrix.conjTranspose_apply, star_trivial] at hbase
  simp only [nonTreeSliceHessMat, Matrix.conjTranspose_apply, star_trivial,
    Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.one_apply, smul_eq_mul]
  rw [hbase]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : q ≠ p := Ne.symm hpq
    simp [hpq, hqp]

/-- Symmetry (`IsHermitian`) and uniform `< 1` spectral contraction of `cyclicLocalMat`. -/
theorem nonTreeCyclicLocalMat_hermitian_and_eigenvalues_le
    {M L_c : ℕ} [NeZero M] [NeZero L_c] (hM : 3 ≤ M)
    {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m) :
    ∃ hT : (cyclicLocalMat M (nonTreeCyclicStepBlock L_c a β m)).IsHermitian,
      ∀ i : ZMod M × SpatialCellNonTree L_c,
        |hT.eigenvalues i| ≤ nonTreeContractionFactor a := by
  have hc_mid_pos := nonTreeScaledMid_pos ha hβ hm
  have hid := nonTreeSliceHessMat_eq_cyclicLocalMat (L_c := L_c) hM ha hβ hm
  set H := β • nonTreeSliceHessMat M L_c a +
    m • (1 : Matrix (ZMod M × SpatialCellNonTree L_c) (ZMod M × SpatialCellNonTree L_c) ℝ)
  set T := cyclicLocalMat M (nonTreeCyclicStepBlock L_c a β m)
  have hT_eq : T = 1 - (nonTreeScaledMid a β m)⁻¹ • H := by
    have h1 : (nonTreeScaledMid a β m)⁻¹ • H = 1 - T := by
      rw [hid, inv_smul_smul₀ hc_mid_pos.ne']
    ext p q
    have hpq := congrFun (congrFun h1 p) q
    simp only [Matrix.sub_apply] at hpq ⊢
    linarith
  have hH_sym : H.IsHermitian := nonTreeSliceHessMat_add_mass_hermitian M L_c a β m
  have hT_herm : T.IsHermitian := by
    rw [hT_eq]
    refine Matrix.IsHermitian.ext fun p q ↦ ?_
    have hpq := congrFun (congrFun hH_sym q) p
    simp only [Matrix.conjTranspose_apply, star_trivial] at hpq
    simp only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hpq]
    by_cases he : p = q
    · subst he
      rfl
    · rw [Matrix.one_apply_ne he, Matrix.one_apply_ne (Ne.symm he)]
  refine ⟨hT_herm, ?_⟩
  let c_min := β * nonTreeCoercivityConst a + m
  let c_max := β * nonTreeUpperConst a + m
  have hc_pos := nonTreeCoercivityConst_pos ha
  obtain ⟨hlt, _⟩ := nonTreeCoercivity_lt_upperConst ha.le
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hle_c : c_min ≤ c_max := by dsimp [c_min, c_max]; nlinarith
  have hquad_H : ∀ v : ZMod M × SpatialCellNonTree L_c → ℝ,
      quadFormMat H v =
        β * quadFormMat (nonTreeHessMat (coarseSliceBox M L_c) a)
            (v ∘ (sliceCellEquiv M L_c).symm) +
          m * (∑ p : ZMod M × SpatialCellNonTree L_c, (v p) ^ 2) := by
    intro v
    have hbase : quadFormMat (nonTreeSliceHessMat M L_c a) v =
        quadFormMat (nonTreeHessMat (coarseSliceBox M L_c) a)
          (v ∘ (sliceCellEquiv M L_c).symm) := by
      unfold quadFormMat nonTreeSliceHessMat
      rw [← Equiv.sum_comp (sliceCellEquiv M L_c)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Equiv.sum_comp (sliceCellEquiv M L_c)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [quadFormMat_smul_add_one (nonTreeSliceHessMat M L_c a) β m v, hbase]
  have hv_norm : ∀ v : ZMod M × SpatialCellNonTree L_c → ℝ,
      (∑ r : Site4D (coarseSliceBox M L_c) × CellNonTreeIdx,
        ((v ∘ (sliceCellEquiv M L_c).symm) r) ^ 2) =
      ∑ p : ZMod M × SpatialCellNonTree L_c, (v p) ^ 2 := by
    intro v
    rw [← Equiv.sum_comp (sliceCellEquiv M L_c)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have heig_m := eigenvalues_cyclicLocalMat_le_of_quad_bounds hT_herm hc_min_pos hle_c hid
    (fun v ↦ by
      rw [hquad_H v]
      have hlb := mul_le_mul_of_nonneg_left
        (nonTreeHessMat_spectral_bounds ha (v ∘ (sliceCellEquiv M L_c).symm)).1 hβ.le
      rw [hv_norm v] at hlb; dsimp [c_min]; linarith)
    (fun v ↦ by
      rw [hquad_H v]
      have hub := mul_le_mul_of_nonneg_left
        (nonTreeHessMat_spectral_bounds ha (v ∘ (sliceCellEquiv M L_c).symm)).2 hβ.le
      rw [hv_norm v] at hub; dsimp [c_max]; linarith)
  have hquo_le : (c_max - c_min) / (c_max + c_min) ≤ nonTreeContractionFactor a := by
    unfold nonTreeContractionFactor
    have hd1 : 0 < c_max + c_min := by linarith
    have hd2 : 0 < nonTreeUpperConst a + nonTreeCoercivityConst a := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    dsimp [c_min, c_max]
    nlinarith [sub_pos.mpr hlt]
  exact fun i ↦ (heig_m i).trans hquo_le

private lemma det_nonTreeHess_add_mass_congr {N₁ N₂ : Fin 4 → ℕ}
    [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) (a β m : ℝ) :
    (β • nonTreeHessMat N₁ a + m • 1).det = (β • nonTreeHessMat N₂ a + m • 1).det := by
  subst h
  rfl

/-- Concrete 4D doubled-cover Gaussian log-determinant cancellation on `boxHalf4D` vs `boxFull4D`
    with zero unexhibited matrix parameters. -/
theorem doubled_cover_nonTreeHess_log_det_diff_le
    {L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) (d_G : ℕ)
    {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m) :
    0 < (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det ∧
    0 < (β • nonTreeHessMat (boxFull4D L_c) a + m • 1).det ∧
    |(d_G : ℝ) *
        (2 * (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det) -
          (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxFull4D L_c) a + m • 1).det))| ≤
      784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
        (1 - nonTreeContractionFactor a) := by
  have h2Lc : 3 ≤ 2 * L_c := by omega
  obtain ⟨hq_pos, hq_lt1⟩ := nonTreeContractionFactor_bounds ha
  have hc_pos := nonTreeScaledMid_pos ha hβ hm
  obtain ⟨hTh, heig_h⟩ :=
    nonTreeCyclicLocalMat_hermitian_and_eigenvalues_le (L_c := L_c) hLc ha hβ hm
  obtain ⟨hTf, heig_f⟩ :=
    nonTreeCyclicLocalMat_hermitian_and_eigenvalues_le (L_c := L_c) h2Lc ha hβ hm
  have hbase := doubled_cover_log_det_diff_le
    (nonTreeCyclicStepBlock L_c a β m) hTh hTf hq_pos.le hq_lt1 heig_h heig_f hc_pos
  have hid_h := nonTreeSliceHessMat_eq_cyclicLocalMat (L_c := L_c) hLc ha hβ hm
  have hid_f := nonTreeSliceHessMat_eq_cyclicLocalMat (L_c := L_c) h2Lc ha hβ hm
  dsimp only at hbase
  rw [← hid_h, ← hid_f,
    det_nonTreeSliceHessMat_add_mass_eq L_c L_c a β m,
    det_nonTreeSliceHessMat_add_mass_eq (2 * L_c) L_c a β m] at hbase
  obtain ⟨hbh, hbf⟩ := coarseSliceBox_half_and_full L_c
  have hdet_h_eq : (β • nonTreeHessMat (coarseSliceBox L_c L_c) a + m • 1).det =
      (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det :=
    det_nonTreeHess_add_mass_congr hbh a β m
  have hdet_f_eq : (β • nonTreeHessMat (coarseSliceBox (2 * L_c) L_c) a + m • 1).det =
      (β • nonTreeHessMat (boxFull4D L_c) a + m • 1).det :=
    det_nonTreeHess_add_mass_congr hbf a β m
  rw [hdet_h_eq, hdet_f_eq] at hbase
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d_G)]
  have hmul := mul_le_mul_of_nonneg_left hbase.2.2 (Nat.cast_nonneg d_G)
  have hcard := card_spatialCellNonTree L_c
  calc (d_G : ℝ) *
        |2 * (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det) -
          -(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxFull4D L_c) a + m • 1).det|
      ≤ (d_G : ℝ) *
          (2 * (Fintype.card (SpatialCellNonTree L_c) : ℝ) *
            (nonTreeContractionFactor a) ^ L_c / (1 - nonTreeContractionFactor a)) := hmul
    _ = 784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
          (1 - nonTreeContractionFactor a) := by
        rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- Exponential decay to `0` as `L_c -> infinity` of the doubled-cover log-det wrapping bound. -/
theorem nonTreeHess_log_det_error_tendsto_zero (d_G : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun L_c : ℕ ↦
        784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
          (1 - nonTreeContractionFactor a))
      atTop (𝓝 0) := by
  obtain ⟨hq_pos, hq_lt1⟩ := nonTreeContractionFactor_bounds ha
  set q := nonTreeContractionFactor a
  let κ : ℝ := -Real.log q
  have hκ_pos : 0 < κ := neg_pos.mpr (Real.log_neg hq_pos hq_lt1)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  let C : ℝ := 784 * (d_G : ℝ) / (1 - q)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hquart := quartic_mul_exp_neg_tendsto_zero C hκ_pos
  refine squeeze_zero_norm' ?_ hquart
  filter_upwards [Filter.eventually_ge_atTop 1] with L_c hLc1
  have hLc_nn : (0 : ℝ) ≤ (L_c : ℝ) := Nat.cast_nonneg L_c
  have hLc_ge1 : (1 : ℝ) ≤ (L_c : ℝ) := by exact_mod_cast hLc1
  have hpow_le : (L_c : ℝ) ^ 3 ≤ (L_c : ℝ) ^ 4 := by
    have h := mul_nonneg (pow_nonneg hLc_nn 3) (sub_nonneg.mpr hLc_ge1)
    nlinarith [h]
  have hq_pow : q ^ L_c = Real.exp (-κ * (L_c : ℝ)) := by
    dsimp [κ]
    rw [neg_neg, Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity), hq_pow]
  have hlast : 0 ≤ C * (L_c : ℝ) ^ 4 * Real.exp (-κ * (L_c : ℝ)) := by positivity
  calc 784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * Real.exp (-κ * (L_c : ℝ)) / (1 - q)
      = C * (L_c : ℝ) ^ 3 * Real.exp (-κ * (L_c : ℝ)) := by dsimp [C]; ring
    _ ≤ C * (L_c : ℝ) ^ 4 * Real.exp (-κ * (L_c : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC_nn) (Real.exp_pos _).le
    _ ≤ 16 * (L_c : ℝ) ^ 4 * C * Real.exp (-κ * (L_c : ℝ)) := by linarith

/-- Curved non-abelian Haar enhancement (`killingRatio L / 48 > 0`) on any compact connected
    simple Lie group `(G, L)`. -/
theorem simpleLie_curved_nonTreeHess_log_det_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    let m_K := killingRatio L / 48
    0 < m_K ∧
    0 < (β • nonTreeHessMat (boxHalf4D L_c) a + m_K • 1).det ∧
    0 < (β • nonTreeHessMat (boxFull4D L_c) a + m_K • 1).det ∧
    |(PerturbativeUVDriftCone4D.lieDimOf G L : ℝ) *
        (2 * (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m_K • 1).det) -
          (-(1 / 2 : ℝ) * Real.log (β • nonTreeHessMat (boxFull4D L_c) a + m_K • 1).det))| ≤
      784 * (PerturbativeUVDriftCone4D.lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 *
          (nonTreeContractionFactor a) ^ L_c /
        (1 - nonTreeContractionFactor a) := by
  have hm_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
  obtain ⟨h1, h2, h3⟩ := doubled_cover_nonTreeHess_log_det_diff_le hLc
    (PerturbativeUVDriftCone4D.lieDimOf G L) ha hβ hm_pos.le
  exact ⟨hm_pos, h1, h2, h3⟩

private lemma exists_L_wrap_min_aux
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ N : ℕ, 512 ≤ N ∧ ∀ L_c : ℕ, N ≤ L_c →
      784 * (PerturbativeUVDriftCone4D.lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 *
          (nonTreeContractionFactor 1) ^ L_c /
        (1 - nonTreeContractionFactor 1) ≤ 1 / 5120 := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (nonTreeHess_log_det_error_tendsto_zero (PerturbativeUVDriftCone4D.lieDimOf G L) one_pos)
    (1 / 5120 : ℝ) (by norm_num)
  refine ⟨max 512 N₀, le_max_left 512 N₀, fun L_c hLc ↦ ?_⟩
  have hdist := hN₀ L_c ((le_max_right 512 N₀).trans hLc)
  rw [Real.dist_eq, sub_zero] at hdist
  exact (le_abs_self _).trans hdist.le

/-- Minimum coarse wrapping circumference `L_wrap_min G L >= 512` (`§5.4`) above which the
    unit-sharpness (`a = 1 = aBlockUV`) doubled-cover Gaussian log-determinant wrapping remainder
    is uniformly bounded by `1 / 5120`. -/
def L_wrap_min
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℕ :=
  Classical.choose (exists_L_wrap_min_aux G L)

/-- `512 <= L_wrap_min G L` and uniform `<= 1 / 5120` Gaussian log-det wrapping bound for all
    coarse sides `L_c >= L_wrap_min G L`. -/
theorem L_wrap_min_ge_512_and_gauss_wrap_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    512 ≤ L_wrap_min G L ∧
    ∀ L_c ≥ L_wrap_min G L,
      784 * (PerturbativeUVDriftCone4D.lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 *
          (nonTreeContractionFactor 1) ^ L_c /
        (1 - nonTreeContractionFactor 1) ≤ 1 / 5120 :=
  Classical.choose_spec (exists_L_wrap_min_aux G L)

/-! ## Part B (`MGF1`): Multi-Dimensional Correlated Gaussian Bochner Determinant Law -/

/-- Unnormalized multi-dimensional correlated Gaussian partition integral over `(I -> ℝ)`. -/
def multidimGaussZ {I : Type*} [Fintype I] (Q : Matrix I I ℝ) : ℝ :=
  ∫ v : I → ℝ, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)

private lemma orthogonal_abs_det_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) :
    |U.det| = 1 := by
  have hsq : U.det ^ 2 = 1 := by
    calc U.det ^ 2 = U.det * U.det := sq U.det
      _ = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
      _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
      _ = 1 := by rw [hUtU, Matrix.det_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · rw [h1, abs_one]
  · rw [hm1, abs_neg, abs_one]

/-- Orthogonal Lebesgue change-of-variables formula on `(I -> ℝ)`. -/
theorem integral_comp_orthogonal_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (g : (I → ℝ) → ℝ) :
    (∫ v : I → ℝ, g v) = ∫ u : I → ℝ, g (U.mulVec u) := by
  let f : (I → ℝ) →L[ℝ] (I → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' U)
  have hf_apply : ∀ u : I → ℝ, f u = U.mulVec u := fun u ↦ Matrix.toLin'_apply U u
  have hinj : Set.InjOn f Set.univ := by
    intro x _ y _ hxy
    have hmul : Uᵀ.mulVec (U.mulVec x) = Uᵀ.mulVec (U.mulVec y) :=
      congrArg Uᵀ.mulVec (by simpa [hf_apply] using hxy)
    simp only [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec] at hmul
    exact hmul
  have himg : f '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ⟨Uᵀ.mulVec y, Set.mem_univ _, ?_⟩
    rw [hf_apply, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hdet_f : LinearMap.det (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) = U.det := by
    change LinearMap.det (Matrix.toLin' U) = U.det
    exact LinearMap.det_toLin' U
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := Set.univ) (f := f) (f' := fun _ ↦ f)
    MeasurableSet.univ (fun _ _ ↦ f.hasFDerivAt.hasFDerivWithinAt) hinj g
  rw [himg, Measure.restrict_univ] at hcov
  rw [hcov]
  have habs : |f.det| = 1 := by
    change |LinearMap.det (f : (I → ℝ) →ₗ[ℝ] (I → ℝ))| = 1
    rw [hdet_f]
    exact orthogonal_abs_det_eq_one hUtU
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [habs, one_smul, hf_apply]

private lemma dotProduct_orthogonal_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (x y : I → ℝ) :
    dotProduct (U.mulVec x) (U.mulVec y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
    Matrix.one_mulVec]

private lemma quadFormMat_mulVec_spectral {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    quadFormMat (U * Matrix.diagonal lam * Uᵀ) (U.mulVec u) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  rw [quadFormMat_eq_dotProduct_mulVec_weld]
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (U * Matrix.diagonal lam).mulVec u := by rw [hUtU, Matrix.mul_one]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [hrhs, dotProduct_orthogonal_mulVec hUtU]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

private lemma gaussian_one_dim_std {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) = Real.sqrt (2 * Real.pi / c) := by
  have heq : (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * c * t ^ 2)) =
      fun t : ℝ ↦ Real.exp (-(c / 2) * t ^ 2) := by
    funext t
    congr 1
    ring
  rw [heq, integral_gaussian (c / 2)]
  congr 1
  field_simp [hc.ne']

private lemma gaussian_multidim_integrable_of_coercive {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v) :
    Integrable (fun v : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  have hdom : Integrable (fun v : I → ℝ ↦ ∏ i : I, Real.exp (-(c_min / 2) * (v i) ^ 2))
      volume :=
    Integrable.fintype_prod
      (f := fun _ : I ↦ fun t : ℝ ↦ Real.exp (-(c_min / 2) * t ^ 2))
      (μ := fun _ : I ↦ volume)
      (fun _ ↦ integrable_exp_neg_mul_sq (half_pos hc))
  have hcont_q : Continuous (fun v : I → ℝ ↦ quadFormMat Q v) := by
    unfold quadFormMat
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  have hcont : Continuous (fun v : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) :=
    Real.continuous_exp.comp (continuous_const.mul hcont_q)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  have hsum : (∑ i : I, -(c_min / 2) * (v i) ^ 2) =
      -(1 / 2 : ℝ) * (c_min * ∑ i : I, (v i) ^ 2) := by
    rw [← Finset.mul_sum]
    ring
  rw [hsum]
  exact Real.exp_le_exp.mpr (by linarith [hcoerc v])

/-- Exact multi-dimensional correlated Gaussian determinant law (`MGF1a`): for every finite `I`
    and symmetric coercive matrix `Q`, `0 < Q.det`, the Gaussian weight is Lebesgue integrable,
    and `multidimGaussZ Q = (sqrt(2 * pi))^{|I|} / sqrt(Q.det)`. -/
theorem gaussian_multidim_integral_eq_det {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v) :
    0 < Q.det ∧
    Integrable (fun v : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume ∧
    multidimGaussZ Q = (Real.sqrt (2 * Real.pi)) ^ (Fintype.card I) / Real.sqrt Q.det := by
  obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data Q hQ
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  set lam : I → ℝ := hQ.eigenvalues
  have hQ_diag : Q = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  have hlam_ge : ∀ i : I, c_min ≤ lam i := by
    intro i
    let ei : I → ℝ := Pi.single i 1
    have h1 := hcoerc (U.mulVec ei)
    rw [hQ_diag, quadFormMat_mulVec_spectral hUtU lam ei] at h1
    have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
      have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) =
          dotProduct (U.mulVec ei) (U.mulVec ei) := by
        unfold dotProduct
        exact Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, dotProduct_orthogonal_mulVec hUtU]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrhs : (∑ j : I, lam j * (ei j) ^ 2) = lam i := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hnorm, mul_one, hrhs] at h1
    exact h1
  have hlam_pos : ∀ i : I, 0 < lam i := fun i ↦ lt_of_lt_of_le hc (hlam_ge i)
  have hdet_eq : Q.det = ∏ i : I, lam i := by
    rw [hQ_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hU2 : U.det * U.det = 1 := by
      have h := congrArg Matrix.det hUtU
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    calc U.det * (∏ i : I, lam i) * U.det
        = (U.det * U.det) * (∏ i : I, lam i) := by ring
      _ = ∏ i : I, lam i := by rw [hU2, one_mul]
  have hdet_pos : 0 < Q.det := by
    rw [hdet_eq]
    exact Finset.prod_pos fun i _ ↦ hlam_pos i
  refine ⟨hdet_pos, gaussian_multidim_integrable_of_coercive Q hc hcoerc, ?_⟩
  unfold multidimGaussZ
  rw [integral_comp_orthogonal_mulVec hUtU hUUt]
  have hrew : (fun u : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (U.mulVec u))) =
      fun u : I → ℝ ↦ ∏ i : I, Real.exp (-(1 / 2 : ℝ) * lam i * (u i) ^ 2) := by
    funext u
    rw [hQ_diag, quadFormMat_mulVec_spectral hUtU lam u, Finset.mul_sum, ← Real.exp_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hfub : (∫ u : I → ℝ, ∏ i : I, Real.exp (-(1 / 2 : ℝ) * lam i * (u i) ^ 2)) =
      ∏ i : I, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * lam i * t ^ 2) :=
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (i : I) (t : ℝ) ↦ Real.exp (-(1 / 2 : ℝ) * lam i * t ^ 2))
  rw [hrew, hfub]
  have hprod_sqrt : (∏ i : I, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * lam i * t ^ 2)) =
      ∏ i : I, (Real.sqrt (2 * Real.pi) / Real.sqrt (lam i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gaussian_one_dim_std (hlam_pos i),
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [hprod_sqrt, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [hdet_eq, Real.sqrt_prod _ fun i _ ↦ (hlam_pos i).le]

/-- Exact cancellation of `(sqrt(2 * pi))^{|I|}` in the doubled-cover Gaussian swap combination
    (`MGF1b`). -/
theorem gaussian_multidim_swap_ratio_eq_log_det_diff
    {I_h I_f : Type*} [Fintype I_h] [DecidableEq I_h] [Fintype I_f] [DecidableEq I_f]
    (hcard : Fintype.card I_f = 2 * Fintype.card I_h)
    (Q_h : Matrix I_h I_h ℝ) (hQh : Q_h.IsHermitian)
    (Q_f : Matrix I_f I_f ℝ) (hQf : Q_f.IsHermitian)
    {c_min : ℝ} (hc : 0 < c_min)
    (hco_h : ∀ v : I_h → ℝ, c_min * (∑ i : I_h, (v i) ^ 2) ≤ quadFormMat Q_h v)
    (hco_f : ∀ w : I_f → ℝ, c_min * (∑ j : I_f, (w j) ^ 2) ≤ quadFormMat Q_f w) :
    0 < multidimGaussZ Q_h ∧
    0 < multidimGaussZ Q_f ∧
    2 * Real.log (multidimGaussZ Q_h) - Real.log (multidimGaussZ Q_f) =
      2 * (-(1 / 2 : ℝ) * Real.log Q_h.det) - (-(1 / 2 : ℝ) * Real.log Q_f.det) := by
  obtain ⟨hd_h, -, hz_h⟩ := gaussian_multidim_integral_eq_det Q_h hQh hc hco_h
  obtain ⟨hd_f, -, hz_f⟩ := gaussian_multidim_integral_eq_det Q_f hQf hc hco_f
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hzh_pos : 0 < multidimGaussZ Q_h := by
    rw [hz_h]
    exact div_pos (pow_pos h2pi_pos _) (Real.sqrt_pos.mpr hd_h)
  have hzf_pos : 0 < multidimGaussZ Q_f := by
    rw [hz_f]
    exact div_pos (pow_pos h2pi_pos _) (Real.sqrt_pos.mpr hd_f)
  refine ⟨hzh_pos, hzf_pos, ?_⟩
  rw [hz_h, hz_f,
    Real.log_div (pow_pos h2pi_pos _).ne' (Real.sqrt_pos.mpr hd_h).ne',
    Real.log_div (pow_pos h2pi_pos _).ne' (Real.sqrt_pos.mpr hd_f).ne',
    Real.log_pow, Real.log_pow, hcard,
    Real.log_sqrt hd_h.le, Real.log_sqrt hd_f.le]
  push_cast
  ring

private lemma card_site_boxFull_eq_two_mul {L_c : ℕ} [NeZero L_c] :
    Fintype.card (Site4D (boxFull4D L_c) × CellNonTreeIdx) =
      2 * Fintype.card (Site4D (boxHalf4D L_c) × CellNonTreeIdx) := by
  have heq : (Bool × Site4D (boxHalf4D L_c)) × CellNonTreeIdx ≃
      Site4D (boxFull4D L_c) × CellNonTreeIdx :=
    Equiv.prodCongrLeft fun _ ↦ sheetSiteEquiv L_c
  rw [← Fintype.card_congr heq, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, mul_assoc]

/-- Multi-color `49 |Nc| × d_G` Lebesgue Bochner intra-block fibre Gaussian partition function. -/
def nonTreeBochnerGaussZ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (d_G : ℕ) (a β m : ℝ) : ℝ :=
  ∫ ξ : Fin d_G → (Site4D Nc × CellNonTreeIdx → ℝ),
    Real.exp (-(1 / 2 : ℝ) *
      ∑ c : Fin d_G, quadFormMat (β • nonTreeHessMat Nc a + m • 1) (ξ c))

/-- Concrete `49 |Nc| d_G` Lebesgue Bochner Gaussian swap-defect decay (`MGF1c`). -/
theorem concrete_nonTreeHess_bochner_swap_le
    {L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) (d_G : ℕ)
    {a β m : ℝ} (ha : 0 < a) (hβ : 0 < β) (hm : 0 ≤ m) :
    0 < nonTreeBochnerGaussZ (boxHalf4D L_c) d_G a β m ∧
    0 < nonTreeBochnerGaussZ (boxFull4D L_c) d_G a β m ∧
    |2 * Real.log (nonTreeBochnerGaussZ (boxHalf4D L_c) d_G a β m) -
        Real.log (nonTreeBochnerGaussZ (boxFull4D L_c) d_G a β m)| ≤
      784 * (d_G : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
        (1 - nonTreeContractionFactor a) := by
  have hc0 : 0 < β * nonTreeCoercivityConst a + m := by
    have := nonTreeCoercivityConst_pos ha
    positivity
  have hBochner_pow : ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      nonTreeBochnerGaussZ Nc d_G a β m =
        (multidimGaussZ (β • nonTreeHessMat Nc a + m • 1)) ^ d_G := by
    intro Nc _
    unfold nonTreeBochnerGaussZ multidimGaussZ
    have hprod_rew :
        (fun ξ : Fin d_G → (Site4D Nc × CellNonTreeIdx → ℝ) ↦
          Real.exp (-(1 / 2 : ℝ) *
            ∑ c : Fin d_G, quadFormMat (β • nonTreeHessMat Nc a + m • 1) (ξ c))) =
        fun ξ ↦ ∏ c : Fin d_G,
          Real.exp (-(1 / 2 : ℝ) * quadFormMat (β • nonTreeHessMat Nc a + m • 1) (ξ c)) := by
      funext ξ
      rw [Finset.mul_sum, ← Real.exp_sum]
    have hpow := MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin d_G)
      (fun v : Site4D Nc × CellNonTreeIdx → ℝ ↦
        Real.exp (-(1 / 2 : ℝ) * quadFormMat (β • nonTreeHessMat Nc a + m • 1) v))
    rw [Fintype.card_fin] at hpow
    rw [hprod_rew]
    exact hpow
  have hQ_herm : ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      (β • nonTreeHessMat Nc a + m • (1 : Matrix (Site4D Nc × CellNonTreeIdx)
        (Site4D Nc × CellNonTreeIdx) ℝ)).IsHermitian := by
    intro Nc _
    rw [Matrix.IsHermitian]
    have hT : (nonTreeHessMat Nc a)ᵀ = nonTreeHessMat Nc a := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact nonTreeHessMat_isHermitian Nc a
    simp [hT]
  have hQ_coerc : ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
      (v : Site4D Nc × CellNonTreeIdx → ℝ),
      (β * nonTreeCoercivityConst a + m) * (∑ i, (v i) ^ 2) ≤
        quadFormMat (β • nonTreeHessMat Nc a + m • 1) v := by
    intro Nc _ v
    rw [quadFormMat_smul_add_one]
    have hbase := mul_le_mul_of_nonneg_left (nonTreeHessMat_spectral_bounds ha v).1 hβ.le
    linarith
  obtain ⟨hzh, hzf, hswap_one⟩ := gaussian_multidim_swap_ratio_eq_log_det_diff
    (card_site_boxFull_eq_two_mul (L_c := L_c))
    (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1) (hQ_herm (boxHalf4D L_c))
    (β • nonTreeHessMat (boxFull4D L_c) a + m • 1) (hQ_herm (boxFull4D L_c))
    hc0 (hQ_coerc (boxHalf4D L_c)) (hQ_coerc (boxFull4D L_c))
  have hb_h_pos : 0 < nonTreeBochnerGaussZ (boxHalf4D L_c) d_G a β m := by
    rw [hBochner_pow]; exact pow_pos hzh d_G
  have hb_f_pos : 0 < nonTreeBochnerGaussZ (boxFull4D L_c) d_G a β m := by
    rw [hBochner_pow]; exact pow_pos hzf d_G
  refine ⟨hb_h_pos, hb_f_pos, ?_⟩
  rw [hBochner_pow (boxHalf4D L_c), hBochner_pow (boxFull4D L_c),
    Real.log_pow, Real.log_pow]
  have hpull : 2 * ((d_G : ℝ) * Real.log (multidimGaussZ
        (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1))) -
      (d_G : ℝ) * Real.log (multidimGaussZ
        (β • nonTreeHessMat (boxFull4D L_c) a + m • 1)) =
      (d_G : ℝ) * (2 * Real.log (multidimGaussZ
          (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1)) -
        Real.log (multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) a + m • 1))) := by ring
  rw [hpull, hswap_one]
  exact (doubled_cover_nonTreeHess_log_det_diff_le hLc d_G ha hβ hm).2.2

/-! ## Part C (Repair A `#53`): Additive Peierls Large-Field `dressedSwapDefect4D` Bridge -/

/-- Two-sided logarithmic perturbation bound `|log(1 + x)| <= 2 * |x|` for all `|x| <= 1 / 2`. -/
theorem abs_log_one_add_le_two_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_lu := abs_le.mp hx
  have h1x_ge : (1 / 2 : ℝ) ≤ 1 + x := by linarith [hx_lu.1]
  have h1x_pos : 0 < 1 + x := by linarith
  have hub : Real.log (1 + x) ≤ 2 * |x| := by
    have hlog_le : Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos h1x_pos
    linarith [le_abs_self x, abs_nonneg x]
  have hlb : -(2 * |x|) ≤ Real.log (1 + x) := by
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x_pos
    have hlog_inv : Real.log (1 + x)⁻¹ ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hfrac : (1 + x)⁻¹ - 1 = (-x) / (1 + x) := by
      field_simp [h1x_pos.ne']
      ring
    have hbound : (-x) / (1 + x) ≤ 2 * |x| := by
      rw [div_le_iff₀ h1x_pos]
      nlinarith [neg_le_abs x, abs_nonneg x]
    linarith
  exact abs_le.mpr ⟨hlb, hub⟩

private lemma continuous_symanzikRect_weld {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) :
    Continuous (symanzikRectAction4D (N := N) s) := by
  unfold symanzikRectAction4D rect1x2Holonomy4D
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
    continuous_finsetSum _ fun ν _ ↦ hs.comp ?_
  let x_μ := shiftSite4D x μ
  let x_2μ := shiftSite4D x_μ μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  exact ((((((continuous_apply (x, μ)).mul (continuous_apply (x_μ, μ))).mul
    (continuous_apply (x_2μ, ν))).mul
    (continuous_apply (x_νμ, μ)).inv).mul (continuous_apply (x_ν, μ)).inv).mul
    (continuous_apply (x, ν)).inv)

private lemma continuous_dressedBoltzmann_weld
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {K : (Link4D N → G) → ℝ} (hK : Continuous K) :
    Continuous (dressedBoltzmann4D (N := N) s β c_rect K) :=
  (continuous_wilsonBoltzmann4D G hs β).mul
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_symanzikRect_weld hs)).add hK))

private lemma integral_pos_linkHaar_weld
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) (hpos : ∀ U, 0 < f U) :
    0 < ∫ U : Link4D N → G, f U ∂(linkHaar4D G N) := by
  have hInt : Integrable f (linkHaar4D G N) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  calc (0 : ℝ) < f U₀ := hpos U₀
    _ = ∫ _ : Link4D N → G, f U₀ ∂(linkHaar4D G N) := by simp
    _ ≤ ∫ U : Link4D N → G, f U ∂(linkHaar4D G N) :=
        integral_mono (integrable_const _) hInt fun U ↦ hU₀ (Set.mem_univ U)

private lemma single_box_additive_peierls_partition_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {P K_base R_wrap E_lf : (Link4D N → G) → ℝ}
    (hP_cont : Continuous P) (hKb_cont : Continuous K_base) (hRw_cont : Continuous R_wrap)
    {z ε_w ε_lf : ℝ} (hz : 0 < z) (hε_lf : ε_lf ≤ 1 / 2)
    (hP_eq : ∀ U : Link4D N → G,
      P U = z * dressedBoltzmann4D s β c_rect (fun U' ↦ K_base U' + R_wrap U') U + E_lf U)
    (hRw_bd : ∀ U, |R_wrap U| ≤ ε_w)
    (hElf_bd : |∫ U, E_lf U ∂(linkHaar4D G N)| ≤
      ε_lf * (z * dressedPartition4D G s β c_rect N (fun U' ↦ K_base U' + R_wrap U'))) :
    ∃ c : ℝ,
      |c| ≤ 2 * ε_lf ∧
      (∀ U, |R_wrap U + c| ≤ ε_w + 2 * ε_lf) ∧
      0 < dressedPartition4D G s β c_rect N (fun U ↦ K_base U + (R_wrap U + c)) ∧
      (∫ U, P U ∂(linkHaar4D G N)) =
        z * dressedPartition4D G s β c_rect N (fun U ↦ K_base U + (R_wrap U + c)) := by
  let B_base : (Link4D N → G) → ℝ :=
    dressedBoltzmann4D s β c_rect (fun U' ↦ K_base U' + R_wrap U')
  have hBb_cont : Continuous B_base :=
    continuous_dressedBoltzmann_weld G hs β c_rect (hKb_cont.add hRw_cont)
  set Z_base := dressedPartition4D G s β c_rect N (fun U' ↦ K_base U' + R_wrap U')
  have hZb_pos : 0 < Z_base :=
    integral_pos_linkHaar_weld G N hBb_cont fun _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)
  set D := z * Z_base
  have hD_pos : 0 < D := mul_pos hz hZb_pos
  set I_lf := ∫ U, E_lf U ∂(linkHaar4D G N)
  set θ := I_lf / D
  have hθ_le : |θ| ≤ ε_lf := by
    dsimp [θ]
    rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
    linarith [hElf_bd]
  have hθ_half : |θ| ≤ 1 / 2 := hθ_le.trans hε_lf
  have h1θ_pos : 0 < 1 + θ := by linarith [(abs_le.mp hθ_half).1]
  let c := Real.log (1 + θ)
  have hc_bd : |c| ≤ 2 * ε_lf := (abs_log_one_add_le_two_abs hθ_half).trans (by linarith)
  have hexp_c : Real.exp c = 1 + θ := Real.exp_log h1θ_pos
  have hZ_shift : dressedPartition4D G s β c_rect N (fun U ↦ K_base U + (R_wrap U + c)) =
      (1 + θ) * Z_base := by
    have hpt : (fun U ↦ dressedBoltzmann4D s β c_rect (fun U' ↦ K_base U' + (R_wrap U' + c)) U) =
        fun U ↦ Real.exp c * B_base U := by
      funext U
      dsimp only [B_base, dressedBoltzmann4D, symanzikPolymerTilt]
      have hadd : c_rect * symanzikRectAction4D s U + (K_base U + (R_wrap U + c)) =
          c + (c_rect * symanzikRectAction4D s U + (K_base U + R_wrap U)) := by ring
      rw [hadd, Real.exp_add]
      ring
    unfold dressedPartition4D
    rw [hpt, MeasureTheory.integral_const_mul, hexp_c]
    rfl
  have hP_int : Integrable P (linkHaar4D G N) :=
    hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzB_int : Integrable (fun U ↦ z * B_base U) (linkHaar4D G N) :=
    (continuous_const.mul hBb_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hElf_eq : E_lf = fun U ↦ P U - z * B_base U := by
    funext U; linarith [hP_eq U]
  have hElf_int : Integrable E_lf (linkHaar4D G N) := hElf_eq ▸ hP_int.sub hzB_int
  refine ⟨c, hc_bd, fun U ↦ (abs_add_le _ _).trans (add_le_add (hRw_bd U) hc_bd),
    hZ_shift.symm ▸ mul_pos h1θ_pos hZb_pos, ?_⟩
  have hP_fun : P = fun U ↦ z * B_base U + E_lf U := funext hP_eq
  have hB : (∫ U, B_base U ∂(linkHaar4D G N)) = Z_base := rfl
  rw [hP_fun, MeasureTheory.integral_add hzB_int hElf_int,
    MeasureTheory.integral_const_mul z B_base, hZ_shift, hB]
  change z * Z_base + I_lf = z * ((1 + θ) * Z_base)
  have hθD : θ * D = I_lf := div_mul_cancel₀ I_lf hD_pos.ne'
  have hD : D = z * Z_base := rfl
  rw [hD] at hθD
  linear_combination -hθD

/-- **Repair A (`peierls_additive_dressedSwapDefect4D_bridge`, `#53` / `#54`):**
    Bridges the Balaban additive small/large-field weight decomposition
    `P_half = z_half * B_sf_h + E_lf_h`, `P_full = z_half^2 * B_sf_f + E_lf_f` directly to
    `dressedSwapDefect4D` via constant log-partition shifts `c_h = log(1 + θ_h)` (`|c_h| <= 1/2560`)
    and `c_f = log(1 + θ_f)` (`|c_f| <= 1/1280`), keeping `|R_wrap_h + c_h| <= 1 / 640` and
    `|R_wrap_f + c_f| <= 2 * (1 / 640)` without any pointwise multiplicative `∀ U` coarse-flip
    contradiction. -/
theorem peierls_additive_dressedSwapDefect4D_bridge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {L_cur : ℕ} [NeZero L_cur]
    {P_half : (Link4D (boxHalf4D L_cur) → G) → ℝ} (hPh_cont : Continuous P_half)
    {P_full : (Link4D (boxFull4D L_cur) → G) → ℝ} (hPf_cont : Continuous P_full)
    {K_base_h R_wrap_h E_lf_h : (Link4D (boxHalf4D L_cur) → G) → ℝ}
    {K_base_f R_wrap_f E_lf_f : (Link4D (boxFull4D L_cur) → G) → ℝ}
    (hKb_h_cont : Continuous K_base_h) (hRw_h_cont : Continuous R_wrap_h)
    (hKb_f_cont : Continuous K_base_f) (hRw_f_cont : Continuous R_wrap_f)
    {z_half : ℝ} (hz_half : 0 < z_half)
    (hPh_eq : ∀ U : Link4D (boxHalf4D L_cur) → G,
      P_half U = z_half * dressedBoltzmann4D s β c_rect (fun U' ↦ K_base_h U' + R_wrap_h U') U +
        E_lf_h U)
    (hPf_eq : ∀ V : Link4D (boxFull4D L_cur) → G,
      P_full V = z_half ^ 2 *
        dressedBoltzmann4D s β c_rect (fun V' ↦ K_base_f V' + R_wrap_f V') V + E_lf_f V)
    (hRw_h_bd : ∀ U, |R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V, |R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_bd : |∫ U, E_lf_h U ∂(linkHaar4D G (boxHalf4D L_cur))| ≤
      (1 / 5120 : ℝ) * (z_half *
        dressedPartition4D G s β c_rect (boxHalf4D L_cur) (fun U' ↦ K_base_h U' + R_wrap_h U')))
    (hElf_f_bd : |∫ V, E_lf_f V ∂(linkHaar4D G (boxFull4D L_cur))| ≤
      (1 / 2560 : ℝ) * (z_half ^ 2 *
        dressedPartition4D G s β c_rect (boxFull4D L_cur) (fun V' ↦ K_base_f V' + R_wrap_f V'))) :
    ∃ (c_h c_f : ℝ),
      |c_h| ≤ 1 / 2560 ∧
      |c_f| ≤ 1 / 1280 ∧
      Continuous (fun U ↦ R_wrap_h U + c_h) ∧
      Continuous (fun V ↦ R_wrap_f V + c_f) ∧
      (∀ U, |R_wrap_h U + c_h| ≤ 1 / 640) ∧
      (∀ V, |R_wrap_f V + c_f| ≤ 2 * (1 / 640)) ∧
      GradedBridgeReduction4D.pairDefect G ⟨P_half, P_full, hPh_cont, hPf_cont⟩ =
        dressedSwapDefect4D G s β c_rect L_cur
          (fun U ↦ K_base_h U + (R_wrap_h U + c_h))
          (fun V ↦ K_base_f V + (R_wrap_f V + c_f)) := by
  obtain ⟨c_h, hch_bd, htot_h_bd, hZth_pos, hint_h⟩ :=
    single_box_additive_peierls_partition_eq G hs β c_rect hPh_cont hKb_h_cont hRw_h_cont
      hz_half (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 2) hPh_eq hRw_h_bd hElf_h_bd
  obtain ⟨c_f, hcf_bd, htot_f_bd, hZtf_pos, hint_f⟩ :=
    single_box_additive_peierls_partition_eq G hs β c_rect hPf_cont hKb_f_cont hRw_f_cont
      (pow_pos hz_half 2) (by norm_num : (1 / 2560 : ℝ) ≤ 1 / 2) hPf_eq hRw_f_bd hElf_f_bd
  refine ⟨c_h, c_f,
    hch_bd.trans (by norm_num),
    hcf_bd.trans (by norm_num),
    hRw_h_cont.add continuous_const,
    hRw_f_cont.add continuous_const,
    fun U ↦ (htot_h_bd U).trans (by norm_num),
    fun V ↦ (htot_f_bd V).trans (by norm_num),
    ?_⟩
  unfold GradedBridgeReduction4D.pairDefect dressedSwapDefect4D
  dsimp only
  rw [hint_h, hint_f,
    Real.log_mul hz_half.ne' hZth_pos.ne',
    Real.log_mul (pow_pos hz_half 2).ne' hZtf_pos.ne',
    Real.log_pow]
  push_cast
  ring

end

end Aperanton.DressedBlockedTheory4D
