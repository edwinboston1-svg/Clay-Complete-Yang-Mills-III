/-
  Aperanton/OffDiagTimeGapWall4D.lean -- THE WALL OF THE REAL TIME AT EVERY ORDER, AS STATEMENTS:
  THE FUNCTION ON THE FORWARD TUBE WITH THE BRIDGE (W0), AND ITS FIRST NODE, THE CONTINUATION IN
  ALL THE TIME GAPS AT ONCE WITH THE POINTS SMEARED (W1).

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 50
  (staked alone, `b6140a026a`, before any line of this file), 50.4 and 50.6.

  This is the first module of that stake, and it holds no proof of either statement.  It holds
  the two statements as propositions about a family `S`, so that what is to be proved is fixed in
  the kernel's language before the first proof is written, and the objects they are stated with.

   `Letter`: a real one-point test function of compact support whose times lie in `[a, b]`,
      `0 < a ≤ b < c`; `c` is its length, `Letter.margin` is `min a (c − b)`.
   `pre L Q`: the chain `g` followed by `Q` shifted in time by `c`.
   `wordChain m L t`: the chain of the letters `L 0, …, L m` at the gaps `t`:
      `pre (L 0) (shiftT (t 0) (pre (L 1) (shiftT (t 1) ⋯ (pre (L m) vac))))`.
   `TimeGapWall S` (W1): for every `m` and `μ > 0` there are `K`, `κ` such that for all letters of
      margin at least `μ` the function `t ↦ pairVal S vac (wordChain m L t)` of the gaps is the
      restriction to the positive reals of a function `G`, differentiable over `ℂ` on
      `{ζ | ∀ j, 0 < Re ζ_j}`, with
      `‖G ζ‖ ≤ K · ∏_j ‖g_j‖_{L¹} · ∏_j e^{Re ζ_j} ‖ζ_j‖⁻¹ (‖ζ_j‖ / Re ζ_j)^κ`.
   `TimeGapWallKern S`: the same with `kern S vac (wordChain m L t)` at the real points.
   `TubeWall S` (W0): there is `T : ∀ m, (Fin m → Fin 4 → ℂ) → ℂ`, each `T m` differentiable over
      `ℂ` on the forward tube, with `S (m + 1) F = ∫ F.1 x * T m (wickDiff m x)` for every
      off-diagonal `F` whose support has ordered times.

  What is proved here, and it is not the wall.
   `pre_bounds`: a letter before a chain is a chain (the slab of the letter, then the slabs of the
      chain moved by `c`).
   `wordChain_r`: the chain of a word of `m + 1` letters has `m + 1` points.
   `isOpen_tube`: the forward tube is open.
   `TubeWall.fields`: a family with W0 has a `tubeFn` with the target's `hTube_holo` and
      `hTube_schwinger_bridge`, word for word.  So W0 is not weaker than the two fields it is
      staked for.

  The set `{ζ | ∀ j, imVec4 (ζ j) ∈ ForwardCone4D}` is `ForwardTubeSet m` of `LorentzForwardTube4D`
  by definition; that module is not in the package root and is not imported here.

  NOT proved: W0 and W1, for any family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagOSDatum4D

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
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum

noncomputable section

/-! ## The letters -/

/-- **A LETTER**: a real one-point test function of compact support whose times lie in `[a, b]`,
with `0 < a ≤ b < c`.  `c` is the length of the letter: what follows it in a word is shifted in
time by `c`. -/
structure Letter where
  g : SchwartzMap Spacetime4 ℂ
  a : ℝ
  b : ℝ
  c : ℝ
  R : ℝ
  ha : 0 < a
  hab : a ≤ b
  hbc : b < c
  hR : 0 < R
  hreal : ∀ v : Spacetime4, (g v).im = 0
  hbdd : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2
  hslab : ∀ v : Spacetime4, g v ≠ 0 → a ≤ v 0 ∧ v 0 ≤ b

lemma Letter.c_pos (L : Letter) : 0 < L.c := (L.ha.trans_le L.hab).trans L.hbc

/-- The margin of a letter: the distance of its times from the two ends of `[0, c]`. -/
def Letter.margin (L : Letter) : ℝ := min L.a (L.c - L.b)

lemma Letter.margin_pos (L : Letter) : 0 < L.margin :=
  lt_min L.ha (sub_pos.mpr L.hbc)

/-! ## A letter before a chain -/

/-- The functions of a letter followed by a chain shifted by the length of the letter. -/
def preFn (L : Letter) (Q : PChain) : Fin (Q.r + 1) → SchwartzMap Spacetime4 ℂ :=
  Fin.cases L.g (fun k : Fin Q.r ↦ shiftFn L.c (Q.f k))

lemma preFn_zero (L : Letter) (Q : PChain) : preFn L Q 0 = L.g := by
  unfold preFn
  exact Fin.cases_zero

lemma preFn_succ (L : Letter) (Q : PChain) (k : Fin Q.r) :
    preFn L Q k.succ = shiftFn L.c (Q.f k) := by
  unfold preFn
  exact Fin.cases_succ k

/-- The lower ends of the slabs of a letter followed by a shifted chain. -/
def preLow (L : Letter) (Q : PChain) : Fin (Q.r + 1) → ℝ :=
  Fin.cases L.a (fun k : Fin Q.r ↦ Q.toChain.tLow k + L.c)

/-- The upper ends. -/
def preHigh (L : Letter) (Q : PChain) : Fin (Q.r + 1) → ℝ :=
  Fin.cases L.b (fun k : Fin Q.r ↦ Q.toChain.tHigh k + L.c)

lemma preLow_zero (L : Letter) (Q : PChain) : preLow L Q 0 = L.a := by
  unfold preLow
  exact Fin.cases_zero

lemma preLow_succ (L : Letter) (Q : PChain) (k : Fin Q.r) :
    preLow L Q k.succ = Q.toChain.tLow k + L.c := by
  unfold preLow
  exact Fin.cases_succ k

lemma preHigh_zero (L : Letter) (Q : PChain) : preHigh L Q 0 = L.b := by
  unfold preHigh
  exact Fin.cases_zero

lemma preHigh_succ (L : Letter) (Q : PChain) (k : Fin Q.r) :
    preHigh L Q k.succ = Q.toChain.tHigh k + L.c := by
  unfold preHigh
  exact Fin.cases_succ k

/-- The bounds of a letter followed by a shifted chain: the slab of the letter, then the slabs of
the chain moved by `c`. -/
lemma pre_bounds (L : Letter) (Q : PChain) :
    ∃ (tLow tHigh : Fin (Q.r + 1) → ℝ) (R : ℝ), SlabBounds (preFn L Q) tLow tHigh R := by
  have hc := L.c_pos
  have hQR := Q.toChain.hR
  have hmaxpos : 0 < max L.R (Q.toChain.R + |L.c|) := lt_max_of_lt_left L.hR
  have hle1 : L.R ^ 2 ≤ (max L.R (Q.toChain.R + |L.c|)) ^ 2 :=
    pow_le_pow_left₀ L.hR.le (le_max_left _ _) 2
  have hle2 : (Q.toChain.R + |L.c|) ^ 2 ≤ (max L.R (Q.toChain.R + |L.c|)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hQR.le (abs_nonneg _)) (le_max_right _ _) 2
  refine ⟨preLow L Q, preHigh L Q, max L.R (Q.toChain.R + |L.c|), hmaxpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [preFn_zero]
      exact L.hreal v
    · rw [preFn_succ]
      exact Q.toChain.hReal j (v - timeVec L.c)
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · intro v hv
      rw [preFn_zero] at hv
      exact (L.hbdd v hv).trans hle1
    · intro v hv
      rw [preFn_succ] at hv
      exact (shiftFn_bdd hQR (Q.toChain.hBdd j) L.c v hv).trans hle2
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · intro v hv
      rw [preFn_zero] at hv
      rw [preLow_zero, preHigh_zero]
      exact L.hslab v hv
    · intro v hv
      rw [preFn_succ] at hv
      rw [preLow_succ, preHigh_succ]
      have hs := Q.toChain.hSlab j (v - timeVec L.c) hv
      have e0 : (v - timeVec L.c) 0 = v 0 - L.c := by simp [timeVec]
      rw [e0] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [preLow_zero]
      exact L.ha
    · rw [preLow_succ]
      have := Q.toChain.hPos j
      linarith
  · intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [preLow_zero, preHigh_zero]
      exact L.hab
    · rw [preLow_succ, preHigh_succ]
      have := Q.toChain.hLowHigh j
      linarith
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro h
        exact (lt_irrefl _ h).elim
      · intro _
        rw [preHigh_zero, preLow_succ]
        have := Q.toChain.hPos j'
        linarith [L.hbc]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro h
        exact (Fin.not_lt_zero _ h).elim
      · intro h
        rw [preHigh_succ, preLow_succ]
        have := Q.toChain.hOrder i' j' (Fin.succ_lt_succ_iff.mp h)
        linarith

/-- **A LETTER BEFORE A CHAIN**: `g`, then the chain shifted in time by the length `c`. -/
def pre (L : Letter) (Q : PChain) : PChain := ⟨Q.r + 1, preFn L Q, pre_bounds L Q⟩

lemma pre_r (L : Letter) (Q : PChain) : (pre L Q).r = Q.r + 1 := rfl

lemma pre_f (L : Letter) (Q : PChain) : (pre L Q).f = preFn L Q := rfl

/-! ## The chain of a word -/

/-- **THE CHAIN OF A WORD**: the letters `L 0, …, L m` at the gaps `t 0, …, t (m − 1)`.  After the
letter `L j` the rest is shifted by its length and by the gap. -/
def wordChain : (m : ℕ) → (Fin (m + 1) → Letter) → (Fin m → ℝ) → PChain
  | 0, L, _ => pre (L 0) vac
  | m + 1, L, t => pre (L 0) (shiftT (t 0) (wordChain m (Fin.tail L) (Fin.tail t)))

lemma shiftT_r (t : ℝ) (P : PChain) : (shiftT t P).r = P.r := by
  by_cases h : 0 ≤ t
  · rw [shiftT_of_nonneg h]
  · have e : shiftT t P = P := by simp [shiftT, h]
    rw [e]

/-- The chain of a word of `m + 1` letters has `m + 1` points. -/
theorem wordChain_r : ∀ (m : ℕ) (L : Fin (m + 1) → Letter) (t : Fin m → ℝ),
    (wordChain m L t).r = m + 1
  | 0, L, _ => rfl
  | m + 1, L, t => by
    show (shiftT (t 0) (wordChain m (Fin.tail L) (Fin.tail t))).r + 1 = m + 1 + 1
    rw [shiftT_r, wordChain_r m (Fin.tail L) (Fin.tail t)]

/-! ## The two statements -/

/-- **W1, THE CONTINUATION IN ALL THE TIME GAPS AT ONCE**, as a proposition about a family `S`
(the page's 50.4).  The value at the real points is the family on the product of the word. -/
def TimeGapWall (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop :=
  ∀ (m : ℕ) (μ : ℝ), 0 < μ → ∃ (Kc : ℝ) (κ : ℕ), ∀ L : Fin (m + 1) → Letter,
    (∀ j, μ ≤ (L j).margin) →
    ∃ G : (Fin m → ℂ) → ℂ,
      DifferentiableOn ℂ G {ζ : Fin m → ℂ | ∀ j, 0 < (ζ j).re} ∧
      (∀ t : Fin m → ℝ, (∀ j, 0 < t j) →
        G (fun j ↦ ((t j : ℝ) : ℂ)) = pairVal S vac (wordChain m L t)) ∧
      ∀ ζ : Fin m → ℂ, (∀ j, 0 < (ζ j).re) →
        ‖G ζ‖ ≤ Kc * (∏ j, ∫ v : Spacetime4, ‖(L j).g v‖) *
          ∏ j, (Real.exp (ζ j).re * ‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ)

/-- **W1 FOR THE FORM OF THE DATUM**: the same with the symmetrised real part `kern` at the real
points, which is what the laws of the limit give with no further property. -/
def TimeGapWallKern (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop :=
  ∀ (m : ℕ) (μ : ℝ), 0 < μ → ∃ (Kc : ℝ) (κ : ℕ), ∀ L : Fin (m + 1) → Letter,
    (∀ j, μ ≤ (L j).margin) →
    ∃ G : (Fin m → ℂ) → ℂ,
      DifferentiableOn ℂ G {ζ : Fin m → ℂ | ∀ j, 0 < (ζ j).re} ∧
      (∀ t : Fin m → ℝ, (∀ j, 0 < t j) →
        G (fun j ↦ ((t j : ℝ) : ℂ)) = ((kern S vac (wordChain m L t) : ℝ) : ℂ)) ∧
      ∀ ζ : Fin m → ℂ, (∀ j, 0 < (ζ j).re) →
        ‖G ζ‖ ≤ Kc * (∏ j, ∫ v : Spacetime4, ‖(L j).g v‖) *
          ∏ j, (Real.exp (ζ j).re * ‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ)

/-- **W0, THE WALL**: a function on the forward tube at every order, differentiable over `ℂ`,
whose values at the Euclidean points of ordered times are the family (the page's 50.4). -/
def TubeWall (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop :=
  ∃ T : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ,
    (∀ m : ℕ, DifferentiableOn ℂ (T m)
      {ζ : Fin m → Fin 4 → ℂ | ∀ j : Fin m, imVec4 (ζ j) ∈ ForwardCone4D}) ∧
    ∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * T m (wickDiff m x)

/-! ## W0 holds the two fields of the target -/

lemma continuous_minkowskiSq4' : Continuous minkowskiSq4 := by
  unfold minkowskiSq4
  fun_prop

/-- The forward tube is open. -/
theorem isOpen_tube (m : ℕ) :
    IsOpen {ζ : Fin m → Fin 4 → ℂ | ∀ j : Fin m, imVec4 (ζ j) ∈ ForwardCone4D} := by
  have hcone : IsOpen ForwardCone4D :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const continuous_minkowskiSq4')
  have him : Continuous imVec4 := by
    unfold imVec4
    exact continuous_pi fun μ ↦ Complex.continuous_im.comp (continuous_apply μ)
  have heq : {ζ : Fin m → Fin 4 → ℂ | ∀ j : Fin m, imVec4 (ζ j) ∈ ForwardCone4D} =
      ⋂ j : Fin m, (fun ζ : Fin m → Fin 4 → ℂ ↦ imVec4 (ζ j)) ⁻¹' ForwardCone4D := by
    ext ζ
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ hcone.preimage (him.comp (continuous_apply j))

/-- The map that moves one coordinate of one difference is differentiable. -/
lemma differentiable_update_coord {m : ℕ} (ζ₀ : Fin m → Fin 4 → ℂ) (j₀ : Fin m) (μ₀ : Fin 4) :
    Differentiable ℂ
      (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) := by
  refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
  show Differentiable ℂ
    (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z) j μ)
  by_cases hj : j = j₀
  · by_cases hμ : μ = μ₀
    · have e : (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z) j μ) =
          fun z : ℂ ↦ z := by
        funext z
        rw [hj, hμ, Function.update_self, Function.update_self]
      rw [e]
      exact differentiable_id
    · have e : (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z) j μ) =
          fun _ : ℂ ↦ ζ₀ j₀ μ := by
        funext z
        rw [hj, Function.update_self, Function.update_of_ne hμ]
      rw [e]
      exact differentiable_const _
  · have e : (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z) j μ) =
        fun _ : ℂ ↦ ζ₀ j μ := by
      funext z
      rw [Function.update_of_ne hj]
    rw [e]
    exact differentiable_const _

/-- **W0 HOLDS THE TWO FIELDS OF THE TARGET**: a family with W0 has a `tubeFn` with
`hTube_holo` and `hTube_schwinger_bridge`, in the words of `GroundedYangMills4DCore`. -/
theorem TubeWall.fields {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (h : TubeWall S) :
    ∃ tubeFn : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ,
      (∀ (m : ℕ) (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
        (∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) →
        DifferentiableAt ℂ
          (fun z : ℂ ↦ tubeFn m (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
          (ζ₀ j₀ μ₀)) ∧
      (∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
        (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
        S (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn m (wickDiff m x)) := by
  obtain ⟨T, hT, hbridge⟩ := h
  refine ⟨T, ?_, hbridge⟩
  intro m j₀ μ₀ ζ₀ hζ₀
  have hpt : Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ := by
    rw [Function.update_eq_self, Function.update_eq_self]
  have hT' : DifferentiableAt ℂ (T m)
      (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀))) := by
    rw [hpt]
    exact (hT m).differentiableAt ((isOpen_tube m).mem_nhds hζ₀)
  exact hT'.comp (ζ₀ j₀ μ₀) (differentiable_update_coord ζ₀ j₀ μ₀).differentiableAt

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.pre_bounds
#print axioms Aperanton.OffDiagTimeGap.wordChain_r
#print axioms Aperanton.OffDiagTimeGap.isOpen_tube
#print axioms Aperanton.OffDiagTimeGap.TubeWall.fields
