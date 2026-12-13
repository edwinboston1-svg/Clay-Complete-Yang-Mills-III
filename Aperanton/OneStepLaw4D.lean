/-
  Aperanton/OneStepLaw4D.lean -- THE LAW AT STRONG COUPLING (THEOREM T): THE NUMERATOR OF THE
  COVARIANCE OF A PLAQUETTE OF THE SLICE `0` WITH A FIELD OF THE SLICES `2 … n - 2` IS
  `β⁸ κ(P₂) m + O(β⁹)`, AND THE COVARIANCE IS NOT ZERO AT SMALL POSITIVE COUPLING.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), items 4, 5, 6 of its route; prediction S4.

  Part 1.  Times: `val_add_one_of_lt`, `mem_Tset`.
  Part 2.  The observables: `capObs` (the plaquette of space at the slice), `Fobs`
    (`κ₀ + ∑ κ(Q) s(U_Q)`), the window `Win`, and what they do not read.
  Part 3.  A slab with one, two or three plaquettes: `Thin`, `IA_eq_zero_of_thin`.
  Part 4.  The count: `two_slabs_of_small`, `near_of_not_dec`.
  Part 5.  The tube: `tube`, `card_tube`, `pstar_mem`.
  Part 6.  The terms at the product measure: `I0_one_eq_zero`, `I0_cap_eq_zero`,
    `I0_capF_eq_zero`, `integral_cap_tube_Fobs`, `abs_wX_rho_sub_le`.
  Part 7.  The bounds of a term: `abs_termP_le`, `abs_termP_sub_le`.
  Part 8.  A pair that is not the tube: `abs_termP_le_law`.  The tube: `abs_termP_star_sub_le`.
  Part 9.  `one_step_law` (Theorem T) and `one_step_covariance_ne_zero`.

  The range of the coupling is `0 ≤ β`, `β K M ≤ 1`, `β M ≤ 1`, `3 M β ≤ 1` (the correction of the
  stake printed on the page with `OneStepWeight4D`).

  What is NOT in this module.  The cell field and the reflected form of a rung (Theorem O).
  Nothing uniform in the torus.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepCancel4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D

noncomputable section

/-! ## Part 1. Times -/

section Times

lemma val_add_one_of_lt {M : ℕ} [NeZero M] {a : ZMod M} (hM : 2 ≤ M) (h : a.val + 1 < M) :
    (a + 1).val = a.val + 1 := by
  rcases val_succ_cases hM a with ⟨_, hv⟩ | ⟨he, _⟩
  · exact hv
  · omega

lemma mem_Tset {n t : ℕ} : t ∈ Tset n ↔ t = 0 ∨ t = 1 ∨ (n - 1 ≤ t ∧ t ≤ 2 * n - 1) := by
  unfold Tset
  rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc, or_assoc]

end Times

/-! ## Part 2. The observables -/

section Observables

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- A link of a plaquette of space sits in its slice and is a link of space. -/
lemma cap_link {x : Site4D N} {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j) {ℓ : Link4D N}
    (h : LinkIn ℓ ((x, ⟨(i, j), hij⟩) : Plaquette4D N)) : ℓ.1 0 = x 0 ∧ ℓ.2 ≠ 0 := by
  rcases h with h | h | h | h
  · subst h
    exact ⟨rfl, hi.ne'⟩
  · subst h
    exact ⟨shift_apply_ne x hi.ne, (hi.trans hij).ne'⟩
  · subst h
    exact ⟨shift_apply_ne x (hi.trans hij).ne, hi.ne'⟩
  · subst h
    exact ⟨rfl, (hi.trans hij).ne'⟩

/-- The plaquette of space read at the slice. -/
def capObs (s : G → ℝ) (x : Site4D N) {i j : Fin 4} (hij : i < j) (U : Link4D N → G) : ℝ :=
  s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩))

lemma continuous_capObs {s : G → ℝ} (hs : Continuous s) (x : Site4D N) {i j : Fin 4}
    (hij : i < j) : Continuous (capObs (N := N) s x hij) := by
  show Continuous (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)))
  exact hs.comp (continuous_plaquetteHolonomy4D G (x, ⟨(i, j), hij⟩))

lemma noFeel_capObs {s : G → ℝ} {x : Site4D N} {i j : Fin 4} (hij : i < j) {ℓ : Link4D N}
    (h : ¬ LinkIn ℓ ((x, ⟨(i, j), hij⟩) : Plaquette4D N)) : NoFeel ℓ (capObs s x hij) :=
  fun c U ↦ by
    unfold capObs
    rw [hol_linkMul_of_not_linkIn h]

lemma dependsOn_capObs (s : G → ℝ) (x : Site4D N) {i j : Fin 4} (hi : (0 : Fin 4) < i)
    (hij : i < j) {S : ZMod (N 0) → Prop} (hS : ¬ S (x 0)) :
    DependsOn (fun e ↦ ¬ Rin S e) (capObs s x hij) := by
  have hi0 : i ≠ 0 := hi.ne'
  have hOut : PlaqOut S ((x, ⟨(i, j), hij⟩) : Plaquette4D N) := by
    show (if i = 0 then ¬ S (x 0) ∧ ¬ S (x 0 + 1) else ¬ S (x 0))
    simp only [hi0, ↓reduceIte]
    exact hS
  intro U V hUV
  unfold capObs
  exact dependsOn_hol (fun ℓ hℓ ↦ not_rin_of_plaqOut hOut hℓ) s U V hUV

/-- The field: a constant and a linear combination of the plaquette functions. -/
def Fobs (s : G → ℝ) (κ₀ : ℝ) (κ : Plaquette4D N → ℝ) (U : Link4D N → G) : ℝ :=
  κ₀ + ∑ Q : Plaquette4D N, κ Q * s (plaquetteHolonomy4D U Q)

lemma continuous_Fobs {s : G → ℝ} (hs : Continuous s) (κ₀ : ℝ) (κ : Plaquette4D N → ℝ) :
    Continuous (Fobs (N := N) s κ₀ κ) := by
  show Continuous (fun U : Link4D N → G ↦
    κ₀ + ∑ Q : Plaquette4D N, κ Q * s (plaquetteHolonomy4D U Q))
  exact continuous_const.add (continuous_finsetSum _ fun Q _ ↦
    continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G Q)))

lemma noFeel_Fobs (s : G → ℝ) (κ₀ : ℝ) {κ : Plaquette4D N → ℝ} {ℓ : Link4D N}
    (h : ∀ Q, κ Q ≠ 0 → ¬ LinkIn ℓ Q) : NoFeel ℓ (Fobs s κ₀ κ) := fun c U ↦ by
  unfold Fobs
  congr 1
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases hQ : κ Q = 0
  · rw [hQ, zero_mul, zero_mul]
  · rw [hol_linkMul_of_not_linkIn (h Q hQ)]

lemma dependsOn_Fobs (s : G → ℝ) (κ₀ : ℝ) {κ : Plaquette4D N → ℝ} {R : Link4D N → Prop}
    (h : ∀ Q, κ Q ≠ 0 → ∀ ℓ, LinkIn ℓ Q → R ℓ) : DependsOn R (Fobs s κ₀ κ) := fun U V hUV ↦ by
  unfold Fobs
  congr 1
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases hQ : κ Q = 0
  · rw [hQ, zero_mul, zero_mul]
  · have e : s (plaquetteHolonomy4D U Q) = s (plaquetteHolonomy4D V Q) :=
      dependsOn_hol (h Q hQ) s U V hUV
    rw [e]

lemma abs_Fobs_le {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) (κ₀ : ℝ)
    (κ : Plaquette4D N → ℝ) (U : Link4D N → G) :
    |Fobs s κ₀ κ U| ≤ |κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M := by
  unfold Fobs
  calc |κ₀ + ∑ Q : Plaquette4D N, κ Q * s (plaquetteHolonomy4D U Q)|
      ≤ |κ₀| + |∑ Q : Plaquette4D N, κ Q * s (plaquetteHolonomy4D U Q)| := abs_add_le _ _
    _ ≤ |κ₀| + ∑ Q : Plaquette4D N, |κ Q * s (plaquetteHolonomy4D U Q)| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ |κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun Q _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

/-- The window of the plaquettes that the field reads: the plaquettes of space of the slices
`2 … n - 2` and the plaquettes with a time side of the slabs `2 … n - 3`. -/
def Win (n : ℕ) (Q : Plaquette4D N) : Prop :=
  2 ≤ (Q.1 0).val ∧ (if Q.2.1.1 = 0 then (Q.1 0).val + 3 ≤ n else (Q.1 0).val + 2 ≤ n)

lemma Win.le_tl {n : ℕ} {Q : Plaquette4D N} (h : Win n Q) (c : Q.2.1.1 = 0) :
    (Q.1 0).val + 3 ≤ n := by
  have h2 := h.2
  simp only [c, ↓reduceIte] at h2
  exact h2

lemma Win.le {n : ℕ} {Q : Plaquette4D N} (h : Win n Q) : (Q.1 0).val + 2 ≤ n := by
  by_cases c : Q.2.1.1 = 0
  · have := h.le_tl c
    omega
  · have h2 := h.2
    simp only [c, ↓reduceIte] at h2
    exact h2

lemma win_not_linkIn_time {n : ℕ} {Q : Plaquette4D N} (h : Win n Q) {z : Site4D N}
    (hz : (z 0).val ∈ Tset n) : ¬ LinkIn (z, (0 : Fin 4)) Q := fun hl ↦ by
  obtain ⟨h1, h2⟩ := linkIn_timeLink hl
  have h3 := h.le_tl h1
  have h4 := h.1
  rw [h2] at h3 h4
  rw [mem_Tset] at hz
  omega

lemma win_not_linkIn_space {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 2 ≤ n) {Q : Plaquette4D N}
    (h : Win n Q) {z : Site4D N} {ρ : Fin 4} (hρ : ρ ≠ 0) (hz : (z 0).val ≤ 1) :
    ¬ LinkIn (z, ρ) Q := fun hl ↦ by
  have h4 := h.1
  rcases linkIn_spaceLink hρ hl with ⟨_, h2⟩ | ⟨h1, _, h2 | h2⟩
  · rw [h2] at h4
    omega
  · rw [h2] at h4
    omega
  · have h3 := h.le_tl h1
    have e : Q.1 0 + 1 = z 0 := by
      rw [h2, unshift_apply_same]
      ring
    rcases val_succ_cases (by omega : 2 ≤ N 0) (Q.1 0) with ⟨_, hv⟩ | ⟨he, _⟩
    · rw [e] at hv
      omega
    · omega

lemma win_plaqIn {n : ℕ} (hN0 : N 0 = 2 * n) {Q : Plaquette4D N} (h : Win n Q) {t₁ t₂ : ℕ}
    (h1 : t₁ ≤ 1) (h2 : n - 1 ≤ t₂) : PlaqIn (blockS (N := N) t₁ t₂) Q := by
  have h4 := h.1
  unfold PlaqIn
  by_cases c : Q.2.1.1 = 0
  · have h3 := h.le_tl c
    have hv := val_add_one_of_lt (a := Q.1 0) (by omega) (by omega)
    simp only [c, ↓reduceIte]
    unfold blockS
    rw [hv]
    omega
  · have h3 := h.le
    simp only [c, ↓reduceIte]
    unfold blockS
    omega

end Observables

/-! ## Part 3. A slab with one, two or three plaquettes -/

section ThinSlab

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma noFeel_restE_timeLink (s : G → ℝ) (β : ℝ) {n : ℕ} {z : Site4D N}
    (hz : (z 0).val ∈ Tset n) : NoFeel (z, (0 : Fin 4)) (restE (N := N) s β n) := fun c U ↦ by
  unfold restE
  refine Finset.prod_congr rfl fun Q hQ ↦ ?_
  have hnot : ¬ LinkIn (z, (0 : Fin 4)) Q := fun h ↦ by
    obtain ⟨h1, h2⟩ := linkIn_timeLink h
    exact (Finset.mem_filter.mp hQ).2 ⟨h1, by rw [h2]; exact hz⟩
  rw [hol_linkMul_of_not_linkIn hnot]

/-- A set of plaquettes one of whose slabs holds one, two or three of them. -/
def Thin (X : Finset (Plaquette4D N)) : Prop :=
  ∃ t : ZMod (N 0), (X.filter fun Q ↦ Q.1 0 = t).Nonempty ∧
    (X.filter fun Q ↦ Q.1 0 = t).card ≤ 3

/-- **A THIN SET GIVES `0`.** -/
theorem IA_eq_zero_of_thin (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {s : G → ℝ} (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (β : ℝ) {n : ℕ}
    {X : Finset (Plaquette4D N)} (hX : X ⊆ tlO (Tset n)) (hthin : Thin X)
    {A : (Link4D N → G) → ℝ} (hA : Continuous A)
    (hAn : ∀ z : Site4D N, (z 0).val ∈ Tset n → NoFeel (z, (0 : Fin 4)) A) :
    IA s β n A X = 0 := by
  obtain ⟨t, hne, hcard⟩ := hthin
  have htT : t.val ∈ Tset n := by
    obtain ⟨Q, hQ⟩ := hne
    obtain ⟨hQX, hQt⟩ := Finset.mem_filter.mp hQ
    have h := (subset_tlO_iff.mp hX Q hQX).2
    rw [hQt] at h
    exact h
  unfold IA
  exact integral_kill_leaf hN hev (isCentralSym_rho hs β) (integral_rho hs.cont hs0 β)
    (fun Q hQ ↦ (subset_tlO_iff.mp hX Q hQ).1) t hne hcard
    (hA.mul (continuous_restE hs.cont β n))
    (fun z hz ↦ (hAn z (by rw [hz]; exact htT)).mul
      (noFeel_restE_timeLink s β (by rw [hz]; exact htT)))

end ThinSlab

/-! ## Part 4. The count -/

section Count

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The times of the slabs that a set of plaquettes occupies. -/
def timeSet (X : Finset (Plaquette4D N)) : Finset (ZMod (N 0)) :=
  X.image fun Q : Plaquette4D N ↦ Q.1 0

lemma mem_timeSet {X : Finset (Plaquette4D N)} {Q : Plaquette4D N} (h : Q ∈ X) :
    Q.1 0 ∈ timeSet X := Finset.mem_image.mpr ⟨Q, h, rfl⟩

lemma four_mul_card_timeSet_le {X : Finset (Plaquette4D N)} (h : ¬ Thin X) :
    4 * (timeSet X).card ≤ X.card := by
  have hfib : ∀ t ∈ timeSet X, 4 ≤ (X.filter fun Q : Plaquette4D N ↦ Q.1 0 = t).card := by
    intro t ht
    by_contra hlt
    refine h ⟨t, ?_, by omega⟩
    obtain ⟨Q, hQ, hQt⟩ := Finset.mem_image.mp ht
    exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, hQt⟩⟩
  have hsum : X.card = ∑ t ∈ timeSet X, (X.filter fun Q : Plaquette4D N ↦ Q.1 0 = t).card :=
    Finset.card_eq_sum_card_image (fun Q : Plaquette4D N ↦ Q.1 0) X
  rw [hsum]
  calc 4 * (timeSet X).card = ∑ _t ∈ timeSet X, 4 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ timeSet X, (X.filter fun Q : Plaquette4D N ↦ Q.1 0 = t).card :=
        Finset.sum_le_sum hfib

/-- Two sets, neither thin, of at most eight plaquettes together, that occupy two given slabs:
they hold eight plaquettes and occupy nothing else. -/
lemma two_slabs_of_small {X X' : Finset (Plaquette4D N)} (hX : ¬ Thin X) (hX' : ¬ Thin X')
    {t0 t1 : ZMod (N 0)} (h01 : t0 ≠ t1) (h0 : ∃ Q ∈ X ∪ X', Q.1 0 = t0)
    (h1 : ∃ Q ∈ X ∪ X', Q.1 0 = t1) (hcard : X.card + X'.card ≤ 8) :
    X.card + X'.card = 8 ∧ (∀ Q ∈ X, Q.1 0 = t0 ∨ Q.1 0 = t1) ∧
      ∀ Q ∈ X', Q.1 0 = t0 ∨ Q.1 0 = t1 := by
  have a1 := four_mul_card_timeSet_le hX
  have a2 := four_mul_card_timeSet_le hX'
  have hsub : ({t0, t1} : Finset (ZMod (N 0))) ⊆ timeSet X ∪ timeSet X' := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht | ht
    · obtain ⟨Q, hQ, hQt⟩ := h0
      rw [ht, ← hQt]
      rcases Finset.mem_union.mp hQ with h | h
      · exact Finset.mem_union_left _ (mem_timeSet h)
      · exact Finset.mem_union_right _ (mem_timeSet h)
    · obtain ⟨Q, hQ, hQt⟩ := h1
      rw [ht, ← hQt]
      rcases Finset.mem_union.mp hQ with h | h
      · exact Finset.mem_union_left _ (mem_timeSet h)
      · exact Finset.mem_union_right _ (mem_timeSet h)
  have hpair : ({t0, t1} : Finset (ZMod (N 0))).card = 2 := Finset.card_pair h01
  have hle := Finset.card_union_le (timeSet X) (timeSet X')
  have h2 := Finset.card_le_card hsub
  rw [hpair] at h2
  have heq : ({t0, t1} : Finset (ZMod (N 0))) = timeSet X ∪ timeSet X' :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hpair]; omega)
  refine ⟨by omega, fun Q hQ ↦ ?_, fun Q hQ ↦ ?_⟩
  · have hm : Q.1 0 ∈ timeSet X ∪ timeSet X' := Finset.mem_union_left _ (mem_timeSet hQ)
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm
  · have hm : Q.1 0 ∈ timeSet X ∪ timeSet X' := Finset.mem_union_right _ (mem_timeSet hQ)
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm

/-- A pair of at most eight plaquettes whose slabs connect occupies the slabs `0` and `1`. -/
lemma near_of_not_dec {n : ℕ} (hn : 8 ≤ n) {X X' : Finset (Plaquette4D N)}
    (hnd : ¬ Dec n (occ2 (X, X'))) (hcard : X.card + X'.card ≤ 8) :
    (∃ Q ∈ X ∪ X', (Q.1 0).val = 0) ∧ ∃ Q ∈ X ∪ X', (Q.1 0).val = 1 := by
  have hocc : ∀ t : ℕ, t ∈ occ2 (X, X') → ∃ Q ∈ X ∪ X', (Q.1 0).val = t := fun t ht ↦ by
    unfold occ2 at ht
    obtain ⟨Q, hQ, hQt⟩ := Finset.mem_image.mp ht
    exact ⟨Q, hQ, hQt⟩
  have hfar : ∃ t ∈ Finset.Icc (n - 1) (2 * n - 1), t ∉ occ2 (X, X') := by
    by_contra hall
    have hsub : Finset.Icc (n - 1) (2 * n - 1) ⊆ occ2 (X, X') := fun t ht ↦ by
      by_contra ht'
      exact hall ⟨t, ht, ht'⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : (occ2 (X, X')).card ≤ (X ∪ X').card := by
      unfold occ2
      exact Finset.card_image_le
    have h3 := Finset.card_union_le X X'
    omega
  have h01 : 0 ∈ occ2 (X, X') ∧ 1 ∈ occ2 (X, X') := by
    by_contra hcon
    exact hnd ⟨not_and_or.mp hcon, hfar⟩
  exact ⟨hocc 0 h01.1, hocc 1 h01.2⟩

end Count

/-! ## Part 5. The tube -/

section TubeSet

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma tubeSides_mem {x : Site4D N} {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    {Q : Plaquette4D N} (hQ : Q ∈ tubeSides x i j hi hij) : Q.2.1.1 = 0 ∧ Q.1 0 = x 0 := by
  unfold tubeSides at hQ
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, shift_apply_ne x hi.ne⟩
  · exact ⟨rfl, shift_apply_ne x (hi.trans hij).ne⟩
  · exact ⟨rfl, rfl⟩

/-- The eight sides of the tube of two layers over a plaquette of space. -/
def tube (x : Site4D N) (i j : Fin 4) (hi : (0 : Fin 4) < i) (hij : i < j) :
    Finset (Plaquette4D N) :=
  tubeSides x i j hi hij ∪ tubeSides (shiftSite4D x 0) i j hi hij

lemma tube_mem {x : Site4D N} {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    {Q : Plaquette4D N} (hQ : Q ∈ tube x i j hi hij) :
    Q.2.1.1 = 0 ∧ (Q.1 0 = x 0 ∨ Q.1 0 = x 0 + 1) := by
  unfold tube at hQ
  rcases Finset.mem_union.mp hQ with h | h
  · obtain ⟨h1, h2⟩ := tubeSides_mem hi hij h
    exact ⟨h1, Or.inl h2⟩
  · obtain ⟨h1, h2⟩ := tubeSides_mem hi hij h
    rw [shift_apply_same] at h2
    exact ⟨h1, Or.inr h2⟩

lemma tube_disjoint (hN0 : 2 ≤ N 0) (x : Site4D N) {i j : Fin 4} (hi : (0 : Fin 4) < i)
    (hij : i < j) :
    Disjoint (tubeSides x i j hi hij) (tubeSides (shiftSite4D x 0) i j hi hij) := by
  rw [Finset.disjoint_left]
  intro Q h1 h2
  have e1 := (tubeSides_mem hi hij h1).2
  have e2 := (tubeSides_mem hi hij h2).2
  rw [shift_apply_same] at e2
  exact zmod_add_one_ne hN0 (x 0) (by rw [← e2, e1])

lemma card_tube (hN : ∀ μ : Fin 4, 2 ≤ N μ) (x : Site4D N) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) : (tube x i j hi hij).card = 8 := by
  unfold tube
  rw [Finset.card_union_of_disjoint (tube_disjoint (hN 0) x hi hij), card_tubeSides hN,
    card_tubeSides hN]

/-- The pair of the tube and the empty set is one of the pairs whose slabs connect. -/
lemma pstar_mem {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 2 ≤ n) {x : Site4D N} (hx : (x 0).val = 0)
    {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j) :
    ((tube x i j hi hij, ∅) : Finset (Plaquette4D N) × Finset (Plaquette4D N)) ∈
      (PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p)) := by
  have hx1 : (x 0 + 1).val = 1 := by
    have h := val_add_one_of_lt (a := x 0) (by omega) (by omega)
    omega
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · unfold PP
    refine Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    rw [subset_tlO_iff]
    intro Q hQ
    obtain ⟨h1, h2⟩ := tube_mem hi hij hQ
    refine ⟨h1, ?_⟩
    rw [mem_Tset]
    rcases h2 with h | h
    · rw [h, hx]
      exact Or.inl rfl
    · rw [h, hx1]
      exact Or.inr (Or.inl rfl)
  · rintro ⟨h01, -⟩
    have m0 : (0 : ℕ) ∈ occ2
        ((tube x i j hi hij, ∅) : Finset (Plaquette4D N) × Finset (Plaquette4D N)) := by
      unfold occ2
      refine Finset.mem_image.mpr ⟨(x, ⟨(0, i), hi⟩), ?_, hx⟩
      refine Finset.mem_union_left _ ?_
      show ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ∈ tube x i j hi hij
      unfold tube tubeSides
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have m1 : (1 : ℕ) ∈ occ2
        ((tube x i j hi hij, ∅) : Finset (Plaquette4D N) × Finset (Plaquette4D N)) := by
      unfold occ2
      refine Finset.mem_image.mpr ⟨(shiftSite4D x 0, ⟨(0, i), hi⟩), ?_, ?_⟩
      · refine Finset.mem_union_left _ ?_
        show ((shiftSite4D x 0, ⟨(0, i), hi⟩) : Plaquette4D N) ∈ tube x i j hi hij
        unfold tube tubeSides
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · show ((shiftSite4D x 0) 0).val = 1
        rw [shift_apply_same]
        exact hx1
    rcases h01 with h | h
    · exact h m0
    · exact h m1

end TubeSet

/-! ## Part 6. The terms at the product measure -/

section ProductMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma I0_one_empty (s : G → ℝ) (β : ℝ) :
    I0 (N := N) s β (fun _ : Link4D N → G ↦ (1 : ℝ)) ∅ = 1 := by
  unfold I0 wX
  simp only [Finset.prod_empty, mul_one]
  rw [integral_const, probReal_univ, one_smul]

theorem I0_one_eq_zero (hN : ∀ μ : Fin 4, 2 ≤ N μ) (hN0 : 3 ≤ N 0) {s : G → ℝ}
    (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (β : ℝ)
    {X : Finset (Plaquette4D N)} (hX : ∀ Q ∈ X, Q.2.1.1 = 0) (t : ZMod (N 0))
    (htime : ∀ Q ∈ X, Q.1 0 = t ∨ Q.1 0 = t + 1) (hne : X.Nonempty) :
    I0 s β (fun _ : Link4D N → G ↦ (1 : ℝ)) X = 0 := by
  unfold I0
  exact integral_wX_eq_zero_of_two_slabs hN hN0 (isCentralSym_rho hs β)
    (integral_rho hs.cont hs0 β) hX t htime hne continuous_const
    (fun ℓ _ _ ↦ noFeel_const ℓ 1)

theorem I0_cap_eq_zero (hN : ∀ μ : Fin 4, 2 ≤ N μ) (hN0 : 3 ≤ N 0) {s : G → ℝ}
    (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (β : ℝ) (x : Site4D N)
    {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j) {X : Finset (Plaquette4D N)}
    (hX : ∀ Q ∈ X, Q.2.1.1 = 0) (htime : ∀ Q ∈ X, Q.1 0 = x 0 ∨ Q.1 0 = x 0 + 1) :
    I0 s β (capObs s x hij) X = 0 := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · unfold I0 wX
    simp only [Finset.prod_empty, mul_one]
    show ∫ U : Link4D N → G, s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) ∂(linkHaar4D G N) = 0
    rw [integral_plaquette_eq_integral_haar hs.cont (x, ⟨(i, j), hij⟩) (hN _), hs0]
  · unfold I0
    refine integral_wX_eq_zero_of_two_slabs hN hN0 (isCentralSym_rho hs β)
      (integral_rho hs.cont hs0 β) hX (x 0) htime hne (continuous_capObs hs.cont x hij)
      (fun ℓ _ hℓ ↦ noFeel_capObs hij fun h ↦ ?_)
    have ht := (cap_link hi hij h).1
    rcases hℓ with h' | h'
    · exact zmod_add_one_ne (hN 0) (x 0) (by rw [← h', ht])
    · exact zmod_add_two_ne hN0 (x 0) (by rw [← h', ht])

theorem I0_capF_eq_zero (hN : ∀ μ : Fin 4, 3 ≤ N μ) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (β : ℝ) (x : Site4D N) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) {X : Finset (Plaquette4D N)}
    (hX : ∀ Q ∈ X, Q.2.1.1 = 0) (htime : ∀ Q ∈ X, Q.1 0 = x 0 ∨ Q.1 0 = x 0 + 1)
    (hcard : X.card ≤ 8) (hne : X ≠ tube x i j hi hij) {B : (Link4D N → G) → ℝ}
    (hB : Continuous B)
    (hBn : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → (ℓ.1 0 = x 0 ∨ ℓ.1 0 = x 0 + 1) → NoFeel ℓ B) :
    I0 s β (fun U ↦ capObs s x hij U * B U) X = 0 := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  have hnsub : ¬ tube x i j hi hij ⊆ X := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [card_tube hN2 x hi hij]; exact hcard)).symm
  unfold I0
  by_cases hlow : tubeSides x i j hi hij ⊆ X
  · have hup : ¬ tubeSides (shiftSite4D x 0) i j hi hij ⊆ X := fun h ↦
      hnsub (by unfold tube; exact Finset.union_subset hlow h)
    obtain ⟨S', hS', hS'X⟩ := Finset.not_subset.mp hup
    exact integral_cap_eq_zero_of_upper_missing hN hs.cont (isCentralSym_rho hs β)
      (integral_rho hs.cont hs0 β) x hi hij hX hlow hS' hS'X hB
      (fun ℓ h1 h2 ↦ hBn ℓ h1 (Or.inr h2))
  · obtain ⟨S, hS, hSX⟩ := Finset.not_subset.mp hlow
    exact integral_cap_eq_zero_of_lower_missing hN hs hs0 (isCentralSym_rho hs β).cont x hi hij
      hX htime hS hSX hB (fun ℓ h1 h2 ↦ hBn ℓ h1 (Or.inl h2))

/-- A function of mean `0` of one plaquette against the field picks the coefficient of that
plaquette. -/
theorem integral_hol_mul_Fobs (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s g : G → ℝ} (hs : Continuous s)
    (hg : Continuous g) (hg0 : ∫ u : G, g u ∂(probHaar G) = 0) (P : Plaquette4D N) (κ₀ : ℝ)
    (κ : Plaquette4D N → ℝ) :
    ∫ U : Link4D N → G, g (plaquetteHolonomy4D U P) * Fobs s κ₀ κ U ∂(linkHaar4D G N) =
      κ P * ∫ u : G, g u * s u ∂(probHaar G) := by
  have e : ∀ U : Link4D N → G, g (plaquetteHolonomy4D U P) * Fobs s κ₀ κ U =
      κ₀ * g (plaquetteHolonomy4D U P) + ∑ Q : Plaquette4D N,
        κ Q * (g (plaquetteHolonomy4D U P) * s (plaquetteHolonomy4D U Q)) := by
    intro U
    unfold Fobs
    rw [mul_add, Finset.mul_sum, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun Q _ ↦ by ring
  have hgP : Continuous (fun U : Link4D N → G ↦ g (plaquetteHolonomy4D U P)) :=
    hg.comp (continuous_plaquetteHolonomy4D G P)
  have i1 : Integrable (fun U : Link4D N → G ↦ κ₀ * g (plaquetteHolonomy4D U P))
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (continuous_const.mul hgP)
  have i2 : ∀ Q ∈ (Finset.univ : Finset (Plaquette4D N)), Integrable (fun U : Link4D N → G ↦
      κ Q * (g (plaquetteHolonomy4D U P) * s (plaquetteHolonomy4D U Q))) (linkHaar4D G N) :=
    fun Q _ ↦ integrable_continuous_linkHaar4D G
      (continuous_const.mul (hgP.mul (hs.comp (continuous_plaquetteHolonomy4D G Q))))
  have t1 : ∫ U : Link4D N → G, g (plaquetteHolonomy4D U P) ∂(linkHaar4D G N) = 0 := by
    rw [integral_plaquette_eq_integral_haar hg P (hN _), hg0]
  have t2 : ∀ Q : Plaquette4D N, Q ≠ P → ∫ U : Link4D N → G,
      g (plaquetteHolonomy4D U P) * s (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N) = 0 :=
    fun Q hQ ↦ by rw [integral_two_plaquettes hN (Ne.symm hQ) hg hs, hg0, zero_mul]
  have t3 : ∫ U : Link4D N → G,
      g (plaquetteHolonomy4D U P) * s (plaquetteHolonomy4D U P) ∂(linkHaar4D G N) =
      ∫ u : G, g u * s u ∂(probHaar G) :=
    integral_plaquette_eq_integral_haar (hg.mul hs) P (hN _)
  calc ∫ U : Link4D N → G, g (plaquetteHolonomy4D U P) * Fobs s κ₀ κ U ∂(linkHaar4D G N)
      = ∫ U : Link4D N → G, (κ₀ * g (plaquetteHolonomy4D U P) + ∑ Q : Plaquette4D N,
          κ Q * (g (plaquetteHolonomy4D U P) * s (plaquetteHolonomy4D U Q)))
            ∂(linkHaar4D G N) := integral_congr_ae (Filter.Eventually.of_forall e)
    _ = κ₀ * ∫ U : Link4D N → G, g (plaquetteHolonomy4D U P) ∂(linkHaar4D G N) +
          ∑ Q : Plaquette4D N, κ Q * ∫ U : Link4D N → G,
            g (plaquetteHolonomy4D U P) * s (plaquetteHolonomy4D U Q) ∂(linkHaar4D G N) := by
        rw [integral_add i1 (integrable_finsetSum _ i2), integral_const_mul,
          integral_finsetSum _ i2]
        congr 1
        exact Finset.sum_congr rfl fun Q _ ↦ integral_const_mul _ _
    _ = κ P * ∫ u : G, g u * s u ∂(probHaar G) := by
        rw [t1, mul_zero, zero_add, Finset.sum_eq_single P
          (fun Q _ hQ ↦ by rw [t2 Q hQ, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ P) h), t3]

/-- **THE TUBE.**  The cap, the eight sides with the plaquette function, and the field: the
coefficient of the plaquette two steps up times `∫ s^{⋆9} s`. -/
theorem integral_cap_tube_Fobs (hN : ∀ μ : Fin 4, 3 ≤ N μ) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (x : Site4D N) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) (κ₀ : ℝ) {κ : Plaquette4D N → ℝ}
    (hκ : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → (ℓ.1 0 = x 0 ∨ ℓ.1 0 = x 0 + 1) →
      ∀ Q, κ Q ≠ 0 → ¬ LinkIn ℓ Q) :
    ∫ U : Link4D N → G, capObs s x hij U * Fobs s κ₀ κ U * wX s (tube x i j hi hij) U
        ∂(linkHaar4D G N) =
      κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
        ∫ g : G, cvPow s 8 g * s g ∂(probHaar G) := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  have hF : Continuous (Fobs (N := N) s κ₀ κ) := continuous_Fobs hs.cont κ₀ κ
  have hFn : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → (ℓ.1 0 = x 0 ∨ ℓ.1 0 = x 0 + 1) →
      NoFeel ℓ (Fobs s κ₀ κ) := fun ℓ h1 h2 ↦ noFeel_Fobs s κ₀ (hκ ℓ h1 h2)
  have step1 : ∫ U : Link4D N → G, capObs s x hij U * Fobs s κ₀ κ U *
        wX s (tube x i j hi hij) U ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) *
          (∏ Q ∈ tubeSides x i j hi hij, s (plaquetteHolonomy4D U Q)) *
          (∏ Q ∈ tubeSides (shiftSite4D x 0) i j hi hij, s (plaquetteHolonomy4D U Q)) *
          Fobs s κ₀ κ U ∂(linkHaar4D G N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show capObs s x hij U * Fobs s κ₀ κ U * wX s (tube x i j hi hij) U = _
    unfold capObs wX tube
    rw [Finset.prod_union (tube_disjoint (hN2 0) x hi hij)]
    ring
  rw [step1, integral_tube hN2 (hN 0) hs hs x hi hij hF hFn, layer_layer_eq]
  exact integral_hol_mul_Fobs hN2 hs.cont (isCentralSym_cvPow hs 8).cont
    (integral_cvPow_eq_zero hs hs0 8) _ κ₀ κ

/-- The product of `ρ` over a set against `β^{|X|}` times the product of `s`. -/
lemma abs_wX_rho_sub_le {s : G → ℝ} (hs : Continuous s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0)
    {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β) (hβM : β * M ≤ 1)
    (X : Finset (Plaquette4D N)) (U : Link4D N → G) :
    |wX (rho s β) X U - β ^ X.card * wX s X U| ≤
      (X.card : ℝ) * (3 * M ^ 2 * β ^ 2) * (3 * M * β) ^ (X.card - 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have e : β ^ X.card * wX s X U = ∏ Q ∈ X, β * s (plaquetteHolonomy4D U Q) := by
    unfold wX
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [e]
  unfold wX
  refine abs_prod_sub_prod_le X (fun Q ↦ rho s β (plaquetteHolonomy4D U Q))
    (fun Q ↦ β * s (plaquetteHolonomy4D U Q)) (by positivity) (by positivity)
    (fun Q _ ↦ abs_rho_le hs hs0 hM hβ0 hβM _) (fun Q _ ↦ ?_)
    (fun Q _ ↦ abs_rho_sub_le hs hs0 hM hβ0 hβM _)
  have h := abs_mul_le_of_bound hM hβ0 (plaquetteHolonomy4D U Q)
  have h2 := mul_nonneg hβ0 hM0
  show |β * s (plaquetteHolonomy4D U Q)| ≤ 3 * M * β
  linarith

end ProductMeasure

/-! ## Part 7. The bounds of a term -/

section TermBounds

lemma abs_mul_sub_mul_le {a a' b b' D B A' E : ℝ} (ha : |a - a'| ≤ D) (hb : |b| ≤ B)
    (ha' : |a'| ≤ A') (hbb : |b - b'| ≤ E) (hD : 0 ≤ D) (hA' : 0 ≤ A') :
    |a * b - a' * b'| ≤ D * B + A' * E := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  calc |(a - a') * b + a' * (b - b')| ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ ≤ D * B + A' * E := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul ha hb (abs_nonneg _) hD)
          (mul_le_mul ha' hbb (abs_nonneg _) hA')

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The size of a term. -/
theorem abs_termP_le {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1) (n : ℕ) {c : ℝ}
    (hc : ∀ g : G, |rho s β g| ≤ c) {Ao Ai : (Link4D N → G) → ℝ} {Mo Mi : ℝ}
    (hMo : ∀ U, |Ao U| ≤ Mo) (hMi : ∀ U, |Ai U| ≤ Mi)
    (p : Finset (Plaquette4D N) × Finset (Plaquette4D N)) :
    |termP s β n Ao Ai p| ≤ 18 * (Mo * Mi) * c ^ (p.1.card + p.2.card) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 1)
  have hMo0 : 0 ≤ Mo := (abs_nonneg _).trans (hMo fun _ ↦ 1)
  have hMi0 : 0 ≤ Mi := (abs_nonneg _).trans (hMi fun _ ↦ 1)
  have h1 : ∀ U : Link4D N → G, |(fun _ : Link4D N → G ↦ (1 : ℝ)) U| ≤ 1 := fun U ↦ by
    show |(1 : ℝ)| ≤ 1
    rw [abs_one]
  have hoi : ∀ U : Link4D N → G, |(fun U ↦ Ao U * Ai U) U| ≤ Mo * Mi := fun U ↦ by
    show |Ao U * Ai U| ≤ Mo * Mi
    rw [abs_mul]
    exact mul_le_mul (hMo U) (hMi U) (abs_nonneg _) hMo0
  have b1 := abs_IA_le hM hβ0 hβK n hc h1 p.2
  have b2 := abs_IA_le hM hβ0 hβK n hc hoi p.1
  have b3 := abs_IA_le hM hβ0 hβK n hc hMo p.1
  have b4 := abs_IA_le hM hβ0 hβK n hc hMi p.2
  unfold termP
  calc |IA s β n (fun _ ↦ 1) p.2 * IA s β n (fun U ↦ Ao U * Ai U) p.1 -
        IA s β n Ao p.1 * IA s β n Ai p.2|
      ≤ |IA s β n (fun _ ↦ 1) p.2 * IA s β n (fun U ↦ Ao U * Ai U) p.1| +
        |IA s β n Ao p.1 * IA s β n Ai p.2| := abs_sub _ _
    _ ≤ 1 * 3 * c ^ p.2.card * (Mo * Mi * 3 * c ^ p.1.card) +
        Mo * 3 * c ^ p.1.card * (Mi * 3 * c ^ p.2.card) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul b1 b2 (abs_nonneg _) (by positivity))
          (mul_le_mul b3 b4 (abs_nonneg _) (by positivity))
    _ = 18 * (Mo * Mi) * c ^ (p.1.card + p.2.card) := by
        rw [pow_add]
        ring

/-- A term against the term with the rest of the weight replaced by `1`. -/
theorem abs_termP_sub_le {s : G → ℝ} (hs : IsCentralSym s) {M : ℝ} (hM : ∀ g : G, |s g| ≤ M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1) (n : ℕ) {c : ℝ}
    (hc : ∀ g : G, |rho s β g| ≤ c) {Ao Ai : (Link4D N → G) → ℝ} (hAo : Continuous Ao)
    (hAi : Continuous Ai) {Mo Mi : ℝ} (hMo : ∀ U, |Ao U| ≤ Mo) (hMi : ∀ U, |Ai U| ≤ Mi)
    (p : Finset (Plaquette4D N) × Finset (Plaquette4D N)) :
    |termP s β n Ao Ai p -
        (I0 s β (fun _ ↦ 1) p.2 * I0 s β (fun U ↦ Ao U * Ai U) p.1 -
          I0 s β Ao p.1 * I0 s β Ai p.2)| ≤
      16 * (β * (Fintype.card (Plaquette4D N) * M)) * (Mo * Mi) *
        c ^ (p.1.card + p.2.card) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 1)
  have hMo0 : 0 ≤ Mo := (abs_nonneg _).trans (hMo fun _ ↦ 1)
  have hMi0 : 0 ≤ Mi := (abs_nonneg _).trans (hMi fun _ ↦ 1)
  have hK0 : (0 : ℝ) ≤ (Fintype.card (Plaquette4D N) : ℝ) := Nat.cast_nonneg _
  have h1 : ∀ U : Link4D N → G, |(fun _ : Link4D N → G ↦ (1 : ℝ)) U| ≤ 1 := fun U ↦ by
    show |(1 : ℝ)| ≤ 1
    rw [abs_one]
  have hoi : ∀ U : Link4D N → G, |(fun U ↦ Ao U * Ai U) U| ≤ Mo * Mi := fun U ↦ by
    show |Ao U * Ai U| ≤ Mo * Mi
    rw [abs_mul]
    exact mul_le_mul (hMo U) (hMi U) (abs_nonneg _) hMo0
  have c1 : Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) := continuous_const
  have a1 := abs_IA_sub_I0_le hs hM hβ0 hβK n hc c1 h1 p.2
  have a2 := abs_IA_le hM hβ0 hβK n hc hoi p.1
  have a3 := abs_I0_le hc h1 p.2
  have a4 := abs_IA_sub_I0_le hs hM hβ0 hβK n hc (hAo.mul hAi) hoi p.1
  have a5 := abs_IA_sub_I0_le hs hM hβ0 hβK n hc hAo hMo p.1
  have a6 := abs_IA_le hM hβ0 hβK n hc hMi p.2
  have a7 := abs_I0_le hc hMo p.1
  have a8 := abs_IA_sub_I0_le hs hM hβ0 hβK n hc hAi hMi p.2
  have f1 := abs_mul_sub_mul_le a1 a2 a3 a4 (by positivity) (by positivity)
  have f2 := abs_mul_sub_mul_le a5 a6 a7 a8 (by positivity) (by positivity)
  unfold termP
  have e : IA s β n (fun _ ↦ 1) p.2 * IA s β n (fun U ↦ Ao U * Ai U) p.1 -
        IA s β n Ao p.1 * IA s β n Ai p.2 -
      (I0 s β (fun _ ↦ 1) p.2 * I0 s β (fun U ↦ Ao U * Ai U) p.1 -
        I0 s β Ao p.1 * I0 s β Ai p.2) =
      (IA s β n (fun _ ↦ 1) p.2 * IA s β n (fun U ↦ Ao U * Ai U) p.1 -
        I0 s β (fun _ ↦ 1) p.2 * I0 s β (fun U ↦ Ao U * Ai U) p.1) -
      (IA s β n Ao p.1 * IA s β n Ai p.2 - I0 s β Ao p.1 * I0 s β Ai p.2) := by ring
  rw [e]
  calc |(IA s β n (fun _ ↦ 1) p.2 * IA s β n (fun U ↦ Ao U * Ai U) p.1 -
          I0 s β (fun _ ↦ 1) p.2 * I0 s β (fun U ↦ Ao U * Ai U) p.1) -
        (IA s β n Ao p.1 * IA s β n Ai p.2 - I0 s β Ao p.1 * I0 s β Ai p.2)|
      ≤ |IA s β n (fun _ ↦ 1) p.2 * IA s β n (fun U ↦ Ao U * Ai U) p.1 -
          I0 s β (fun _ ↦ 1) p.2 * I0 s β (fun U ↦ Ao U * Ai U) p.1| +
        |IA s β n Ao p.1 * IA s β n Ai p.2 - I0 s β Ao p.1 * I0 s β Ai p.2| := abs_sub _ _
    _ ≤ (1 * (2 * (β * (Fintype.card (Plaquette4D N) * M))) * c ^ p.2.card *
            (Mo * Mi * 3 * c ^ p.1.card) +
          1 * c ^ p.2.card *
            (Mo * Mi * (2 * (β * (Fintype.card (Plaquette4D N) * M))) * c ^ p.1.card)) +
        (Mo * (2 * (β * (Fintype.card (Plaquette4D N) * M))) * c ^ p.1.card *
            (Mi * 3 * c ^ p.2.card) +
          Mo * c ^ p.1.card *
            (Mi * (2 * (β * (Fintype.card (Plaquette4D N) * M))) * c ^ p.2.card)) :=
        add_le_add f1 f2
    _ = 16 * (β * (Fintype.card (Plaquette4D N) * M)) * (Mo * Mi) *
          c ^ (p.1.card + p.2.card) := by
        rw [pow_add]
        ring

end TermBounds

/-! ## Part 8. The pairs -/

/-- The constant of the law. -/
def lawConst (K M MF : ℝ) : ℝ :=
  18 * (M * MF) * (3 * M) ^ 9 + 16 * (K * M) * (M * MF) * (3 * M) ^ 8 +
    M * MF * (8 * (3 * M ^ 2) * (3 * M) ^ 7)

section Pairs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **A PAIR THAT IS NOT THE TUBE COSTS `β⁹`.** -/
theorem abs_termP_le_law (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ}
    (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) {M : ℝ} (hM : ∀ g : G, |s g| ≤ M)
    (x : Site4D N) (hx : (x 0).val = 0) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    (κ₀ : ℝ) {κ : Plaquette4D N → ℝ} (hκ : ∀ Q, κ Q ≠ 0 → Win n Q) {MF : ℝ}
    (hMF : ∀ U : Link4D N → G, |Fobs s κ₀ κ U| ≤ MF)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1)
    (hβM : β * M ≤ 1) (hc1 : 3 * M * β ≤ 1)
    {p : Finset (Plaquette4D N) × Finset (Plaquette4D N)} (hp : p ∈ PP (N := N) n)
    (hnd : ¬ Dec n (occ2 p)) (hne : p ≠ (tube x i j hi hij, ∅)) :
    |termP s β n (capObs s x hij) (Fobs s κ₀ κ) p| ≤
      lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
  obtain ⟨X, X'⟩ := p
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMF fun _ ↦ 1)
  have hK0 : (0 : ℝ) ≤ (Fintype.card (Plaquette4D N) : ℝ) := Nat.cast_nonneg _
  have hb9 : 0 ≤ β ^ 9 := pow_nonneg hβ0 9
  have hE1 : 0 ≤ 18 * (M * MF) * (3 * M) ^ 9 := by positivity
  have hE2 : 0 ≤ 16 * ((Fintype.card (Plaquette4D N) : ℝ) * M) * (M * MF) * (3 * M) ^ 8 := by
    positivity
  have hE3 : 0 ≤ M * MF * (8 * (3 * M ^ 2) * (3 * M) ^ 7) := by positivity
  have hL0 : 0 ≤ lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
    unfold lawConst
    exact mul_nonneg (by linarith) hb9
  have hc : ∀ g : G, |rho s β g| ≤ 3 * M * β := fun g ↦ abs_rho_le hs.cont hs0 hM hβ0 hβM g
  have hc0 : 0 ≤ 3 * M * β := by positivity
  have hψc : Continuous (capObs (N := N) s x hij) := continuous_capObs hs.cont x hij
  have hFc : Continuous (Fobs (N := N) s κ₀ κ) := continuous_Fobs hs.cont κ₀ κ
  have hψb : ∀ U : Link4D N → G, |capObs s x hij U| ≤ M := fun U ↦ hM _
  unfold PP at hp
  have hXX' := Finset.mem_product.mp hp
  have hXsub : X ⊆ tlO (Tset n) := Finset.mem_powerset.mp hXX'.1
  have hX'sub : X' ⊆ tlO (Tset n) := Finset.mem_powerset.mp hXX'.2
  have hXtl : ∀ Q ∈ X, Q.2.1.1 = 0 := fun Q hQ ↦ (subset_tlO_iff.mp hXsub Q hQ).1
  have hX'tl : ∀ Q ∈ X', Q.2.1.1 = 0 := fun Q hQ ↦ (subset_tlO_iff.mp hX'sub Q hQ).1
  by_cases hbig : 9 ≤ X.card + X'.card
  · have h : |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (X, X')| ≤
        18 * (M * MF) * (3 * M * β) ^ (X.card + X'.card) :=
      abs_termP_le hM hβ0 hβK n hc hψb hMF (X, X')
    have hpow : (3 * M * β) ^ (X.card + X'.card) ≤ (3 * M * β) ^ 9 :=
      pow_le_pow_of_le_one hc0 hc1 hbig
    calc |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (X, X')|
        ≤ 18 * (M * MF) * (3 * M * β) ^ (X.card + X'.card) := h
      _ ≤ 18 * (M * MF) * (3 * M * β) ^ 9 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 18 * (M * MF) * (3 * M) ^ 9 * β ^ 9 := by ring
      _ ≤ lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
          refine mul_le_mul_of_nonneg_right ?_ hb9
          unfold lawConst
          linarith
  · have hsmall : X.card + X'.card ≤ 8 := by omega
    have hψt : ∀ z : Site4D N, (z 0).val ∈ Tset n →
        NoFeel (z, (0 : Fin 4)) (capObs s x hij) :=
      fun z _ ↦ noFeel_capObs hij fun h ↦ (cap_link hi hij h).2 rfl
    have hFt : ∀ z : Site4D N, (z 0).val ∈ Tset n →
        NoFeel (z, (0 : Fin 4)) (Fobs s κ₀ κ) :=
      fun z hz ↦ noFeel_Fobs s κ₀ fun Q hQ ↦ win_not_linkIn_time (hκ Q hQ) hz
    by_cases hth : Thin X
    · have z1 : IA s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) X = 0 :=
        IA_eq_zero_of_thin hN hev hs hs0 β hXsub hth (hψc.mul hFc)
          (fun z hz ↦ (hψt z hz).mul (hFt z hz))
      have z2 : IA s β n (capObs s x hij) X = 0 :=
        IA_eq_zero_of_thin hN hev hs hs0 β hXsub hth hψc hψt
      have hz : termP s β n (capObs s x hij) (Fobs s κ₀ κ) (X, X') = 0 := by
        show IA s β n (fun _ ↦ 1) X' * IA s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) X -
          IA s β n (capObs s x hij) X * IA s β n (Fobs s κ₀ κ) X' = 0
        rw [z1, z2, mul_zero, zero_mul, sub_zero]
      rw [hz, abs_zero]
      exact hL0
    by_cases hth' : Thin X'
    · have z1 : IA s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) X' = 0 :=
        IA_eq_zero_of_thin hN hev hs hs0 β hX'sub hth' continuous_const
          (fun z _ ↦ noFeel_const _ 1)
      have z2 : IA s β n (Fobs s κ₀ κ) X' = 0 :=
        IA_eq_zero_of_thin hN hev hs hs0 β hX'sub hth' hFc hFt
      have hz : termP s β n (capObs s x hij) (Fobs s κ₀ κ) (X, X') = 0 := by
        show IA s β n (fun _ ↦ 1) X' * IA s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) X -
          IA s β n (capObs s x hij) X * IA s β n (Fobs s κ₀ κ) X' = 0
        rw [z1, z2, zero_mul, mul_zero, sub_zero]
      rw [hz, abs_zero]
      exact hL0
    obtain ⟨⟨Q0, hQ0, hQ0t⟩, ⟨Q1, hQ1, hQ1t⟩⟩ := near_of_not_dec hn hnd hsmall
    have hx1 : (x 0 + 1).val = 1 := by
      have h := val_add_one_of_lt (a := x 0) (by omega) (by omega)
      omega
    have e0 : Q0.1 0 = x 0 := ZMod.val_injective (N 0) (by rw [hQ0t, hx])
    have e1 : Q1.1 0 = x 0 + 1 := ZMod.val_injective (N 0) (by rw [hQ1t, hx1])
    obtain ⟨h8, hT, hT'⟩ := two_slabs_of_small hth hth'
      (zmod_add_one_ne (hN2 0) (x 0)).symm ⟨Q0, hQ0, e0⟩ ⟨Q1, hQ1, e1⟩ hsmall
    have hψ0 : I0 s β (capObs s x hij) X = 0 :=
      I0_cap_eq_zero hN2 (hN 0) hs hs0 β x hi hij hXtl hT
    have hFs : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → (ℓ.1 0 = x 0 ∨ ℓ.1 0 = x 0 + 1) →
        NoFeel ℓ (Fobs s κ₀ κ) := by
      intro ℓ h1 h2
      refine noFeel_Fobs s κ₀ fun Q hQ ↦ ?_
      have hz : (ℓ.1 0).val ≤ 1 := by
        rcases h2 with h | h
        · rw [h]
          omega
        · rw [h]
          omega
      exact win_not_linkIn_space hN0 (by omega) (hκ Q hQ) h1 hz
    have key : I0 s β (fun _ ↦ 1) X' * I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) X -
        I0 s β (capObs s x hij) X * I0 s β (Fobs s κ₀ κ) X' = 0 := by
      rw [hψ0, zero_mul, sub_zero]
      rcases X'.eq_empty_or_nonempty with hX'e | hne'
      · have hXne : X ≠ tube x i j hi hij := fun h ↦ hne (by rw [h, hX'e])
        rw [I0_capF_eq_zero hN hs hs0 β x hi hij hXtl hT (by omega) hXne hFc hFs, mul_zero]
      · rw [I0_one_eq_zero hN2 (hN 0) hs hs0 β hX'tl (x 0) hT' hne', zero_mul]
    have happ : |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (X, X') -
        (I0 s β (fun _ ↦ 1) X' * I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) X -
          I0 s β (capObs s x hij) X * I0 s β (Fobs s κ₀ κ) X')| ≤
        16 * (β * (Fintype.card (Plaquette4D N) * M)) * (M * MF) *
          (3 * M * β) ^ (X.card + X'.card) :=
      abs_termP_sub_le hs hM hβ0 hβK n hc hψc hFc hψb hMF (X, X')
    rw [key, sub_zero, h8] at happ
    calc |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (X, X')|
        ≤ 16 * (β * (Fintype.card (Plaquette4D N) * M)) * (M * MF) * (3 * M * β) ^ 8 := happ
      _ = 16 * ((Fintype.card (Plaquette4D N) : ℝ) * M) * (M * MF) * (3 * M) ^ 8 * β ^ 9 := by
          ring
      _ ≤ lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
          refine mul_le_mul_of_nonneg_right ?_ hb9
          unfold lawConst
          linarith

/-- **THE TUBE GIVES `β⁸ κ(P₂) ∫ s^{⋆9} s` UP TO `β⁹`.** -/
theorem abs_termP_star_sub_le (hN : ∀ μ : Fin 4, 3 ≤ N μ) {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 8 ≤ n) {s : G → ℝ} (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0)
    {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) (x : Site4D N) (hx : (x 0).val = 0) {i j : Fin 4}
    (hi : (0 : Fin 4) < i) (hij : i < j) (κ₀ : ℝ) {κ : Plaquette4D N → ℝ}
    (hκ : ∀ Q, κ Q ≠ 0 → Win n Q) {MF : ℝ} (hMF : ∀ U : Link4D N → G, |Fobs s κ₀ κ U| ≤ MF)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1)
    (hβM : β * M ≤ 1) :
    |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (tube x i j hi hij, ∅) -
        β ^ 8 * (κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
          ∫ g : G, cvPow s 8 g * s g ∂(probHaar G))| ≤
      lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMF fun _ ↦ 1)
  have hK0 : (0 : ℝ) ≤ (Fintype.card (Plaquette4D N) : ℝ) := Nat.cast_nonneg _
  have hb9 : 0 ≤ β ^ 9 := pow_nonneg hβ0 9
  have hE1 : 0 ≤ 18 * (M * MF) * (3 * M) ^ 9 := by positivity
  have hρ : IsCentralSym (rho s β) := isCentralSym_rho hs β
  have hc : ∀ g : G, |rho s β g| ≤ 3 * M * β := fun g ↦ abs_rho_le hs.cont hs0 hM hβ0 hβM g
  have hψc : Continuous (capObs (N := N) s x hij) := continuous_capObs hs.cont x hij
  have hFc : Continuous (Fobs (N := N) s κ₀ κ) := continuous_Fobs hs.cont κ₀ κ
  have hψb : ∀ U : Link4D N → G, |capObs s x hij U| ≤ M := fun U ↦ hM _
  have hx1 : (x 0 + 1).val = 1 := by
    have h := val_add_one_of_lt (a := x 0) (by omega) (by omega)
    omega
  have hκs : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → (ℓ.1 0 = x 0 ∨ ℓ.1 0 = x 0 + 1) →
      ∀ Q, κ Q ≠ 0 → ¬ LinkIn ℓ Q := by
    intro ℓ h1 h2 Q hQ
    have hz : (ℓ.1 0).val ≤ 1 := by
      rcases h2 with h | h
      · rw [h]
        omega
      · rw [h]
        omega
    exact win_not_linkIn_space hN0 (by omega) (hκ Q hQ) h1 hz
  have e1 : I0 s β (capObs s x hij) (tube x i j hi hij) = 0 :=
    I0_cap_eq_zero hN2 (hN 0) hs hs0 β x hi hij (fun Q hQ ↦ (tube_mem hi hij hQ).1)
      (fun Q hQ ↦ (tube_mem hi hij hQ).2)
  have e2 : I0 (N := N) s β (fun _ : Link4D N → G ↦ (1 : ℝ)) ∅ = 1 := I0_one_empty s β
  have happ : |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (tube x i j hi hij, ∅) -
      (I0 s β (fun _ ↦ 1) ∅ *
          I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (tube x i j hi hij) -
        I0 s β (capObs s x hij) (tube x i j hi hij) * I0 s β (Fobs s κ₀ κ) ∅)| ≤
      16 * (β * (Fintype.card (Plaquette4D N) * M)) * (M * MF) *
        (3 * M * β) ^ ((tube x i j hi hij).card + (∅ : Finset (Plaquette4D N)).card) :=
    abs_termP_sub_le hs hM hβ0 hβK n hc hψc hFc hψb hMF (tube x i j hi hij, ∅)
  rw [e1, e2, one_mul, zero_mul, sub_zero, card_tube hN2 x hi hij, Finset.card_empty] at happ
  have happ' : |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (tube x i j hi hij, ∅) -
      I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (tube x i j hi hij)| ≤
      16 * (β * (Fintype.card (Plaquette4D N) * M)) * (M * MF) * (3 * M * β) ^ 8 := happ
  have hmain := integral_cap_tube_Fobs hN hs hs0 x hi hij κ₀ (κ := κ) hκs
  have h' : ∀ U : Link4D N → G,
      |wX (rho s β) (tube x i j hi hij) U - β ^ 8 * wX s (tube x i j hi hij) U| ≤
        8 * (3 * M ^ 2 * β ^ 2) * (3 * M * β) ^ 7 := by
    intro U
    have h := abs_wX_rho_sub_le hs.cont hs0 hM hβ0 hβM (tube x i j hi hij) U
    rw [card_tube hN2 x hi hij] at h
    exact_mod_cast h
  have hdiff : |I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (tube x i j hi hij) -
      β ^ 8 * (κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
        ∫ g : G, cvPow s 8 g * s g ∂(probHaar G))| ≤
      M * MF * (8 * (3 * M ^ 2 * β ^ 2) * (3 * M * β) ^ 7) := by
    rw [← hmain]
    have i1 : Integrable (fun U : Link4D N → G ↦
        capObs s x hij U * Fobs s κ₀ κ U * wX (rho s β) (tube x i j hi hij) U)
        (linkHaar4D G N) := integrable_continuous_linkHaar4D G
      ((hψc.mul hFc).mul (continuous_wX hρ.cont (tube x i j hi hij)))
    have i2 : Integrable (fun U : Link4D N → G ↦
        β ^ 8 * (capObs s x hij U * Fobs s κ₀ κ U * wX s (tube x i j hi hij) U))
        (linkHaar4D G N) := integrable_continuous_linkHaar4D G
      (continuous_const.mul ((hψc.mul hFc).mul (continuous_wX hs.cont (tube x i j hi hij))))
    have e : I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (tube x i j hi hij) -
        β ^ 8 * ∫ U : Link4D N → G,
          capObs s x hij U * Fobs s κ₀ κ U * wX s (tube x i j hi hij) U ∂(linkHaar4D G N) =
        ∫ U : Link4D N → G, capObs s x hij U * Fobs s κ₀ κ U *
          (wX (rho s β) (tube x i j hi hij) U - β ^ 8 * wX s (tube x i j hi hij) U)
            ∂(linkHaar4D G N) := by
      have h1 : ∫ U : Link4D N → G, capObs s x hij U * Fobs s κ₀ κ U *
            (wX (rho s β) (tube x i j hi hij) U - β ^ 8 * wX s (tube x i j hi hij) U)
              ∂(linkHaar4D G N) =
          ∫ U : Link4D N → G,
            (capObs s x hij U * Fobs s κ₀ κ U * wX (rho s β) (tube x i j hi hij) U -
              β ^ 8 * (capObs s x hij U * Fobs s κ₀ κ U * wX s (tube x i j hi hij) U))
                ∂(linkHaar4D G N) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
      rw [h1, integral_sub i1 i2, integral_const_mul]
      rfl
    rw [e]
    have h := norm_integral_le_of_norm_le_const (μ := linkHaar4D G N)
      (f := fun U : Link4D N → G ↦ capObs s x hij U * Fobs s κ₀ κ U *
        (wX (rho s β) (tube x i j hi hij) U - β ^ 8 * wX s (tube x i j hi hij) U))
      (C := M * MF * (8 * (3 * M ^ 2 * β ^ 2) * (3 * M * β) ^ 7))
      (Filter.Eventually.of_forall fun U ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hψb U) (hMF U) (abs_nonneg _) hM0) (h' U)
          (abs_nonneg _) (mul_nonneg hM0 hMF0))
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact h
  calc |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (tube x i j hi hij, ∅) -
        β ^ 8 * (κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
          ∫ g : G, cvPow s 8 g * s g ∂(probHaar G))|
      = |(termP s β n (capObs s x hij) (Fobs s κ₀ κ) (tube x i j hi hij, ∅) -
          I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (tube x i j hi hij)) +
        (I0 s β (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (tube x i j hi hij) -
          β ^ 8 * (κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
            ∫ g : G, cvPow s 8 g * s g ∂(probHaar G)))| := by
        congr 1
        ring
    _ ≤ 16 * (β * (Fintype.card (Plaquette4D N) * M)) * (M * MF) * (3 * M * β) ^ 8 +
        M * MF * (8 * (3 * M ^ 2 * β ^ 2) * (3 * M * β) ^ 7) :=
        (abs_add_le _ _).trans (add_le_add happ' hdiff)
    _ = (16 * ((Fintype.card (Plaquette4D N) : ℝ) * M) * (M * MF) * (3 * M) ^ 8 +
          M * MF * (8 * (3 * M ^ 2) * (3 * M) ^ 7)) * β ^ 9 := by ring
    _ ≤ lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
        refine mul_le_mul_of_nonneg_right ?_ hb9
        unfold lawConst
        linarith

end Pairs

/-! ## Part 9. The law -/

section Law

lemma ne_zero_of_abs_sub_le {D C a β : ℝ} (hβ : 0 < β) (hβa : β * (C + 1) ≤ |a|)
    (h : |D - β ^ 8 * a| ≤ C * β ^ 9) : D ≠ 0 := by
  intro hD
  have hpos : 0 < β ^ 8 := pow_pos hβ 8
  rw [hD, zero_sub, abs_neg, abs_mul, abs_of_pos hpos] at h
  have h2 : β ^ 8 * |a| ≤ β ^ 8 * (C * β) := by
    calc β ^ 8 * |a| ≤ C * β ^ 9 := h
      _ = β ^ 8 * (C * β) := by ring
  have h3 : |a| ≤ C * β := le_of_mul_le_mul_left h2 hpos
  linarith

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THEOREM T, THE LAW AT STRONG COUPLING.** -/
theorem one_step_law (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ}
    (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) {M : ℝ} (hM : ∀ g : G, |s g| ≤ M)
    (x : Site4D N) (hx : (x 0).val = 0) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    (κ₀ : ℝ) {κ : Plaquette4D N → ℝ} (hκ : ∀ Q, κ Q ≠ 0 → Win n Q) {MF : ℝ}
    (hMF : ∀ U : Link4D N → G, |Fobs s κ₀ κ U| ≤ MF)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1)
    (hβM : β * M ≤ 1) (hc1 : 3 * M * β ≤ 1) :
    |NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) *
          NO s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (Tset n) -
        NO s β n (capObs s x hij) (Tset n) * NO s β n (Fobs s κ₀ κ) (Tset n) -
      β ^ 8 * (κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
        ∫ g : G, cvPow s 8 g * s g ∂(probHaar G))| ≤
      ((PP (N := N) n).card : ℝ) * (lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9) := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMF fun _ ↦ 1)
  have hK0 : (0 : ℝ) ≤ (Fintype.card (Plaquette4D N) : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
    unfold lawConst
    positivity
  have hψc : Continuous (capObs (N := N) s x hij) := continuous_capObs hs.cont x hij
  have hFc : Continuous (Fobs (N := N) s κ₀ κ) := continuous_Fobs hs.cont κ₀ κ
  have hout : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (fun e ↦ ¬ Rin (blockS (N := N) t₁ t₂) e) (capObs s x hij) :=
    fun t₁ t₂ _ _ _ ↦ dependsOn_capObs s x hi hij (by unfold blockS; omega)
  have hin : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (Rin (blockS (N := N) t₁ t₂)) (Fobs s κ₀ κ) :=
    fun t₁ t₂ h1 h2 _ ↦ dependsOn_Fobs s κ₀ fun Q hQ ℓ hℓ ↦
      rin_of_plaqIn (win_plaqIn hN0 (hκ Q hQ) h1 h2) hℓ
  have hsum := cov_numerator_eq_sum_nonDec hs β hN0 (by omega) hψc hFc hout hin
  have hmem := pstar_mem (N := N) hN0 (by omega) hx hi hij
  rw [hsum, ← Finset.add_sum_erase _ _ hmem]
  have h1 := abs_termP_star_sub_le hN hN0 hn hs hs0 hM x hx hi hij κ₀ hκ hMF hβ0 hβK hβM
  have h2 : ∀ p ∈ ((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
        (tube x i j hi hij, ∅),
      |termP s β n (capObs s x hij) (Fobs s κ₀ κ) p| ≤
        lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 := by
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
    exact abs_termP_le_law hN hev hN0 hn hs hs0 hM x hx hi hij κ₀ hκ hMF hβ0 hβK hβM hc1
      hp'.1 hp'.2 (Finset.ne_of_mem_erase hp)
  have hcard : (((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
      (tube x i j hi hij, ∅)).card + 1 ≤ (PP (N := N) n).card := by
    have e1 := Finset.card_erase_of_mem hmem
    have e2 := Finset.card_filter_le (PP (N := N) n) (fun p ↦ ¬ Dec n (occ2 p))
    have e3 : 0 < ((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hcardR : ((((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
      (tube x i j hi hij, ∅)).card : ℝ) + 1 ≤ ((PP (N := N) n).card : ℝ) := by
    exact_mod_cast hcard
  calc |termP s β n (capObs s x hij) (Fobs s κ₀ κ) (tube x i j hi hij, ∅) +
          ∑ p ∈ ((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
            (tube x i j hi hij, ∅), termP s β n (capObs s x hij) (Fobs s κ₀ κ) p -
        β ^ 8 * (κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
          ∫ g : G, cvPow s 8 g * s g ∂(probHaar G))|
      = |(termP s β n (capObs s x hij) (Fobs s κ₀ κ) (tube x i j hi hij, ∅) -
          β ^ 8 * (κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
            ∫ g : G, cvPow s 8 g * s g ∂(probHaar G))) +
        ∑ p ∈ ((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
          (tube x i j hi hij, ∅), termP s β n (capObs s x hij) (Fobs s κ₀ κ) p| := by
        congr 1
        ring
    _ ≤ lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 +
        ∑ p ∈ ((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
          (tube x i j hi hij, ∅), |termP s β n (capObs s x hij) (Fobs s κ₀ κ) p| :=
        (abs_add_le _ _).trans (add_le_add h1 (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 +
        ∑ _p ∈ ((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
          (tube x i j hi hij, ∅), lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9 :=
        add_le_add le_rfl (Finset.sum_le_sum h2)
    _ = ((((PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p))).erase
          (tube x i j hi hij, ∅)).card + 1 : ℝ) *
        (lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ((PP (N := N) n).card : ℝ) * (lawConst (Fintype.card (Plaquette4D N)) M MF * β ^ 9) :=
        mul_le_mul_of_nonneg_right hcardR hL0

/-- **THE COVARIANCE IS NOT ZERO AT SMALL POSITIVE COUPLING.** -/
theorem one_step_covariance_ne_zero (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0)
    (x : Site4D N) (hx : (x 0).val = 0) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    (κ₀ : ℝ) {κ : Plaquette4D N → ℝ} (hκ : ∀ Q, κ Q ≠ 0 → Win n Q)
    (hκ2 : κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) ≠ 0) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ β : ℝ, 0 < β → β ≤ b₁ →
      ymExpect4D G s β N (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) -
        ymExpect4D G s β N (capObs s x hij) * ymExpect4D G s β N (Fobs s κ₀ κ) ≠ 0 := by
  classical
  obtain ⟨M, hMub⟩ := (isCompact_range (continuous_abs.comp hs.cont)).bddAbove
  have hM : ∀ g : G, |s g| ≤ M := fun g ↦ hMub (Set.mem_range_self g)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hK0 : (0 : ℝ) ≤ (Fintype.card (Plaquette4D N) : ℝ) := Nat.cast_nonneg _
  have hMF : ∀ U : Link4D N → G,
      |Fobs s κ₀ κ U| ≤ |κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M := abs_Fobs_le hM κ₀ κ
  have hMF0 : 0 ≤ |κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M := (abs_nonneg _).trans (hMF fun _ ↦ 1)
  have hm : 0 < ∫ g : G, cvPow s 8 g * s g ∂(probHaar G) := cvPow_eight_pairing_pos hs h1
  have ha : κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
      ∫ g : G, cvPow s 8 g * s g ∂(probHaar G) ≠ 0 := mul_ne_zero hκ2 hm.ne'
  have hD : 0 < (Fintype.card (Plaquette4D N) : ℝ) * M + 3 * M + 1 := by positivity
  have hC0 : 0 ≤ ((PP (N := N) n).card : ℝ) *
      lawConst (Fintype.card (Plaquette4D N)) M (|κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M) := by
    unfold lawConst
    positivity
  have hC1 : 0 < ((PP (N := N) n).card : ℝ) *
      lawConst (Fintype.card (Plaquette4D N)) M (|κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M) + 1 := by
    linarith
  refine ⟨min (1 / ((Fintype.card (Plaquette4D N) : ℝ) * M + 3 * M + 1))
    (|κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
      ∫ g : G, cvPow s 8 g * s g ∂(probHaar G)| /
      (((PP (N := N) n).card : ℝ) *
        lawConst (Fintype.card (Plaquette4D N)) M (|κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M) + 1)),
    lt_min (one_div_pos.mpr hD) (div_pos (abs_pos.mpr ha) hC1), fun β hβ hβle ↦ ?_⟩
  have hβ0 : 0 ≤ β := hβ.le
  have hb : β * ((Fintype.card (Plaquette4D N) : ℝ) * M + 3 * M + 1) ≤ 1 := by
    calc β * ((Fintype.card (Plaquette4D N) : ℝ) * M + 3 * M + 1)
        ≤ 1 / ((Fintype.card (Plaquette4D N) : ℝ) * M + 3 * M + 1) *
          ((Fintype.card (Plaquette4D N) : ℝ) * M + 3 * M + 1) :=
          mul_le_mul_of_nonneg_right (hβle.trans (min_le_left _ _)) hD.le
      _ = 1 := one_div_mul_cancel hD.ne'
  have p1 : 0 ≤ β * M := mul_nonneg hβ0 hM0
  have p2 : 0 ≤ β * ((Fintype.card (Plaquette4D N) : ℝ) * M) :=
    mul_nonneg hβ0 (mul_nonneg hK0 hM0)
  have hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1 := by linarith
  have hβM : β * M ≤ 1 := by linarith
  have hc1 : 3 * M * β ≤ 1 := by linarith
  have hβa : β * (((PP (N := N) n).card : ℝ) *
      lawConst (Fintype.card (Plaquette4D N)) M (|κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M) + 1) ≤
      |κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
        ∫ g : G, cvPow s 8 g * s g ∂(probHaar G)| := by
    have h := mul_le_mul_of_nonneg_right (hβle.trans (min_le_right _ _)) hC1.le
    have e : |κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
        ∫ g : G, cvPow s 8 g * s g ∂(probHaar G)| /
        (((PP (N := N) n).card : ℝ) *
          lawConst (Fintype.card (Plaquette4D N)) M (|κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M) + 1) *
        (((PP (N := N) n).card : ℝ) *
          lawConst (Fintype.card (Plaquette4D N)) M (|κ₀| + ∑ Q : Plaquette4D N, |κ Q| * M) + 1) =
        |κ (shiftSite4D (shiftSite4D x 0) 0, ⟨(i, j), hij⟩) *
          ∫ g : G, cvPow s 8 g * s g ∂(probHaar G)| := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hC1.ne', mul_one]
    rw [e] at h
    exact h
  have hlaw := one_step_law hN hev hN0 hn hs hs0 hM x hx hi hij κ₀ hκ hMF hβ0 hβK hβM hc1
  rw [← mul_assoc ((PP (N := N) n).card : ℝ)] at hlaw
  have hDne := ne_zero_of_abs_sub_le hβ hβa hlaw
  have eψF : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
        (capObs s x hij U * Fobs s κ₀ κ U) ∂(linkHaar4D G N) =
      a0 s β ^ (tlO (N := N) (Tset n)).card *
        NO s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (Tset n) :=
    integral_boltzmann_mul hs.cont hs0 β n _
  have eψ : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * capObs s x hij U ∂(linkHaar4D G N) =
      a0 s β ^ (tlO (N := N) (Tset n)).card * NO s β n (capObs s x hij) (Tset n) :=
    integral_boltzmann_mul hs.cont hs0 β n _
  have eF : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * Fobs s κ₀ κ U ∂(linkHaar4D G N) =
      a0 s β ^ (tlO (N := N) (Tset n)).card * NO s β n (Fobs s κ₀ κ) (Tset n) :=
    integral_boltzmann_mul hs.cont hs0 β n _
  have eZ : wilsonPartition4D G s β N =
      a0 s β ^ (tlO (N := N) (Tset n)).card *
        NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) := by
    rw [← integral_boltzmann_mul hs.cont hs0 β n (fun _ : Link4D N → G ↦ (1 : ℝ))]
    unfold wilsonPartition4D
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show wilsonBoltzmann4D s β U = wilsonBoltzmann4D s β U * 1
    rw [mul_one]
  have hZ := wilsonPartition4D_pos G hs.cont β N
  have hA : 0 < a0 s β ^ (tlO (N := N) (Tset n)).card := pow_pos (a0_pos hs.cont hs0 β) _
  have hn1 : NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) ≠ 0 := by
    intro h0
    rw [eZ, h0, mul_zero] at hZ
    exact lt_irrefl _ hZ
  intro hcov
  apply hDne
  have hcov' : NO s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (Tset n) /
        NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) -
      NO s β n (capObs s x hij) (Tset n) / NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) *
        (NO s β n (Fobs s κ₀ κ) (Tset n) /
          NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n)) = 0 := by
    have h := hcov
    unfold ymExpect4D at h
    rw [eψF, eψ, eF, eZ, mul_div_mul_left _ _ hA.ne', mul_div_mul_left _ _ hA.ne',
      mul_div_mul_left _ _ hA.ne'] at h
    exact h
  have hinv : NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) *
      (NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n))⁻¹ = 1 := mul_inv_cancel₀ hn1
  calc NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) *
          NO s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (Tset n) -
        NO s β n (capObs s x hij) (Tset n) * NO s β n (Fobs s κ₀ κ) (Tset n)
      = (NO s β n (fun U ↦ capObs s x hij U * Fobs s κ₀ κ U) (Tset n) /
            NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) -
          NO s β n (capObs s x hij) (Tset n) /
              NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) *
            (NO s β n (Fobs s κ₀ κ) (Tset n) /
              NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n))) *
        NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) ^ 2 := by
        field_simp
    _ = 0 := by rw [hcov', zero_mul]

end Law

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.IA_eq_zero_of_thin
#print axioms Aperanton.OneStep4D.two_slabs_of_small
#print axioms Aperanton.OneStep4D.integral_cap_tube_Fobs
#print axioms Aperanton.OneStep4D.abs_termP_le_law
#print axioms Aperanton.OneStep4D.abs_termP_star_sub_le
#print axioms Aperanton.OneStep4D.one_step_law
#print axioms Aperanton.OneStep4D.one_step_covariance_ne_zero
