/-
  Aperanton/OneStepCancel4D.lean -- THE CANCELLATION: THE PAIRS OF SETS OF PLAQUETTES WHOSE SLABS
  MISS ONE OF THE TWO NEAR SLABS AND ONE OF THE FAR SLABS SUM TO ZERO IN THE NUMERATOR OF THE
  COVARIANCE.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), item 3 of its route; part of prediction S4.

  Part 1.  The block of the times `t₁ < t ≤ t₂`, `blockS`; `val_succ_cases`; `crossing_val`: a
    plaquette with a time side that is neither inside nor outside sits in the slab `t₁` or `t₂`.
  Part 2.  `Dec n O`: the set `O` of slabs misses `0` or `1`, and misses a far slab.
    `NO_cut`: for such `O ⊆ Tset n`, an `Aout` outside and an `Ain` inside every such block,
       `NO 1 O · NO (Aout · Ain) O = NO Aout O · NO Ain O`  (`cut_covariance_zero`).
  Part 3.  `PP n`, the pairs of sets of plaquettes; `occ2`, the slabs a pair occupies;
    `termP`, the term of a pair.
    `cov_expand`: for `O ⊆ Tset n` the numerator at `O` is the sum of the terms of the pairs
       whose slabs lie in `O`.
    `sum_term_fiber_eq_zero`: by induction on `O`, the pairs whose slabs are EXACTLY a `Dec` set
       sum to `0`.
    `cov_numerator_eq_sum_nonDec`: the numerator at `Tset n` is the sum over the pairs whose
       slabs are not `Dec`.

  What is NOT in this module.  No bound and no law.  The four-dimensional continuum gap is not
  proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepWeight4D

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

/-! ## Part 1. The block between two cuts -/

section BlockS

variable {N : Fin 4 → ℕ}

/-- The times strictly after `t₁` and up to `t₂`. -/
def blockS (t₁ t₂ : ℕ) (t : ZMod (N 0)) : Prop := t₁ < t.val ∧ t.val ≤ t₂

lemma val_succ_cases {M : ℕ} [NeZero M] (hM : 2 ≤ M) (a : ZMod M) :
    (a.val + 1 < M ∧ (a + 1).val = a.val + 1) ∨ (a.val + 1 = M ∧ (a + 1).val = 0) := by
  have : Fact (1 < M) := ⟨by omega⟩
  have hlt := ZMod.val_lt a
  have h1 : (a + 1).val = (a.val + 1) % M := by rw [ZMod.val_add, ZMod.val_one]
  rcases Nat.lt_or_ge (a.val + 1) M with h | h
  · left
    exact ⟨h, by rw [h1, Nat.mod_eq_of_lt h]⟩
  · right
    have e : a.val + 1 = M := by omega
    exact ⟨e, by rw [h1, e, Nat.mod_self]⟩

variable [∀ μ, NeZero (N μ)]

/-- A time whose block membership differs from that of the next time is `t₁` or `t₂`. -/
lemma crossing_val {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (ht₂ : t₂ < N 0) (a : ZMod (N 0))
    (h1 : ¬ (blockS (N := N) t₁ t₂ a ∧ blockS (N := N) t₁ t₂ (a + 1)))
    (h2 : ¬ (¬ blockS (N := N) t₁ t₂ a ∧ ¬ blockS (N := N) t₁ t₂ (a + 1))) :
    a.val = t₁ ∨ a.val = t₂ := by
  unfold blockS at h1 h2
  rcases val_succ_cases (by omega) a with ⟨hlt, hv⟩ | ⟨heq, hv⟩
  · rw [hv] at h1 h2
    omega
  · rw [hv] at h1 h2
    omega

end BlockS

/-! ## Part 2. The cut for the slab weights -/

/-- The set `O` of slabs misses one of the two near slabs `0`, `1` and one of the far slabs
`n - 1 … 2n - 1`. -/
def Dec (n : ℕ) (O : Finset ℕ) : Prop :=
  (0 ∉ O ∨ 1 ∉ O) ∧ ∃ t ∈ Finset.Icc (n - 1) (2 * n - 1), t ∉ O

instance instDecidablePredDec (n : ℕ) : DecidablePred (Dec n) := fun O ↦ by
  unfold Dec
  infer_instance

lemma Dec.mono {n : ℕ} {O O' : Finset ℕ} (h : Dec n O) (hsub : O' ⊆ O) : Dec n O' := by
  obtain ⟨h1, t, ht, htO⟩ := h
  refine ⟨?_, t, ht, fun h' ↦ htO (hsub h')⟩
  rcases h1 with h0 | h0
  · exact Or.inl fun h' ↦ h0 (hsub h')
  · exact Or.inr fun h' ↦ h0 (hsub h')

section Cut

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE CUT FOR THE SLAB WEIGHTS.**  If the slabs of `O` miss a near slab and a far slab,
`Aout` depends only on the links outside every block between such cuts and `Ain` only on the links
inside, then `NO 1 O · NO (Aout · Ain) O = NO Aout O · NO Ain O`. -/
theorem NO_cut {s : G → ℝ} (β : ℝ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 3 ≤ n)
    {Aout Ain : (Link4D N → G) → ℝ}
    (hout : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (fun e ↦ ¬ Rin (blockS (N := N) t₁ t₂) e) Aout)
    (hin : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (Rin (blockS (N := N) t₁ t₂)) Ain)
    {O : Finset ℕ} (hDec : Dec n O) :
    NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) O * NO s β n (fun U ↦ Aout U * Ain U) O =
      NO s β n Aout O * NO s β n Ain O := by
  classical
  obtain ⟨hnear, t₂, ht₂, ht₂O⟩ := hDec
  rw [Finset.mem_Icc] at ht₂
  obtain ⟨t₁, ht₁le, ht₁O⟩ : ∃ t₁ : ℕ, t₁ ≤ 1 ∧ t₁ ∉ O := by
    rcases hnear with h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, le_rfl, h⟩
  have ht₁T : t₁ ∈ Tset n := by
    unfold Tset
    refine Finset.mem_union_left _ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht₁le with h | h
    · rw [h]
      simp
    · rw [h]
      simp
  have ht₂T : t₂ ∈ Tset n := by
    unfold Tset
    exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ht₂)
  obtain ⟨g, hg⟩ : ∃ g : Plaquette4D N → G → ℝ, g = fun Q u ↦
      (if Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n then 1 else Real.exp (β * s u)) *
        (if Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ O then 1 + rho s β u else 1) := ⟨_, rfl⟩
  have hprod : ∀ U : Link4D N → G,
      ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q) =
        restE s β n U * ∏ Q ∈ tlO O, (1 + rho s β (plaquetteHolonomy4D U Q)) := by
    intro U
    rw [hg]
    show ∏ Q : Plaquette4D N,
        ((if Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n then 1
            else Real.exp (β * s (plaquetteHolonomy4D U Q))) *
          (if Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ O then 1 + rho s β (plaquetteHolonomy4D U Q)
            else 1)) = _
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold restE
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun Q _ ↦ ?_
      by_cases c : Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n
      · simp only [c, not_true_eq_false, and_self, ↓reduceIte]
      · simp only [c, not_false_eq_true, ↓reduceIte]
    · unfold tlO
      rw [Finset.prod_filter]
  have h12 : t₁ < t₂ := by omega
  have ht₂N : t₂ < N 0 := by omega
  have hcross : ∀ Q : Plaquette4D N, ¬ PlaqIn (blockS (N := N) t₁ t₂) Q →
      ¬ PlaqOut (blockS (N := N) t₁ t₂) Q → g Q = fun _ ↦ 1 := by
    intro Q hI hOut
    unfold PlaqIn at hI
    unfold PlaqOut at hOut
    by_cases hQ : Q.2.1.1 = 0
    · simp only [hQ, ↓reduceIte] at hI hOut
      have hv := crossing_val h12 ht₂N (Q.1 0) hI hOut
      have hT : (Q.1 0).val ∈ Tset n := by
        rcases hv with h | h
        · rw [h]
          exact ht₁T
        · rw [h]
          exact ht₂T
      have hnO : (Q.1 0).val ∉ O := by
        rcases hv with h | h
        · rw [h]
          exact ht₁O
        · rw [h]
          exact ht₂O
      rw [hg]
      funext u
      simp only [hQ, hT, hnO, and_self, and_false, ↓reduceIte, mul_one]
    · simp only [hQ, ↓reduceIte] at hI hOut
      exact absurd hI hOut
  have key := cut_covariance_zero (blockS (N := N) t₁ t₂) g hcross
    (hin t₁ t₂ ht₁le ht₂.1 ht₂.2) (hout t₁ t₂ ht₁le ht₂.1 ht₂.2)
  have c1 : NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) O =
      ∫ U : Link4D N → G, ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
        ∂(linkHaar4D G N) := by
    unfold NO
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show 1 * restE s β n U * ∏ Q ∈ tlO O, (1 + rho s β (plaquetteHolonomy4D U Q)) =
      ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
    rw [hprod U]
    ring
  have c2 : NO s β n (fun U ↦ Aout U * Ain U) O =
      ∫ U : Link4D N → G,
        Ain U * Aout U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
          ∂(linkHaar4D G N) := by
    unfold NO
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show Aout U * Ain U * restE s β n U * ∏ Q ∈ tlO O, (1 + rho s β (plaquetteHolonomy4D U Q)) =
      Ain U * Aout U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
    rw [hprod U]
    ring
  have c3 : NO s β n Aout O =
      ∫ U : Link4D N → G, Aout U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
        ∂(linkHaar4D G N) := by
    unfold NO
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show Aout U * restE s β n U * ∏ Q ∈ tlO O, (1 + rho s β (plaquetteHolonomy4D U Q)) =
      Aout U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
    rw [hprod U]
    ring
  have c4 : NO s β n Ain O =
      ∫ U : Link4D N → G, Ain U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
        ∂(linkHaar4D G N) := by
    unfold NO
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show Ain U * restE s β n U * ∏ Q ∈ tlO O, (1 + rho s β (plaquetteHolonomy4D U Q)) =
      Ain U * ∏ Q : Plaquette4D N, g Q (plaquetteHolonomy4D U Q)
    rw [hprod U]
    ring
  rw [c1, c2, c3, c4, key]
  ring

end Cut

/-! ## Part 3. The pairs and the induction -/

section Pairs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The pairs of sets of plaquettes with a time side in the slabs of `Tset n`. -/
def PP (n : ℕ) : Finset (Finset (Plaquette4D N) × Finset (Plaquette4D N)) :=
  (tlO (N := N) (Tset n)).powerset ×ˢ (tlO (N := N) (Tset n)).powerset

/-- The slabs that a pair occupies. -/
def occ2 (p : Finset (Plaquette4D N) × Finset (Plaquette4D N)) : Finset ℕ :=
  (p.1 ∪ p.2).image (fun Q : Plaquette4D N ↦ (Q.1 0).val)

/-- The term of a pair in the numerator of the covariance of `Aout` and `Ain`. -/
def termP (s : G → ℝ) (β : ℝ) (n : ℕ) (Aout Ain : (Link4D N → G) → ℝ)
    (p : Finset (Plaquette4D N) × Finset (Plaquette4D N)) : ℝ :=
  IA s β n (fun _ ↦ 1) p.2 * IA s β n (fun U ↦ Aout U * Ain U) p.1 -
    IA s β n Aout p.1 * IA s β n Ain p.2

omit [∀ μ, NeZero (N μ)] in
lemma subset_tlO_iff {X : Finset (Plaquette4D N)} {O : Finset ℕ} [∀ μ, NeZero (N μ)] :
    X ⊆ tlO O ↔ ∀ Q ∈ X, Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ O := by
  unfold tlO
  constructor
  · intro h Q hQ
    exact (Finset.mem_filter.mp (h hQ)).2
  · intro h Q hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ Q, h Q hQ⟩

omit [∀ μ, NeZero (N μ)] in
lemma occ2_subset_iff {p : Finset (Plaquette4D N) × Finset (Plaquette4D N)} {O : Finset ℕ} :
    occ2 p ⊆ O ↔ (∀ Q ∈ p.1, (Q.1 0).val ∈ O) ∧ ∀ Q ∈ p.2, (Q.1 0).val ∈ O := by
  unfold occ2
  rw [Finset.image_subset_iff]
  constructor
  · intro h
    exact ⟨fun Q hQ ↦ h Q (Finset.mem_union_left _ hQ),
      fun Q hQ ↦ h Q (Finset.mem_union_right _ hQ)⟩
  · rintro ⟨h1, h2⟩ Q hQ
    rcases Finset.mem_union.mp hQ with h | h
    · exact h1 Q h
    · exact h2 Q h

lemma mem_PP_filter_iff {n : ℕ} {O : Finset ℕ} (hO : O ⊆ Tset n)
    {p : Finset (Plaquette4D N) × Finset (Plaquette4D N)} :
    p ∈ (PP (N := N) n).filter (fun p ↦ occ2 p ⊆ O) ↔
      p ∈ (tlO (N := N) O).powerset ×ˢ (tlO (N := N) O).powerset := by
  unfold PP
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_powerset,
    Finset.mem_powerset, Finset.mem_powerset, Finset.mem_powerset, subset_tlO_iff,
    subset_tlO_iff, subset_tlO_iff, subset_tlO_iff, occ2_subset_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun Q hQ ↦ ⟨(h1 Q hQ).1, h3 Q hQ⟩, fun Q hQ ↦ ⟨(h2 Q hQ).1, h4 Q hQ⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun Q hQ ↦ ⟨(h1 Q hQ).1, hO (h1 Q hQ).2⟩,
      fun Q hQ ↦ ⟨(h2 Q hQ).1, hO (h2 Q hQ).2⟩⟩,
      fun Q hQ ↦ (h1 Q hQ).2, fun Q hQ ↦ (h2 Q hQ).2⟩

lemma occ2_subset_Tset {n : ℕ} {p : Finset (Plaquette4D N) × Finset (Plaquette4D N)}
    (hp : p ∈ PP (N := N) n) : occ2 p ⊆ Tset n := by
  unfold PP at hp
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset, subset_tlO_iff,
    subset_tlO_iff] at hp
  rw [occ2_subset_iff]
  exact ⟨fun Q hQ ↦ (hp.1 Q hQ).2, fun Q hQ ↦ (hp.2 Q hQ).2⟩

/-- For `O ⊆ Tset n`, the numerator at `O` is the sum of the terms of the pairs whose slabs lie
in `O`. -/
theorem cov_expand {s : G → ℝ} (hs : IsCentralSym s) (β : ℝ) (n : ℕ)
    {Aout Ain : (Link4D N → G) → ℝ} (hAout : Continuous Aout) (hAin : Continuous Ain)
    {O : Finset ℕ} (hO : O ⊆ Tset n) :
    NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) O * NO s β n (fun U ↦ Aout U * Ain U) O -
        NO s β n Aout O * NO s β n Ain O =
      ∑ p ∈ (PP (N := N) n).filter (fun p ↦ occ2 p ⊆ O), termP s β n Aout Ain p := by
  classical
  have hset : (PP (N := N) n).filter (fun p ↦ occ2 p ⊆ O) =
      (tlO (N := N) O).powerset ×ˢ (tlO (N := N) O).powerset :=
    Finset.ext fun p ↦ mem_PP_filter_iff hO
  have hc : Continuous (fun U : Link4D N → G ↦ Aout U * Ain U) := hAout.mul hAin
  rw [hset, Finset.sum_product, NO_eq_sum hs β n continuous_const O,
    NO_eq_sum hs β n hc O, NO_eq_sum hs β n hAout O, NO_eq_sum hs β n hAin O,
    Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := (tlO (N := N) O).powerset) (t := (tlO (N := N) O).powerset)
    (f := fun X' X ↦ IA s β n (fun _ ↦ 1) X' * IA s β n (fun U ↦ Aout U * Ain U) X),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  rfl

/-- **THE PAIRS WHOSE SLABS ARE EXACTLY A SET THAT MISSES A NEAR AND A FAR SLAB SUM TO ZERO.** -/
theorem sum_term_fiber_eq_zero {s : G → ℝ} (hs : IsCentralSym s) (β : ℝ) {n : ℕ}
    (hN0 : N 0 = 2 * n) (hn : 3 ≤ n) {Aout Ain : (Link4D N → G) → ℝ}
    (hAout : Continuous Aout) (hAin : Continuous Ain)
    (hout : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (fun e ↦ ¬ Rin (blockS (N := N) t₁ t₂) e) Aout)
    (hin : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (Rin (blockS (N := N) t₁ t₂)) Ain)
    (O : Finset ℕ) (hO : O ⊆ Tset n) (hDec : Dec n O) :
    ∑ p ∈ (PP (N := N) n).filter (fun p ↦ occ2 p = O), termP s β n Aout Ain p = 0 := by
  classical
  induction O using Finset.strongInduction with
  | H O ih =>
    have h0 : ∑ p ∈ (PP (N := N) n).filter (fun p ↦ occ2 p ⊆ O), termP s β n Aout Ain p = 0 := by
      rw [← cov_expand hs β n hAout hAin hO, NO_cut β hN0 hn hout hin hDec, sub_self]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (PP (N := N) n).filter (fun p ↦ occ2 p ⊆ O)) (t := O.powerset) (g := occ2)
      (fun p hp ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp hp).2)
      (termP s β n Aout Ain)
    rw [h0] at hfib
    have hinner : ∀ O' ∈ O.powerset,
        ∑ p ∈ ((PP (N := N) n).filter (fun p ↦ occ2 p ⊆ O)).filter (fun p ↦ occ2 p = O'),
          termP s β n Aout Ain p =
        ∑ p ∈ (PP (N := N) n).filter (fun p ↦ occ2 p = O'), termP s β n Aout Ain p := by
      intro O' hO'
      have hsub : O' ⊆ O := Finset.mem_powerset.mp hO'
      congr 1
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun p _ ↦ ?_
      constructor
      · exact fun h ↦ h.2
      · exact fun h ↦ ⟨by rw [h]; exact hsub, h⟩
    rw [Finset.sum_congr rfl hinner] at hfib
    rw [← Finset.add_sum_erase O.powerset _ (Finset.mem_powerset.mpr (Finset.Subset.refl O))]
      at hfib
    have hrest : ∑ O' ∈ O.powerset.erase O,
        ∑ p ∈ (PP (N := N) n).filter (fun p ↦ occ2 p = O'), termP s β n Aout Ain p = 0 := by
      refine Finset.sum_eq_zero fun O' hO' ↦ ?_
      have hsub : O' ⊆ O := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hO')
      have hne : O' ≠ O := Finset.ne_of_mem_erase hO'
      exact ih O' (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (hsub.trans hO)
        (hDec.mono hsub)
    rw [hrest, add_zero] at hfib
    exact hfib

/-- **THE NUMERATOR IS THE SUM OVER THE PAIRS WHOSE SLABS CONNECT.** -/
theorem cov_numerator_eq_sum_nonDec {s : G → ℝ} (hs : IsCentralSym s) (β : ℝ) {n : ℕ}
    (hN0 : N 0 = 2 * n) (hn : 3 ≤ n) {Aout Ain : (Link4D N → G) → ℝ}
    (hAout : Continuous Aout) (hAin : Continuous Ain)
    (hout : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (fun e ↦ ¬ Rin (blockS (N := N) t₁ t₂) e) Aout)
    (hin : ∀ t₁ t₂ : ℕ, t₁ ≤ 1 → n - 1 ≤ t₂ → t₂ ≤ 2 * n - 1 →
      DependsOn (Rin (blockS (N := N) t₁ t₂)) Ain) :
    NO s β n (fun _ : Link4D N → G ↦ (1 : ℝ)) (Tset n) * NO s β n (fun U ↦ Aout U * Ain U) (Tset n) -
        NO s β n Aout (Tset n) * NO s β n Ain (Tset n) =
      ∑ p ∈ (PP (N := N) n).filter (fun p ↦ ¬ Dec n (occ2 p)), termP s β n Aout Ain p := by
  classical
  rw [cov_expand hs β n hAout hAin (Finset.Subset.refl (Tset n))]
  have hall : (PP (N := N) n).filter (fun p ↦ occ2 p ⊆ Tset n) = PP (N := N) n :=
    Finset.filter_true_of_mem fun p hp ↦ occ2_subset_Tset hp
  rw [hall, ← Finset.sum_filter_add_sum_filter_not (PP (N := N) n)
    (fun p ↦ Dec n (occ2 p)) (termP s β n Aout Ain)]
  have hzero : ∑ p ∈ (PP (N := N) n).filter (fun p ↦ Dec n (occ2 p)),
      termP s β n Aout Ain p = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (PP (N := N) n).filter (fun p ↦ Dec n (occ2 p)))
      (t := (Tset n).powerset.filter (Dec n)) (g := occ2)
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (occ2_subset_Tset (Finset.mem_filter.mp hp).1),
          (Finset.mem_filter.mp hp).2⟩)
      (termP s β n Aout Ain)
    rw [← hfib]
    refine Finset.sum_eq_zero fun O' hO' ↦ ?_
    have hO'T : O' ⊆ Tset n := Finset.mem_powerset.mp (Finset.mem_filter.mp hO').1
    have hO'D : Dec n O' := (Finset.mem_filter.mp hO').2
    have hset : ((PP (N := N) n).filter (fun p ↦ Dec n (occ2 p))).filter (fun p ↦ occ2 p = O') =
        (PP (N := N) n).filter (fun p ↦ occ2 p = O') := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun p _ ↦ ?_
      constructor
      · exact fun h ↦ h.2
      · exact fun h ↦ ⟨by rw [h]; exact hO'D, h⟩
    rw [hset]
    exact sum_term_fiber_eq_zero hs β hN0 hn hAout hAin hout hin O' hO'T hO'D
  rw [hzero, zero_add]

end Pairs

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.NO_cut
#print axioms Aperanton.OneStep4D.cov_expand
#print axioms Aperanton.OneStep4D.sum_term_fiber_eq_zero
#print axioms Aperanton.OneStep4D.cov_numerator_eq_sum_nonDec
