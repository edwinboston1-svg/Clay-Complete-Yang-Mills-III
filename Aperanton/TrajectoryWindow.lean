/-
  Aperanton/TrajectoryWindow.lean -- THE SEQUENCE LEMMA IN THE FORM THE CHAIN USES (LEMMA A′, THE
  TRAJECTORY FORM), derived from `CouplingTransient.window_of_bounded_transient`.

  Staked alone first: `STDLIB/build/aperanton/desktop_trajectory_window_stake.txt` (`d84015ec1`,
  2026-11-11 11:06 EST; its Addenda I and II, `29d27b1e4` and `78a7a60a7`).  The record of the
  first runs: `STDLIB/build/aperanton/desktop_trajectory_window.2026-11-11a.record`.  The text
  below is that of `STDLIB/build/aperanton/desktop_trajectory_window.lean` (2026-11-11), brought
  into the library on 2026-11-21: the namespace is now `Aperanton.TrajectoryWindow`, the import
  is the one module it uses, the lines are within one hundred characters.  No statement changed.

  `CouplingTransient.window_of_bounded_transient` takes the shift's bound and continuity for
  EVERY history of couplings in the window.  The analytic lemmas of the sequence statement have
  the shape of a bound and a continuity along the histories that the flow produces from a bare
  value.  This module derives, FROM that theorem and changing nothing of it, the form whose
  hypotheses speak only of bare values whose trajectory stayed in the window.

  WHOSE IT IS.  The statement is the agents' archive's Lemma A′ (2026-11-02, M3/WORK.md 5.2;
  second reading M3R/REVIEW.md 2a).  The proof is the archive's second reader's (M3R/REVIEW.md
  2b; M3R/M3RBridge.lean, written and never run): read the shift of step `k` as a function of
  the bare value; on the closed set `D (k + 1)` of bare values whose trajectory stayed in the
  window it is continuous and within `ρ` of `a (k + 1)`; extend it by Tietze's theorem with the
  same bounds; feed the re-encoded shift to the checked theorem; at the bare value returned the
  two flows agree, by induction.  Added to that bridge: the cross-scale clause among the
  conclusions, the window and the membership in `D (K + 1)` stated beside it.

  WHAT THIS IS NOT.  It is a statement about real sequences.  No lattice object occurs in it:
  it binds neither `ymExpect4D` nor `swapDefect4D`, and its hypotheses `h1` (continuity of the
  shifts on the window sets) and `h3` (the shifts within `ρ` of the transient there) are proved
  for no lattice flow here.  `(UNB)` is not proved.  The four-dimensional continuum Yang–Mills
  mass gap is not proved.  No proof hole, no custom postulate, no kernel-bypass evaluator.
-/
import Aperanton.CouplingTransient

set_option linter.style.header false
set_option autoImplicit false

open CouplingSequence CouplingTransient Set

namespace Aperanton.TrajectoryWindow

/-- the true trajectory: the shift of step k read as a function of the bare value -/
noncomputable def traj (bt : ℕ → ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => traj bt x₀ k - bt (k + 1) x₀

theorem traj_zero (bt : ℕ → ℝ → ℝ) (x₀ : ℝ) : traj bt x₀ 0 = x₀ := rfl

theorem traj_succ (bt : ℕ → ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    traj bt x₀ (k + 1) = traj bt x₀ k - bt (k + 1) x₀ := rfl

/-- the bare values whose trajectory is in the window at the steps 0, …, k − 1 -/
def D (bt : ℕ → ℝ → ℝ) (Xmin : ℝ) (k : ℕ) : Set ℝ := {x₀ | ∀ j < k, Xmin ≤ traj bt x₀ j}

theorem mem_D (bt : ℕ → ℝ → ℝ) (Xmin : ℝ) (k : ℕ) (x₀ : ℝ) :
    x₀ ∈ D bt Xmin k ↔ ∀ j < k, Xmin ≤ traj bt x₀ j := Iff.rfl

theorem D_zero (bt : ℕ → ℝ → ℝ) (Xmin : ℝ) : D bt Xmin 0 = univ := by
  ext x₀
  constructor
  · intro _
    exact mem_univ x₀
  · intro _
    rw [mem_D]
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)

theorem D_succ (bt : ℕ → ℝ → ℝ) (Xmin : ℝ) (k : ℕ) :
    D bt Xmin (k + 1) = D bt Xmin k ∩ (fun x₀ => traj bt x₀ k) ⁻¹' Ici Xmin := by
  ext x₀
  constructor
  · intro h
    rw [mem_D] at h
    refine Set.mem_inter ?_ ?_
    · rw [mem_D]
      intro j hj
      exact h j (Nat.lt_succ_of_lt hj)
    · change Xmin ≤ traj bt x₀ k
      exact h k (Nat.lt_succ_self k)
  · intro hx
    rcases hx with ⟨h, hk⟩
    rw [mem_D] at h
    rw [mem_D]
    intro j hj
    rcases Nat.lt_or_ge j k with hjk | hjk
    · exact h j hjk
    · have hjeq : j = k := by omega
      rw [hjeq]
      exact hk

theorem D_anti (bt : ℕ → ℝ → ℝ) (Xmin : ℝ) {j k : ℕ} (h : j ≤ k) :
    D bt Xmin k ⊆ D bt Xmin j := by
  intro x₀ hx
  rw [mem_D] at hx
  rw [mem_D]
  intro i hi
  exact hx i (by omega)

/-- Lemma A′'s closedness step: every D k is closed and the trajectory is continuous on it -/
theorem closed_and_cont (bt : ℕ → ℝ → ℝ) (Xmin : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1))) :
    ∀ k, IsClosed (D bt Xmin k) ∧ ContinuousOn (fun x₀ => traj bt x₀ k) (D bt Xmin k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [D_zero]
      exact isClosed_univ
    · have hid : (fun x₀ : ℝ => traj bt x₀ 0) = fun x₀ => x₀ := by
        funext x₀
        rfl
      rw [hid]
      exact continuous_id.continuousOn
  | succ k ih =>
    obtain ⟨hcl, hco⟩ := ih
    have hcl' : IsClosed (D bt Xmin (k + 1)) := by
      rw [D_succ]
      exact hco.preimage_isClosed_of_isClosed hcl isClosed_Ici
    refine ⟨hcl', ?_⟩
    have hsub : D bt Xmin (k + 1) ⊆ D bt Xmin k := D_anti bt Xmin (Nat.le_succ k)
    have hfun : (fun x₀ : ℝ => traj bt x₀ (k + 1)) =
        fun x₀ => traj bt x₀ k - bt (k + 1) x₀ := by
      funext x₀
      rfl
    rw [hfun]
    exact (hco.mono hsub).sub (h1 k)

/-- Tietze: the trajectory shift, continuous and bounded on the closed D (k+1), extends to ℝ
with the same bounds -/
theorem tietze_extend (bt : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (Xmin ρ : ℝ) (hρ : 0 ≤ ρ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3 : ∀ k, ∀ x ∈ D bt Xmin (k + 1),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ) :
    ∀ k, ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, a (k + 1) - ρ ≤ g x ∧ g x ≤ a (k + 1) + ρ) ∧
      ∀ x ∈ D bt Xmin (k + 1), g x = bt (k + 1) x := by
  intro k
  have hcl : IsClosed (D bt Xmin (k + 1)) := (closed_and_cont bt Xmin h1 (k + 1)).1
  have hcont : Continuous (fun x : D bt Xmin (k + 1) => bt (k + 1) (x : ℝ)) :=
    (h1 k).comp_continuous continuous_subtype_val (fun x => x.2)
  let fc : C(D bt Xmin (k + 1), ℝ) := ⟨fun x => bt (k + 1) (x : ℝ), hcont⟩
  have hfc : ∀ x : D bt Xmin (k + 1), fc x = bt (k + 1) (x : ℝ) := fun _ => rfl
  have hft : ∀ x : D bt Xmin (k + 1), fc x ∈ Icc (a (k + 1) - ρ) (a (k + 1) + ρ) := by
    intro x
    rw [hfc x]
    exact Set.mem_Icc.2 (h3 k x.1 x.2)
  have hne : (Icc (a (k + 1) - ρ) (a (k + 1) + ρ)).Nonempty :=
    ⟨a (k + 1), Set.mem_Icc.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨g, hg, hgf⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed fc hft hne hcl
  refine ⟨fun x => g x, g.continuous, fun x => Set.mem_Icc.1 (hg x), ?_⟩
  intro x hx
  have h : g.restrict (D bt Xmin (k + 1)) ⟨x, hx⟩ = fc ⟨x, hx⟩ := by rw [hgf]
  rw [ContinuousMap.restrict_apply, hfc] at h
  exact h

/-- the re-encoded shift: step k + 1 reads only entry 0 of the state, the bare value; step 0 is
never used -/
noncomputable def recode (a0 : ℝ) (g : ℕ → ℝ → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun _ => a0
  | k + 1 => fun s => g k (s 0)

theorem recode_zero (a0 : ℝ) (g : ℕ → ℝ → ℝ) (s : ℕ → ℝ) : recode a0 g 0 s = a0 := rfl

theorem recode_succ (a0 : ℝ) (g : ℕ → ℝ → ℝ) (k : ℕ) (s : ℕ → ℝ) :
    recode a0 g (k + 1) s = g k (s 0) := rfl

/-- LEMMA A′ FROM THE CHECKED THEOREM, WITH ALL THREE CONCLUSIONS OF THE PAGE'S LEMMA: a shift
known only on the trajectories that stayed in the window, continuous there and within ρ of the
transient there, gives the target (T), the profile (P), the cross-scale clause (X), the window
(W) and the membership of the bare value in `D (K+1)` -/
theorem trajectory_window (bt : ℕ → ℝ → ℝ) (a f : ℕ → ℝ) (Xmin c ρ F : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3 : ∀ k, ∀ x ∈ D bt Xmin (k + 1),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ)
    (ha : ∀ i, a (i + 1) = c + f (i + 1) - f i) (hf : ∀ i, -F ≤ f i ∧ f i ≤ F)
    (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (K : ℕ) (X : ℝ) (hXw : Xmin + 2 * F ≤ X) :
    ∃ x₀, traj bt x₀ K = X ∧
      (∀ j ≤ K, X + ((K - j : ℕ) : ℝ) * (c - ρ) - 2 * F ≤ traj bt x₀ j ∧
        traj bt x₀ j ≤ X + ((K - j : ℕ) : ℝ) * (c + ρ) + 2 * F) ∧
      (∀ i j, i ≤ j → j ≤ K →
        traj bt x₀ j + ((j - i : ℕ) : ℝ) * (c - ρ) - 2 * F ≤ traj bt x₀ i) ∧
      (∀ j ≤ K, Xmin ≤ traj bt x₀ j) ∧ x₀ ∈ D bt Xmin (K + 1) := by
  choose g hgc hgb hga using tietze_extend bt a Xmin ρ hρ h1 h3
  have hb : ∀ k, Continuous (recode (a 0) g k) := by
    intro k
    cases k with
    | zero =>
      have h : recode (a 0) g 0 = fun _ => a 0 := by
        funext s
        rfl
      rw [h]
      exact continuous_const
    | succ k =>
      have h : recode (a 0) g (k + 1) = fun s => g k (s 0) := by
        funext s
        rfl
      rw [h]
      exact (hgc k).comp (continuous_apply 0)
  have hr : ∀ k s, (∀ j, Xmin ≤ s j) →
      a k - ρ ≤ recode (a 0) g k s ∧ recode (a 0) g k s ≤ a k + ρ := by
    intro k s _
    cases k with
    | zero =>
      rw [recode_zero]
      constructor <;> linarith
    | succ k =>
      rw [recode_succ]
      exact hgb k (s 0)
  obtain ⟨x₀, hK, hprof, hcross⟩ :=
    window_of_bounded_transient (recode (a 0) g) hb a f Xmin c ρ F ha hf hρ hρc hr K X hXw
  have h0 : ∀ k, seq (recode (a 0) g) x₀ k 0 = x₀ := by
    intro k
    rw [seq_frozen (recode (a 0) g) x₀ k 0 (Nat.zero_le k), val_zero]
  have hmin : ∀ j ≤ K, Xmin ≤ val (recode (a 0) g) x₀ j := by
    intro j hj
    have h := (hprof j hj).1
    have hm : (0 : ℝ) ≤ ((K - j : ℕ) : ℝ) * (c - ρ) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have key : ∀ k, k ≤ K →
      traj bt x₀ k = val (recode (a 0) g) x₀ k ∧ x₀ ∈ D bt Xmin (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e0 : traj bt x₀ 0 = val (recode (a 0) g) x₀ 0 := by
        rw [val_zero, traj_zero]
      refine ⟨e0, ?_⟩
      rw [mem_D]
      intro j hj
      have hj0 : j = 0 := by omega
      rw [hj0, e0]
      exact hmin 0 (Nat.zero_le K)
    | succ k ih =>
      intro hk
      obtain ⟨hval, hD⟩ := ih (by omega)
      have hstep : traj bt x₀ (k + 1) = val (recode (a 0) g) x₀ (k + 1) := by
        rw [val_succ, recode_succ, h0 k, hga k x₀ hD, traj_succ, hval]
      refine ⟨hstep, ?_⟩
      rw [mem_D]
      intro j hj
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact (mem_D bt Xmin (k + 1) x₀).1 hD j h
      · have hjeq : j = k + 1 := by omega
        rw [hjeq, hstep]
        exact hmin (k + 1) hk
  refine ⟨x₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(key K le_rfl).1]
    exact hK
  · intro j hj
    rw [(key j hj).1]
    exact hprof j hj
  · intro i j hij hjK
    rw [(key j hjK).1, (key i (le_trans hij hjK)).1]
    exact hcross i j hij hjK
  · intro j hj
    rw [(key j hj).1]
    exact hmin j hj
  · exact (key K le_rfl).2

/-- the window: every x_j of the true trajectory is at least X_min -/
theorem trajectory_in_window (bt : ℕ → ℝ → ℝ) (a f : ℕ → ℝ) (Xmin c ρ F : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3 : ∀ k, ∀ x ∈ D bt Xmin (k + 1),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ)
    (ha : ∀ i, a (i + 1) = c + f (i + 1) - f i) (hf : ∀ i, -F ≤ f i ∧ f i ≤ F)
    (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (K : ℕ) (X : ℝ) (hXw : Xmin + 2 * F ≤ X) :
    ∃ x₀, traj bt x₀ K = X ∧ ∀ j ≤ K, Xmin ≤ traj bt x₀ j := by
  obtain ⟨x₀, hK, _, _, hwin, _⟩ :=
    trajectory_window bt a f Xmin c ρ F h1 h3 ha hf hρ hρc K X hXw
  exact ⟨x₀, hK, hwin⟩

/-- the cross-scale clause that the large-field induction uses: a finer scale's x is at least
the coarser one's less 2F -/
theorem trajectory_cross_scale (bt : ℕ → ℝ → ℝ) (a f : ℕ → ℝ) (Xmin c ρ F : ℝ)
    (h1 : ∀ k, ContinuousOn (bt (k + 1)) (D bt Xmin (k + 1)))
    (h3 : ∀ k, ∀ x ∈ D bt Xmin (k + 1),
      a (k + 1) - ρ ≤ bt (k + 1) x ∧ bt (k + 1) x ≤ a (k + 1) + ρ)
    (ha : ∀ i, a (i + 1) = c + f (i + 1) - f i) (hf : ∀ i, -F ≤ f i ∧ f i ≤ F)
    (hρ : 0 ≤ ρ) (hρc : ρ ≤ c) (K : ℕ) (X : ℝ) (hXw : Xmin + 2 * F ≤ X) :
    ∃ x₀, traj bt x₀ K = X ∧ ∀ i j, i ≤ j → j ≤ K → traj bt x₀ j - 2 * F ≤ traj bt x₀ i := by
  obtain ⟨x₀, hK, _, hcross, _, _⟩ :=
    trajectory_window bt a f Xmin c ρ F h1 h3 ha hf hρ hρc K X hXw
  refine ⟨x₀, hK, fun i j hij hjK => ?_⟩
  have h := hcross i j hij hjK
  have hm : (0 : ℝ) ≤ ((j - i : ℕ) : ℝ) * (c - ρ) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

/-- THE HYPOTHESES ARE SATISFIABLE: the constant shift c has them (with a = c, f = 0, ρ = 0,
F = 0), so the theorem is not empty -/
theorem constant_shift_example (c Xmin X : ℝ) (hc : 0 ≤ c) (K : ℕ) (hX : Xmin ≤ X) :
    ∃ x₀, traj (fun _ _ => c) x₀ K = X ∧ ∀ j ≤ K, Xmin ≤ traj (fun _ _ => c) x₀ j := by
  refine trajectory_in_window (fun _ _ => c) (fun _ => c) (fun _ => 0) Xmin c 0 0
    (fun _ => continuousOn_const) ?_ ?_ ?_ le_rfl hc K X ?_
  · intro k x _
    constructor <;> simp
  · intro i
    simp
  · intro i
    constructor <;> simp
  · linarith

#print axioms trajectory_window
#print axioms trajectory_in_window
#print axioms trajectory_cross_scale
#print axioms constant_shift_example

end Aperanton.TrajectoryWindow
