/-
  Aperanton/BruhatTitsTreeHecke.lean

  THE `(p + 1)`-REGULAR BRUHAT–TITS TREE OF `PGL₂(ℚ_p)`, NON-BACKTRACKING SPHERE NEIGHBOR COUNTS,
  AND THE CHEBYSHEV BRIDGE `T(p^n) = ∑_{0 ≤ 2a ≤ n} A_{n - 2a} = heckeSeq A₁ p n`.

  Textbook mathematics (Bruhat–Tits 1972; Serre, Trees), W = 0: the claim is the build.
-/
module

public import Aperanton.DeltaLaw

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.flexible false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.BruhatTitsTreeHecke

open Finset Aperanton.HeckeSatake

/-! ## Part 1. Concrete `(p + 1)`-Regular Bruhat–Tits Tree on Non-Backtracking Words -/

/-- Self-contained reduced-word predicate: no two adjacent letters in `w` are equal. -/
def IsReducedWord {α : Type*} : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≠ b ∧ IsReducedWord (b :: t)

/-- Vertices of the `(p + 1)`-regular tree modeled as reduced words over `Fin (p + 1)`. -/
def BTVertex (p : ℕ) : Type :=
  {w : List (Fin (p + 1)) // IsReducedWord w}

/-- Depth (distance from the origin hyperspecial vertex `[]`) on `BTVertex p`. -/
def btDepth {p : ℕ} (v : BTVertex p) : ℕ :=
  v.1.length

/-- Raw generator step on `List (Fin (p + 1))`: cancels `g` if at head, prepends `g` otherwise. -/
def btStepRaw (p : ℕ) (g : Fin (p + 1)) : List (Fin (p + 1)) → List (Fin (p + 1))
  | [] => [g]
  | h :: t => if g = h then t else g :: h :: t

lemma btStepRaw_reduced {p : ℕ} (g : Fin (p + 1)) {w : List (Fin (p + 1))}
    (hw : IsReducedWord w) : IsReducedWord (btStepRaw p g w) := by
  cases w with
  | nil => trivial
  | cons h t =>
    dsimp only [btStepRaw]
    split_ifs with hgh
    · cases t with
      | nil => trivial
      | cons h₂ t₂ => exact hw.2
    · exact ⟨hgh, hw⟩

/-- Neighbor action of edge label `g : Fin (p + 1)` on `BTVertex p`. -/
def btStep (p : ℕ) (g : Fin (p + 1)) (v : BTVertex p) : BTVertex p :=
  ⟨btStepRaw p g v.1, btStepRaw_reduced g v.2⟩

/-- Every edge label `g : Fin (p + 1)` acts as an involution on `BTVertex p`. -/
theorem btStep_involutive (p : ℕ) (g : Fin (p + 1)) (v : BTVertex p) :
    btStep p g (btStep p g v) = v := by
  apply Subtype.ext
  rcases v with ⟨w, hw⟩
  cases w with
  | nil =>
    change btStepRaw p g [g] = []
    simp [btStepRaw]
  | cons h t =>
    change btStepRaw p g (btStepRaw p g (h :: t)) = h :: t
    dsimp only [btStepRaw]
    by_cases hgh : g = h
    · subst hgh
      simp only [↓reduceIte]
      cases t with
      | nil => rfl
      | cons h₂ t₂ =>
        have hne : g ≠ h₂ := hw.1
        simp [btStepRaw, hne]
    · simp [hgh, btStepRaw]

/-- From the origin `⟨[], trivial⟩`, all `p + 1` neighbors lie at depth `1`. -/
theorem bt_root_neighbors_forward (p : ℕ) :
    let v₀ : BTVertex p := ⟨[], trivial⟩
    (Finset.univ.filter fun g : Fin (p + 1) ↦ btDepth (btStep p g v₀) = 1).card = p + 1 := by
  intro v₀
  have hall : (Finset.univ.filter fun g : Fin (p + 1) ↦ btDepth (btStep p g v₀) = 1) = Finset.univ := by
    ext g
    change g ∈ Finset.univ.filter (fun g ↦ (btStepRaw p g []).length = 1) ↔ g ∈ Finset.univ
    simp [btStepRaw]
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- From any non-root vertex `v` of depth `n + 1`, exactly `1` neighbor has depth `n` and `p` neighbors
    have depth `n + 2` (yielding `A₁ A_{n+1} = A_{n+2} + p A_n` on the `(p + 1)`-regular tree). -/
theorem bt_nonroot_neighbors_split (p : ℕ) (v : BTVertex p) {n : ℕ}
    (hdepth : btDepth v = n + 1) :
    (Finset.univ.filter fun g : Fin (p + 1) ↦ btDepth (btStep p g v) = n).card = 1 ∧
    (Finset.univ.filter fun g : Fin (p + 1) ↦ btDepth (btStep p g v) = n + 2).card = p := by
  rcases v with ⟨w, hw⟩
  cases w with
  | nil => simp [btDepth] at hdepth
  | cons h t =>
    have ht_len : t.length = n := by simpa [btDepth] using hdepth
    have hback : (Finset.univ.filter fun g : Fin (p + 1) ↦
        btDepth (btStep p g ⟨h :: t, hw⟩) = n) = {h} := by
      ext g
      change g ∈ Finset.univ.filter (fun g ↦ (btStepRaw p g (h :: t)).length = n) ↔ g ∈ ({h} : Finset _)
      rw [Finset.mem_filter, Finset.mem_singleton]
      dsimp only [btStepRaw]
      by_cases hgh : g = h
      · simp [hgh, ht_len]
      · simp [hgh, ht_len]; omega
    have hfwd : (Finset.univ.filter fun g : Fin (p + 1) ↦
        btDepth (btStep p g ⟨h :: t, hw⟩) = n + 2) = Finset.univ.erase h := by
      ext g
      change g ∈ Finset.univ.filter (fun g ↦ (btStepRaw p g (h :: t)).length = n + 2) ↔
        g ∈ Finset.univ.erase h
      rw [Finset.mem_filter, Finset.mem_erase]
      dsimp only [btStepRaw]
      by_cases hgh : g = h
      · subst hgh; simp [ht_len]
      · simp [hgh, ht_len]
    rw [hback, hfwd, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ h),
      Finset.card_univ, Fintype.card_fin]
    exact ⟨rfl, Nat.add_sub_cancel p 1⟩

/-! ## Part 2. Radial Sphere Operators `A_n` and the Bruhat–Tits Chebyshev Bridge `T(p^n) = heckeSeq A₁ p n` -/

def btSphere {R : Type*} [CommRing R] (A₁ p : R) : ℕ → R
  | 0 => 1
  | 1 => A₁
  | 2 => A₁ ^ 2 - (p + 1)
  | n + 3 => A₁ * btSphere A₁ p (n + 2) - p * btSphere A₁ p (n + 1)

theorem btSphere_product_laws {R : Type*} [CommRing R] (A₁ p : R) :
    A₁ ^ 2 = btSphere A₁ p 2 + (p + 1) * btSphere A₁ p 0 ∧
    ∀ k : ℕ, A₁ * btSphere A₁ p (k + 2) = btSphere A₁ p (k + 3) + p * btSphere A₁ p (k + 1) := by
  refine ⟨by simp [btSphere], fun k ↦ ?_⟩
  change A₁ * btSphere A₁ p (k + 2) =
    (A₁ * btSphere A₁ p (k + 2) - p * btSphere A₁ p (k + 1)) + p * btSphere A₁ p (k + 1)
  ring

def btHecke {R : Type*} [CommRing R] (A₁ p : R) (n : ℕ) : R :=
  ∑ a ∈ Finset.range (n / 2 + 1), btSphere A₁ p (n - 2 * a)

theorem btHecke_add_two {R : Type*} [CommRing R] (A₁ p : R) (n : ℕ) :
    btHecke A₁ p (n + 2) = btSphere A₁ p (n + 2) + btHecke A₁ p n := by
  unfold btHecke
  have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
  rw [hdiv, Finset.sum_range_succ']
  simp only [mul_zero, Nat.sub_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsub : n + 2 - 2 * (a + 1) = n - 2 * a := by omega
  rw [hsub]

theorem btHecke_eq_heckeSeq {R : Type*} [CommRing R] (A₁ p : R) :
    ∀ n : ℕ, btHecke A₁ p n = heckeSeq A₁ p n
  | 0 => by simp [btHecke, btSphere, heckeSeq]
  | 1 => by simp [btHecke, btSphere, heckeSeq]
  | 2 => by
    rw [btHecke_add_two, btHecke_eq_heckeSeq A₁ p 0]
    dsimp [btSphere, heckeSeq]
    ring
  | n + 3 => by
    have hsphere : ∀ m : ℕ, btSphere A₁ p (m + 2) = heckeSeq A₁ p (m + 2) - heckeSeq A₁ p m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        match m with
        | 0 => dsimp [btSphere, heckeSeq]; ring
        | 1 =>
          dsimp [btSphere, heckeSeq]
          ring
        | r + 2 =>
          change A₁ * btSphere A₁ p (r + 3) - p * btSphere A₁ p (r + 2) =
            heckeSeq A₁ p (r + 4) - heckeSeq A₁ p (r + 2)
          rw [ih (r + 1) (by omega), ih r (by omega)]
          have h12 : r + 1 + 2 = r + 3 := rfl
          rw [h12]
          have hr4 : heckeSeq A₁ p (r + 4) = A₁ * heckeSeq A₁ p (r + 3) - p * heckeSeq A₁ p (r + 2) := rfl
          have hr2 : heckeSeq A₁ p (r + 2) = A₁ * heckeSeq A₁ p (r + 1) - p * heckeSeq A₁ p r := rfl
          linear_combination hr2 - hr4
    have hstep := btHecke_add_two A₁ p (n + 1)
    have h3 : n + 1 + 2 = n + 3 := rfl
    rw [h3] at hstep
    rw [hstep, btHecke_eq_heckeSeq A₁ p (n + 1), hsphere (n + 1)]
    ring

end Aperanton.BruhatTitsTreeHecke
