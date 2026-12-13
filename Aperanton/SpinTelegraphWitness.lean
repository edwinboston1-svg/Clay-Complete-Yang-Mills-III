/-
  Aperanton/SpinTelegraphWitness.lean -- THE BLOCKED FIELD OF THE BRIDGE IS INHABITED BY A DATUM
  THAT IS NOT A GAUGE THEORY (lane A9, 2026-11-15).

  The question (DOCS/III-THE-HOT-WITNESS-AND-THE-TWO-FIELDS.md, section 3, item 3): does
  `ClayYangMillsDefs.BlockedContinuumLimitWitness G C M_UV a_UV β` have a term built from a datum
  in which no gauge theory occurs?  The page argued it on paper for a massive free scalar field.
  This module decides it in the kernel: YES.  The datum built here is not the free field (Mathlib
  has none, and none is needed): it is a two-valued spin model.

  THE DATUM (`spinDatum lam`).
    * A site is a pair `(u, s)`: a direction `u` of `ℝ⁴` and a position `s` on the line of `u`.
      The observables are the polynomials in one spin per site, `MvPolynomial Site ℝ`.
    * A rotation `R` sends `(u, s)` to `(R u, s)`; a translation `v` sends `(u, s)` to
      `(u, s + u ⬝ v)`.  These are the actions `rot` and `tr4` (renamings of the variables).
    * The expectation: the lines of different directions are independent, and each line carries
      the stationary two-state Markov chain with the two-point function `exp (-|s - t|)` ("the
      telegraph chain"): the correlation of an even number of points `p₁ < ... < p₂ₖ` of a line is
      `exp (-((p₂ - p₁) + (p₄ - p₃) + ...))`, and of an odd number it is `0` (`tel`, `corr`).
      A spin squares to `1`: a monomial has the correlation of its sites of odd exponent (`ev`).
    * Positivity `0 ≤ ev (a * a)` (`ev_mul_self_nonneg`): on every finite window of sites the
      correlation is a finite nonnegative combination of point evaluations at sign configurations
      (`rep_all`: induction on the window, removing a site that is the top of its line; the step
      is the Markov property, `tel_insert_top`).
    * The observables of positive time `Pos`: the polynomials in the pair observables
      `X (e, s) * X (-e, -s)`, `s > 0`, `e = lam · e₀`.  The time reflection swaps the lines of
      `e` and `-e`; on the pair observables it is the reversal `s ↦ -s` of ONE chain (the square
      of the telegraph chain), and the time translation by `t` is the shift `s ↦ s + lam · t`.
    * The two-point formula (`twoPoint`, `spinDatum_twoPoint`): for `x ∈ Pos` and `t ≥ 0`,
        `ev (refl x * trans t x) - (ev x)² = exp (-(2 lam t)) · (ev (refl x * x) - (ev x)²)`,
      exactly.  Reflection positivity, the cluster bound, the continuity in `t` and the positive
      time variance are read off it.
    * A spin is a field (`fields` is the span of the spins) and its fourth cumulant is
      `1 - 3 = -2` (`spinDatum_cumulant4`).

  WHAT IS PROVED.
   1. `interfaces_of_cluster_bound`: what I-STATE and I-E1 ask of ANY datum when the lattice
      expectations are the datum's own (`evLat m := ev`) and the defects at the rungs are `1/80`:
      an exponential bound of the reflected two-point function on `Pos` at a rate `r` with
      `exp (-(r · a_UV · M)) ≤ 17/20`, and its continuity in the time.  No lattice occurs.
   2. `spinWitness`: THE TERM.  For every group `G`, every carrier `C`, every `M_UV > 0`, every
      `a_UV > 0` and every sequence `β` whose defects at the rungs are `1/80`, a term of
      `BlockedContinuumLimitWitness G C M_UV a_UV β`.  The group and the carrier enter through
      the hypothesis on the defects and nowhere else.
   3. `blockedOfOrbit_of_spin`: the field `blockedOfOrbit` of
      `NonAbelian4DCrossoverAndBlockedBridge` is a theorem, for every group, every carrier, every
      base `M_UV > 0` and every spacing `a_UV > 0`.
   4. `su2_bridge_iff_orbit`, `su2_bridge_iff_cold`: on SU(2) the bundle is inhabited iff a
      bar-hitting orbit (equivalently a cold schedule with a rate) of even base exists.  The
      bundle is its cold field.
   5. `su2_blockedWitness_closed`: a closed term on SU(2), along the last cold couplings of the
      rungs.  The hypothesis on the defects is not empty.
   6. `blockedWitness_nonempty_of_bar`: the base need not be assumed positive.
      `blockedWitness_isEmpty_at_zero_spacing`: at the spacing `0` the structure is empty, so
      `0 < a_UV` cannot be dropped.
   7. `spinDatum_weld_conclusions`: with the constant symbol `A β N := 1/80` and no lattice, the
      tree's gap transfer gives the spin datum the mass gap `(13/80)/(M · a_UV)`, positive time
      variance and `NotGeneralizedFree`.

  HOW THE FIELDS OF THE TERM ARE MET, field by field.
    `datum` the spin datum at `lam = 1/(a_UV · 2 M_UV)`; `evLat m := ev` at every rung;
    `Ksup x m :=` the reflected variance of `x`; `I_STATE`, `I_E1` by 1 and the two-point formula
    (`exp (-2) ≤ 17/20`); `hPosVar` the pair observable at the position `1`; `repScheme` the same
    datum read on its time axis along `atTop`; `a_field` the spin at the site `(0, 0)`,
    `U4_lat m := -2`, `c4 := 2`; `smearObs := 0`, so the Schwinger family is the constant at
    order `0` and `0` at every order `≥ 1`, `schwingerLat m := schwinger`, `C_rot := 0`,
    `wightman := schwinger`.  The clauses on the Schwinger and Wightman families hold because the
    structure ties them to the datum only at the order `0` (through `ev 1`) and at the order `1`
    (through `smearObs`), and does not ask `smearObs` to be nonzero.

  WHAT THIS IS NOT.  No statement about Yang-Mills is proved.  The four-dimensional continuum gap
  is NOT proved.  No term of `ColdWithARate` is built.  The free scalar field is not constructed.
  The spacing `a_UV < 0` is not treated.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.BlockedWitnessTransport
import Aperanton.LastColdCoupling

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

open Finset
open scoped symmDiff

namespace Aperanton.SpinTelegraphWitness

noncomputable section

/-! ### 1. The alternating sum of a finite set of reals, and the telegraph correlation -/

/-- The alternating sum of a finite set of reals, from the top: the largest point with `+`, the
next with `-`, and so on.  For a set of even size it is the total length of the gaps between
consecutive pairs. -/
def alt (C : Finset ℝ) : ℝ := ∑ p ∈ C, (-1 : ℝ) ^ (C.filter (fun c => p < c)).card * p

theorem alt_empty : alt ∅ = 0 := by simp [alt]

theorem alt_singleton (p : ℝ) : alt {p} = p := by
  simp [alt, Finset.filter_singleton]

/-- Two blocks, the lower one entirely below the upper one. -/
theorem alt_union (L U : Finset ℝ) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    alt (L ∪ U) = (-1) ^ U.card * alt L + alt U := by
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro a haL haU
    exact lt_irrefl a (h a haL a haU)
  unfold alt
  rw [Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    have hfil : (L ∪ U).filter (fun c => a < c) = L.filter (fun c => a < c) ∪ U := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hc | hc, hac⟩
        · exact Or.inl ⟨hc, hac⟩
        · exact Or.inr hc
      · rintro (⟨hc, hac⟩ | hc)
        · exact ⟨Or.inl hc, hac⟩
        · exact ⟨Or.inr hc, h a ha c hc⟩
    have hd : Disjoint (L.filter (fun c => a < c)) U :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj
    rw [hfil, Finset.card_union_of_disjoint hd, pow_add]
    ring
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hfil : (L ∪ U).filter (fun c => b < c) = U.filter (fun c => b < c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hc | hc, hbc⟩
        · exact absurd (h c hc b hb) (not_lt.mpr hbc.le)
        · exact ⟨hc, hbc⟩
      · rintro ⟨hc, hbc⟩
        exact ⟨Or.inr hc, hbc⟩
    rw [hfil]

theorem alt_insert_max (B : Finset ℝ) (p : ℝ) (h : ∀ b ∈ B, b < p) :
    alt (insert p B) = p - alt B := by
  have h1 := alt_union B {p} (fun a ha b hb => by
    rw [Finset.mem_singleton] at hb
    rw [hb]
    exact h a ha)
  have h2 : insert p B = B ∪ {p} := by
    rw [Finset.union_comm, ← Finset.insert_eq]
  rw [h2, h1, alt_singleton, Finset.card_singleton]
  ring

theorem alt_image_add (B : Finset ℝ) (τ : ℝ) :
    alt (B.image (fun s => s + τ)) = alt B + if Odd B.card then τ else 0 := by
  induction B using Finset.induction_on_max with
  | empty => simp [alt_empty]
  | insert p B hp ih =>
    have hpB : p ∉ B := fun hmem => lt_irrefl p (hp p hmem)
    have himg : ∀ b ∈ B.image (fun s => s + τ), b < p + τ := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
      linarith [hp c hc]
    rw [Finset.image_insert, alt_insert_max _ _ himg, alt_insert_max _ _ hp, ih,
      Finset.card_insert_of_notMem hpB]
    by_cases hodd : Odd B.card
    · have h1 : ¬ Odd (B.card + 1) := by
        rw [Nat.not_odd_iff_even]
        exact hodd.add_one
      rw [ite_eq_left hodd, ite_eq_right h1]
      ring
    · have h1 : Odd (B.card + 1) := by
        rw [Nat.not_odd_iff_even] at hodd
        exact hodd.add_one
      rw [ite_eq_right hodd, ite_eq_left h1]
      ring

theorem alt_image_neg (B : Finset ℝ) :
    alt (B.image (fun s => -s)) = (-1) ^ B.card * alt B := by
  induction B using Finset.induction_on_max with
  | empty => simp [alt_empty]
  | insert p B hp ih =>
    have hpB : p ∉ B := fun hmem => lt_irrefl p (hp p hmem)
    have hlt : ∀ a ∈ ({-p} : Finset ℝ), ∀ b ∈ B.image (fun s => -s), a < b := by
      intro a ha b hb
      rw [Finset.mem_singleton] at ha
      rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩
      rw [ha]
      linarith [hp c hc]
    have himg : (insert p B).image (fun s => -s) = {-p} ∪ B.image (fun s => -s) := by
      rw [Finset.image_insert, Finset.insert_eq]
    rw [himg, alt_union _ _ hlt, alt_singleton, ih,
      Finset.card_image_of_injective _ neg_injective, alt_insert_max _ _ hp,
      Finset.card_insert_of_notMem hpB, pow_succ]
    ring

/-- The correlation of an even number of points of the stationary two-state Markov chain with
the two-point function `exp (-|s - t|)`: `exp` of minus the total length of the gaps between
consecutive pairs.  An odd number
of points has correlation `0`. -/
def tel (B : Finset ℝ) : ℝ := if Even B.card then Real.exp (-(alt B)) else 0

theorem tel_empty : tel ∅ = 1 := by simp [tel, alt_empty]

theorem tel_singleton (p : ℝ) : tel {p} = 0 := by simp [tel]

theorem tel_image_add (B : Finset ℝ) (τ : ℝ) : tel (B.image (fun s => s + τ)) = tel B := by
  unfold tel
  rw [Finset.card_image_of_injective _ (add_left_injective τ), alt_image_add]
  by_cases he : Even B.card
  · have h1 : ¬ Odd B.card := Nat.not_odd_iff_even.mpr he
    rw [ite_eq_left he, ite_eq_left he, ite_eq_right h1, add_zero]
  · rw [ite_eq_right he, ite_eq_right he]

theorem tel_image_neg (B : Finset ℝ) : tel (B.image (fun s => -s)) = tel B := by
  unfold tel
  rw [Finset.card_image_of_injective _ neg_injective, alt_image_neg]
  by_cases he : Even B.card
  · rw [ite_eq_left he, ite_eq_left he, he.neg_one_pow, one_mul]
  · rw [ite_eq_right he, ite_eq_right he]

theorem tel_insert_two (B : Finset ℝ) (m p : ℝ) (hB : ∀ b ∈ B, b < m) (hmp : m < p) :
    tel (insert p (insert m B)) = Real.exp (-(p - m)) * tel B := by
  have hmB : m ∉ B := fun h => lt_irrefl m (hB m h)
  have hp' : ∀ b ∈ insert m B, b < p := by
    intro b hb
    rcases Finset.mem_insert.mp hb with hbm | hb
    · rw [hbm]
      exact hmp
    · exact lt_trans (hB b hb) hmp
  have hpn : p ∉ insert m B := fun h => lt_irrefl p (hp' p h)
  unfold tel
  rw [alt_insert_max _ _ hp', alt_insert_max _ _ hB, Finset.card_insert_of_notMem hpn,
    Finset.card_insert_of_notMem hmB]
  by_cases he : Even B.card
  · have h2 : Even (B.card + 1 + 1) := by simp [he]
    rw [ite_eq_left he, ite_eq_left h2, ← Real.exp_add]
    congr 1
    ring
  · have h2 : ¬ Even (B.card + 1 + 1) := by simp [Nat.even_add_one, he]
    rw [ite_eq_right he, ite_eq_right h2, mul_zero]

theorem tel_insert_move (B : Finset ℝ) (m p : ℝ) (hB : ∀ b ∈ B, b < m) (hmp : m < p) :
    tel (insert p B) = Real.exp (-(p - m)) * tel (insert m B) := by
  have hmB : m ∉ B := fun h => lt_irrefl m (hB m h)
  have hp' : ∀ b ∈ B, b < p := fun b hb => lt_trans (hB b hb) hmp
  have hpB : p ∉ B := fun h => lt_irrefl p (hp' p h)
  unfold tel
  rw [alt_insert_max _ _ hp', alt_insert_max _ _ hB, Finset.card_insert_of_notMem hpB,
    Finset.card_insert_of_notMem hmB]
  by_cases he : Even (B.card + 1)
  · rw [ite_eq_left he, ite_eq_left he, ← Real.exp_add]
    congr 1
    ring
  · rw [ite_eq_right he, ite_eq_right he, mul_zero]

/-- **The Markov step.**  A new point `p` above the top `m` of a line: its spin is the spin at
`m` times an independent sign of mean `exp (-(p - m))`. -/
theorem tel_insert_top (B : Finset ℝ) (m p : ℝ) (hB : ∀ b ∈ B, b ≤ m) (hmp : m < p) :
    tel (insert p B) = Real.exp (-(p - m)) * tel (B ∆ {m}) := by
  by_cases hm : m ∈ B
  · have hlt : ∀ b ∈ B.erase m, b < m := fun b hb =>
      lt_of_le_of_ne (hB b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)
    have hsd : B ∆ {m} = B.erase m := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨hx, hxm⟩ | ⟨hxm, hx⟩)
        · exact ⟨hxm, hx⟩
        · exact absurd (by rw [hxm]; exact hm) hx
      · rintro ⟨hxm, hx⟩
        exact Or.inl ⟨hx, hxm⟩
    have h2 := tel_insert_two (B.erase m) m p hlt hmp
    rw [Finset.insert_erase hm] at h2
    rw [hsd]
    exact h2
  · have hlt : ∀ b ∈ B, b < m := fun b hb =>
      lt_of_le_of_ne (hB b hb) (fun h => hm (by rw [← h]; exact hb))
    have hsd : B ∆ {m} = insert m B := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hxm, _⟩)
        · exact Or.inr hx
        · exact Or.inl hxm
      · rintro (hxm | hx)
        · exact Or.inr ⟨hxm, fun hx => hm (by rw [← hxm]; exact hx)⟩
        · exact Or.inl ⟨hx, fun hxm => hm (by rw [← hxm]; exact hx)⟩
    rw [hsd]
    exact tel_insert_move B m p hlt hmp

theorem tel_mul_self (B : Finset ℝ) :
    tel B * tel B = if Even B.card then Real.exp (-(2 * alt B)) else 0 := by
  unfold tel
  by_cases he : Even B.card
  · rw [ite_eq_left he, ite_eq_left he, ← Real.exp_add]
    congr 1
    ring
  · rw [ite_eq_right he, ite_eq_right he, mul_zero]

/-- The reflected block and the translated block: `-A` below `0`, `B + τ` above. -/
theorem alt_reflect_union (A B : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    alt (A.image (fun s => -s) ∪ B.image (fun s => s + τ)) =
      (-1) ^ (A.card + B.card) * alt A + alt B + if Odd B.card then τ else 0 := by
  have hlt : ∀ a ∈ A.image (fun s => -s), ∀ b ∈ B.image (fun s => s + τ), a < b := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    linarith [hA x hx, hB y hy]
  rw [alt_union _ _ hlt, alt_image_neg, alt_image_add,
    Finset.card_image_of_injective _ (add_left_injective τ), pow_add]
  ring

theorem card_reflect_union (A B : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (A.image (fun s => -s) ∪ B.image (fun s => s + τ)).card = A.card + B.card := by
  have hdisj : Disjoint (A.image (fun s => -s)) (B.image (fun s => s + τ)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, hxy⟩
    linarith [hA x hx, hB y hy]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective,
    Finset.card_image_of_injective _ (add_left_injective τ)]

/-- The even part and the odd part of a positive-time monomial. -/
def Ee (A : Finset ℝ) : ℝ := if Even A.card then Real.exp (-(2 * alt A)) else 0

def Oo (A : Finset ℝ) : ℝ := if Even A.card then 0 else Real.exp (-(2 * alt A))

/-- **The two-point formula of the pair chain on monomials.** -/
theorem tel_sq_reflect_union (A B : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    tel (A.image (fun s => -s) ∪ B.image (fun s => s + τ)) *
        tel (A.image (fun s => -s) ∪ B.image (fun s => s + τ)) =
      Ee A * Ee B + Real.exp (-(2 * τ)) * (Oo A * Oo B) := by
  rw [tel_mul_self, card_reflect_union A B hA hB τ hτ, alt_reflect_union A B hA hB τ hτ]
  unfold Ee Oo
  by_cases hA2 : Even A.card <;> by_cases hB2 : Even B.card
  · have hsum : Even (A.card + B.card) := hA2.add hB2
    have hodd : ¬ Odd B.card := Nat.not_odd_iff_even.mpr hB2
    rw [ite_eq_left hsum, ite_eq_left hA2, ite_eq_left hB2, ite_eq_left hA2, ite_eq_left hB2, ite_eq_right hodd,
      hsum.neg_one_pow, ← Real.exp_add]
    simp only [mul_zero, add_zero, one_mul]
    congr 1
    ring
  · have hsum : ¬ Even (A.card + B.card) := by
      rw [Nat.even_add]
      tauto
    rw [ite_eq_right hsum, ite_eq_left hA2, ite_eq_right hB2, ite_eq_left hA2, ite_eq_right hB2]
    simp
  · have hsum : ¬ Even (A.card + B.card) := by
      rw [Nat.even_add]
      tauto
    rw [ite_eq_right hsum, ite_eq_right hA2, ite_eq_left hB2, ite_eq_right hA2, ite_eq_left hB2]
    simp
  · have hsum : Even (A.card + B.card) := by
      rw [Nat.even_add]
      tauto
    have hodd : Odd B.card := Nat.not_even_iff_odd.mp hB2
    rw [ite_eq_left hsum, ite_eq_right hA2, ite_eq_right hB2, ite_eq_right hA2, ite_eq_right hB2, ite_eq_left hodd,
      hsum.neg_one_pow, ← Real.exp_add, ← Real.exp_add]
    simp only [zero_mul, zero_add, one_mul]
    congr 1
    ring


/-! ### 2. Sites, lines, and the correlation of independent lines -/

/-- A site: a direction `u` of `ℝ⁴` and a position `s` on the line of that direction. -/
abbrev Site : Type := (Fin 4 → ℝ) × ℝ

/-- The positions of the sites of `C` on the line of the direction `u`. -/
def line (u : Fin 4 → ℝ) (C : Finset Site) : Finset ℝ :=
  C.preimage (Prod.mk u) (Prod.mk_right_injective u).injOn

@[simp] theorem mem_line {u : Fin 4 → ℝ} {C : Finset Site} {s : ℝ} :
    s ∈ line u C ↔ (u, s) ∈ C := by
  rw [line, Finset.mem_preimage]

theorem line_of_notMem_dirs {u : Fin 4 → ℝ} {C : Finset Site} (h : u ∉ C.image Prod.fst) :
    line u C = ∅ := by
  ext s
  simp only [mem_line, Finset.notMem_empty, iff_false]
  intro hs
  exact h (Finset.mem_image.mpr ⟨(u, s), hs, rfl⟩)

/-- The correlation of the spins at the sites of `C`: the lines of different directions are
independent, and each line carries the two-state Markov chain. -/
def corr (C : Finset Site) : ℝ := ∏ u ∈ C.image Prod.fst, tel (line u C)

theorem corr_empty : corr ∅ = 1 := by simp [corr]

theorem corr_eq_prod (C : Finset Site) (S : Finset (Fin 4 → ℝ)) (hS : C.image Prod.fst ⊆ S) :
    corr C = ∏ u ∈ S, tel (line u C) := by
  unfold corr
  refine Finset.prod_subset hS fun u _ hu => ?_
  rw [line_of_notMem_dirs hu, tel_empty]

/-- The Markov step on the sites: a new site above the top `(u, m)` of its line. -/
theorem corr_insert_top (C : Finset Site) (u : Fin 4 → ℝ) (m p : ℝ)
    (hC : ∀ s, (u, s) ∈ C → s ≤ m) (hmp : m < p) :
    corr (insert (u, p) C) = Real.exp (-(p - m)) * corr (C ∆ {(u, m)}) := by
  have h1 : (insert (u, p) C).image Prod.fst ⊆ insert u (C.image Prod.fst) := by
    rw [Finset.image_insert]
  have h2 : (C ∆ {(u, m)}).image Prod.fst ⊆ insert u (C.image Prod.fst) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rcases Finset.mem_symmDiff.mp hx with ⟨hxC, _⟩ | ⟨hxm, _⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxC)
    · rw [Finset.mem_singleton] at hxm
      rw [hxm]
      exact Finset.mem_insert_self _ _
  rw [corr_eq_prod _ _ h1, corr_eq_prod _ _ h2]
  have hu : u ∈ insert u (C.image Prod.fst) := Finset.mem_insert_self _ _
  rw [← Finset.mul_prod_erase _ _ hu, ← Finset.mul_prod_erase _ _ hu]
  have hline_u : line u (insert (u, p) C) = insert p (line u C) := by
    ext s
    simp [Prod.ext_iff]
  have hline_u' : line u (C ∆ {(u, m)}) = line u C ∆ {m} := by
    ext s
    simp [Finset.mem_symmDiff, Prod.ext_iff]
  have hother : ∀ v ∈ (insert u (C.image Prod.fst)).erase u,
      tel (line v (insert (u, p) C)) = tel (line v (C ∆ {(u, m)})) := by
    intro v hv
    have hvu : v ≠ u := Finset.ne_of_mem_erase hv
    have e1 : line v (insert (u, p) C) = line v C := by
      ext s
      simp [Prod.ext_iff, hvu]
    have e2 : line v (C ∆ {(u, m)}) = line v C := by
      ext s
      simp [Finset.mem_symmDiff, Prod.ext_iff, hvu]
    rw [e1, e2]
  rw [Finset.prod_congr rfl hother, hline_u, hline_u',
    tel_insert_top (line u C) m p (fun b hb => hC b (mem_line.mp hb)) hmp, mul_assoc]

/-- A site alone on its line has mean `0`. -/
theorem corr_insert_alone (C : Finset Site) (u : Fin 4 → ℝ) (p : ℝ) (hC : ∀ s, (u, s) ∉ C) :
    corr (insert (u, p) C) = 0 := by
  have hu : u ∈ (insert (u, p) C).image Prod.fst :=
    Finset.mem_image.mpr ⟨(u, p), Finset.mem_insert_self _ _, rfl⟩
  unfold corr
  refine Finset.prod_eq_zero hu ?_
  have hline : line u (insert (u, p) C) = {p} := by
    ext s
    simp [Prod.ext_iff, hC]
  rw [hline, tel_singleton]

/-! ### 3. On every finite window the correlation is a mixture of sign configurations -/

/-- On the window `F` the correlation is a finite nonnegative combination of the characters of
sign configurations. -/
def Rep (F : Finset Site) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (ε : κ → Site → ℝ),
    (∀ k, 0 ≤ w k) ∧ (∀ k x, ε k x = 1 ∨ ε k x = -1) ∧
    ∀ C : Finset Site, C ⊆ F → corr C = ∑ k, w k * ∏ x ∈ C, ε k x

theorem rep_empty : Rep ∅ := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 1, fun _ => zero_le_one,
    fun _ _ => Or.inl rfl, ?_⟩
  intro C hC
  have hCe : C = ∅ := Finset.subset_empty.mp hC
  rw [hCe]
  simp [corr_empty]

theorem prod_symmDiff_singleton (ε : Site → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (C : Finset Site) (m : Site) :
    ε m * ∏ x ∈ C, ε x = ∏ x ∈ C ∆ {m}, ε x := by
  have hsq : ε m * ε m = 1 := by
    rcases hε m with h | h <;> rw [h] <;> norm_num
  by_cases hm : m ∈ C
  · have hsd : C ∆ {m} = C.erase m := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨hx, hxm⟩ | ⟨hxm, hx⟩)
        · exact ⟨hxm, hx⟩
        · exact absurd (by rw [hxm]; exact hm) hx
      · rintro ⟨hxm, hx⟩
        exact Or.inl ⟨hx, hxm⟩
    rw [hsd, ← Finset.mul_prod_erase C ε hm, ← mul_assoc, hsq, one_mul]
  · have hsd : C ∆ {m} = insert m C := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hxm, _⟩)
        · exact Or.inr hx
        · exact Or.inl hxm
      · rintro (hxm | hx)
        · exact Or.inr ⟨hxm, fun hx => hm (by rw [← hxm]; exact hx)⟩
        · exact Or.inl ⟨hx, fun hxm => hm (by rw [← hxm]; exact hx)⟩
    rw [hsd, Finset.prod_insert hm]

/-- One more site: the new spin is a reference sign `σ` times an independent sign of mean `q`. -/
theorem rep_insert (F : Finset Site) (x₀ : Site) (hx₀ : x₀ ∉ F) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ : (Site → ℝ) → ℝ)
    (hσ : ∀ ε : Site → ℝ, (∀ x, ε x = 1 ∨ ε x = -1) → (σ ε = 1 ∨ σ ε = -1))
    (T : Finset Site → Finset Site) (hT : ∀ C : Finset Site, C ⊆ F → T C ⊆ F)
    (hprod : ∀ ε : Site → ℝ, (∀ x, ε x = 1 ∨ ε x = -1) → ∀ C : Finset Site, C ⊆ F →
      σ ε * ∏ x ∈ C, ε x = ∏ x ∈ T C, ε x)
    (hrec : ∀ C : Finset Site, C ⊆ F → corr (insert x₀ C) = q * corr (T C))
    (h : Rep F) : Rep (insert x₀ F) := by
  obtain ⟨κ, hκ, w, ε, hw, hε, hrep⟩ := h
  refine ⟨κ × Bool, inferInstance,
    fun kb => (if kb.2 then (1 + q) / 2 else (1 - q) / 2) * w kb.1,
    fun kb => Function.update (ε kb.1) x₀ (if kb.2 then σ (ε kb.1) else -σ (ε kb.1)),
    ?_, ?_, ?_⟩
  · rintro ⟨k, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_nonneg (by linarith) (hw k)
    · simp only [↓reduceIte]
      exact mul_nonneg (by linarith) (hw k)
  · rintro ⟨k, b⟩ x
    dsimp only
    by_cases hx : x = x₀
    · rw [hx, Function.update_self]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hσ (ε k) (hε k) with h | h
        · right
          rw [h]
        · left
          rw [h]
          norm_num
      · simp only [↓reduceIte]
        exact hσ (ε k) (hε k)
    · rw [Function.update_of_ne hx]
      exact hε k x
  · intro C hC
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    by_cases hx : x₀ ∈ C
    · have hC₀ : C \ {x₀} ⊆ F := by
        intro y hy
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
        rcases Finset.mem_insert.mp (hC hy.1) with h | h
        · exact absurd h hy.2
        · exact h
      have hCeq : C = insert x₀ (C \ {x₀}) := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hy
          by_cases hyx : y = x₀
          · exact Or.inl hyx
          · exact Or.inr ⟨hy, hyx⟩
        · rintro (hyx | ⟨hy, _⟩)
          · rw [hyx]
            exact hx
          · exact hy
      have hterm : ∀ k : κ,
          (1 + q) / 2 * w k * ∏ x ∈ C, Function.update (ε k) x₀ (σ (ε k)) x +
            (1 - q) / 2 * w k * ∏ x ∈ C, Function.update (ε k) x₀ (-σ (ε k)) x =
          q * (w k * ∏ x ∈ T (C \ {x₀}), ε k x) := by
        intro k
        rw [Finset.prod_update_of_mem hx, Finset.prod_update_of_mem hx,
          ← hprod (ε k) (hε k) (C \ {x₀}) hC₀]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum,
        ← hrep (T (C \ {x₀})) (hT _ hC₀), ← hrec (C \ {x₀}) hC₀, ← hCeq]
    · have hCF : C ⊆ F := by
        intro y hy
        rcases Finset.mem_insert.mp (hC hy) with h | h
        · exact absurd (by rw [← h]; exact hy) hx
        · exact h
      have hterm : ∀ k : κ,
          (1 + q) / 2 * w k * ∏ x ∈ C, Function.update (ε k) x₀ (σ (ε k)) x +
            (1 - q) / 2 * w k * ∏ x ∈ C, Function.update (ε k) x₀ (-σ (ε k)) x =
          w k * ∏ x ∈ C, ε k x := by
        intro k
        rw [Finset.prod_update_of_notMem hx, Finset.prod_update_of_notMem hx]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← hrep C hCF]

/-- **Every finite window has a mixture representation.**  Induction on the window: remove a
site that is the top of its line. -/
theorem rep_all (F : Finset Site) : Rep F := by
  induction hn : F.card generalizing F with
  | zero =>
    have hF : F = ∅ := Finset.card_eq_zero.mp hn
    rw [hF]
    exact rep_empty
  | succ n ih =>
    have hne : F.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨z, hz⟩ := hne
    obtain ⟨x₀, hx₀mem, hx₀top⟩ := Finset.exists_max_image (F.filter (fun y => y.1 = z.1))
      Prod.snd ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
    have hx₀F : x₀ ∈ F := (Finset.mem_filter.mp hx₀mem).1
    have hx₀dir : x₀.1 = z.1 := (Finset.mem_filter.mp hx₀mem).2
    have hcard : (F.erase x₀).card = n := by
      rw [Finset.card_erase_of_mem hx₀F, hn]
      rfl
    have hrep' := ih (F.erase x₀) hcard
    have hnot : x₀ ∉ F.erase x₀ := Finset.notMem_erase x₀ F
    rw [← Finset.insert_erase hx₀F]
    by_cases hex : ∃ y ∈ F.erase x₀, y.1 = x₀.1
    · obtain ⟨y, hy, hydir⟩ := hex
      obtain ⟨mm, hmmem, hmtop⟩ := Finset.exists_max_image
        ((F.erase x₀).filter (fun y => y.1 = x₀.1)) Prod.snd
        ⟨y, Finset.mem_filter.mpr ⟨hy, hydir⟩⟩
      have hmF' : mm ∈ F.erase x₀ := (Finset.mem_filter.mp hmmem).1
      have hmdir : mm.1 = x₀.1 := (Finset.mem_filter.mp hmmem).2
      have hmle : mm.2 ≤ x₀.2 := hx₀top mm (Finset.mem_filter.mpr
        ⟨Finset.mem_of_mem_erase hmF', hmdir.trans hx₀dir⟩)
      have hmne : mm ≠ x₀ := Finset.ne_of_mem_erase hmF'
      have hmlt : mm.2 < x₀.2 := lt_of_le_of_ne hmle (fun heq => hmne (Prod.ext hmdir heq))
      refine rep_insert (F.erase x₀) x₀ hnot (Real.exp (-(x₀.2 - mm.2))) (Real.exp_pos _).le ?_
        (fun ε => ε mm) (fun ε hε => hε mm) (fun C => C ∆ {mm}) ?_ ?_ ?_ hrep'
      · rw [Real.exp_le_one_iff]
        linarith
      · intro C hC x hx
        rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
        · exact hC h
        · rw [Finset.mem_singleton] at h
          rw [h]
          exact hmF'
      · intro ε hε C _
        exact prod_symmDiff_singleton ε hε C mm
      · intro C hC
        have hx₀eq : x₀ = (x₀.1, x₀.2) := rfl
        have hmmeq : mm = (x₀.1, mm.2) := Prod.ext hmdir rfl
        have htop : ∀ s, (x₀.1, s) ∈ C → s ≤ mm.2 := by
          intro s hs
          exact hmtop (x₀.1, s) (Finset.mem_filter.mpr ⟨hC hs, rfl⟩)
        have hstep := corr_insert_top C x₀.1 mm.2 x₀.2 htop hmlt
        rw [← hmmeq] at hstep
        exact hstep
    · refine rep_insert (F.erase x₀) x₀ hnot 0 le_rfl zero_le_one (fun _ => 1)
        (fun _ _ => Or.inl rfl) id (fun C hC => hC) (fun ε _ C _ => one_mul _) ?_ hrep'
      intro C hC
      rw [zero_mul]
      exact corr_insert_alone C x₀.1 x₀.2 (fun s hs => hex ⟨(x₀.1, s), hC hs, rfl⟩)

/-! ### 4. The state on the polynomial algebra of the sites -/

/-- The sites of odd exponent of a monomial. -/
def oddSupp {σ : Type*} (d : σ →₀ ℕ) : Finset σ := d.support.filter (fun x => Odd (d x))

theorem oddSupp_subset_support {σ : Type*} (d : σ →₀ ℕ) : oddSupp d ⊆ d.support :=
  Finset.filter_subset _ _

/-- The expectation: on a monomial, the correlation of its sites of odd exponent (a spin squares
to `1`). -/
def ev : MvPolynomial Site ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials Site ℝ).constr ℝ (fun d => corr (oddSupp d))

theorem ev_monomial (d : Site →₀ ℕ) (r : ℝ) :
    ev (MvPolynomial.monomial d r) = r * corr (oddSupp d) := by
  have h : MvPolynomial.monomial d r = r • (MvPolynomial.basisMonomials Site ℝ) d := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  unfold ev
  rw [Module.Basis.constr_basis, smul_eq_mul]

theorem eval_monomial_sign (ε : Site → ℝ) (hε : ∀ x, ε x = 1 ∨ ε x = -1) (d : Site →₀ ℕ) :
    MvPolynomial.eval ε (MvPolynomial.monomial d 1) = ∏ x ∈ oddSupp d, ε x := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, oddSupp, Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases ho : Odd (d x)
  · rw [ite_eq_left ho]
    rcases hε x with h | h
    · rw [h, one_pow]
    · rw [h, ho.neg_one_pow]
  · rw [ite_eq_right ho]
    rcases hε x with h | h
    · rw [h, one_pow]
    · rw [h, (Nat.not_odd_iff_even.mp ho).neg_one_pow]

/-- A mixture representation of the correlation on a window gives the expectation of every
polynomial in the variables of the window as the same mixture of point evaluations. -/
theorem ev_eq_sum_eval (F : Finset Site) (κ : Type) [Fintype κ] (w : κ → ℝ) (ε : κ → Site → ℝ)
    (hε : ∀ k x, ε k x = 1 ∨ ε k x = -1)
    (hrep : ∀ C : Finset Site, C ⊆ F → corr C = ∑ k, w k * ∏ x ∈ C, ε k x)
    (p : MvPolynomial Site ℝ) (hp : p.vars ⊆ F) :
    ev p = ∑ k, w k * MvPolynomial.eval (ε k) p := by
  have h1 : ev p = ev (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v)) :=
    congrArg ev p.as_sum
  rw [h1, map_sum]
  have hterm : ∀ d ∈ p.support, ev (MvPolynomial.monomial d (p.coeff d)) =
      ∑ k, w k * (p.coeff d * MvPolynomial.eval (ε k) (MvPolynomial.monomial d 1)) := by
    intro d hd
    have hsub : oddSupp d ⊆ F := by
      intro x hx
      apply hp
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨d, hd, oddSupp_subset_support d hx⟩
    rw [ev_monomial, hrep _ hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_monomial_sign (ε k) (hε k) d]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h2 : MvPolynomial.eval (ε k) p =
      MvPolynomial.eval (ε k) (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v)) :=
    congrArg (MvPolynomial.eval (ε k)) p.as_sum
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]

/-- **The state is positive on squares.** -/
theorem ev_mul_self_nonneg (p : MvPolynomial Site ℝ) : 0 ≤ ev (p * p) := by
  obtain ⟨κ, hκ, w, ε, hw, hε, hrep⟩ := rep_all p.vars
  have hvars : (p * p).vars ⊆ p.vars := by
    intro x hx
    have h := MvPolynomial.vars_mul p p hx
    rw [Finset.union_self] at h
    exact h
  rw [ev_eq_sum_eval p.vars κ w ε hε hrep (p * p) hvars]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [map_mul]
  exact mul_nonneg (hw k) (mul_self_nonneg _)

theorem ev_one : ev 1 = 1 := by
  have h : (1 : MvPolynomial Site ℝ) = MvPolynomial.monomial 0 1 := rfl
  rw [h, ev_monomial]
  simp [oddSupp, corr_empty]

/-! ### 5. The Euclidean group on the sites -/

/-- A rotation turns the direction of a site. -/
def rotSite (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Site) : Site := (R.1.mulVec x.1, x.2)

/-- A translation moves a site along its line by the component of the translation on the
direction of the line. -/
def trSite (v : Fin 4 → ℝ) (x : Site) : Site := (x.1, x.2 + x.1 ⬝ᵥ v)

theorem orth_mulVec_injective (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    Function.Injective (fun u : Fin 4 → ℝ => R.1.mulVec u) := by
  intro x y hxy
  have horth : star R.1 * R.1 = 1 := (Unitary.mem_iff.mp R.2).1
  have hxy' : R.1.mulVec x = R.1.mulVec y := hxy
  calc x = (star R.1 * R.1).mulVec x := by rw [horth, Matrix.one_mulVec]
    _ = (star R.1).mulVec (R.1.mulVec x) := (Matrix.mulVec_mulVec x (star R.1) R.1).symm
    _ = (star R.1).mulVec (R.1.mulVec y) := by rw [hxy']
    _ = (star R.1 * R.1).mulVec y := Matrix.mulVec_mulVec y (star R.1) R.1
    _ = y := by rw [horth, Matrix.one_mulVec]

theorem orth_dotProduct (R : Matrix.orthogonalGroup (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    R.1.mulVec u ⬝ᵥ R.1.mulVec v = u ⬝ᵥ v := by
  have hstar : star R.1 = R.1.transpose := by
    ext i j
    simp
  have horth : R.1.transpose * R.1 = 1 := by
    rw [← hstar]
    exact (Unitary.mem_iff.mp R.2).1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
    Matrix.one_mulVec]

theorem rotSite_one : rotSite 1 = id := by
  funext x
  simp [rotSite]

theorem rotSite_mul (R R' : Matrix.orthogonalGroup (Fin 4) ℝ) :
    rotSite (R * R') = rotSite R ∘ rotSite R' := by
  funext x
  simp [rotSite, Matrix.mulVec_mulVec]

theorem trSite_zero : trSite 0 = id := by
  funext x
  simp [trSite]

theorem trSite_add (v w : Fin 4 → ℝ) : trSite (v + w) = trSite v ∘ trSite w := by
  funext x
  simp only [trSite, Function.comp_apply, dotProduct_add]
  refine Prod.ext rfl ?_
  simp only
  ring

theorem rotSite_trSite (R : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    rotSite R ∘ trSite v = trSite (R.1.mulVec v) ∘ rotSite R := by
  funext x
  simp only [rotSite, trSite, Function.comp_apply, orth_dotProduct]

theorem rotSite_injective (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    Function.Injective (rotSite R) := by
  intro x y h
  have h1 : R.1.mulVec x.1 = R.1.mulVec y.1 := (Prod.mk.inj h).1
  exact Prod.ext (orth_mulVec_injective R h1) (Prod.mk.inj h).2

theorem trSite_injective (v : Fin 4 → ℝ) : Function.Injective (trSite v) := by
  intro x y h
  have h1 : x.1 = y.1 := (Prod.mk.inj h).1
  have h2 : x.2 + x.1 ⬝ᵥ v = y.2 + y.1 ⬝ᵥ v := (Prod.mk.inj h).2
  rw [h1] at h2
  exact Prod.ext h1 (add_right_cancel h2)

/-- A map of the sites that sends lines to lines injectively and acts on each line by a map
preserving the chain's correlation preserves the correlation. -/
theorem corr_image (a : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (ha : Function.Injective a)
    (b : (Fin 4 → ℝ) → ℝ → ℝ) (hb : ∀ (u : Fin 4 → ℝ) (B : Finset ℝ), tel (B.image (b u)) = tel B)
    (C : Finset Site) :
    corr (C.image (fun x : Site => ((a x.1, b x.1 x.2) : Site))) = corr C := by
  have hdirs : (C.image (fun x : Site => ((a x.1, b x.1 x.2) : Site))).image Prod.fst =
      (C.image Prod.fst).image a := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  unfold corr
  rw [hdirs, Finset.prod_image (fun u _ v _ h => ha h)]
  refine Finset.prod_congr rfl fun u _ => ?_
  have hline : line (a u) (C.image (fun x : Site => ((a x.1, b x.1 x.2) : Site))) =
      (line u C).image (b u) := by
    ext s
    simp only [mem_line, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have h1 : a x.1 = a u := (Prod.mk.inj hxe).1
      have h2 : b x.1 x.2 = s := (Prod.mk.inj hxe).2
      have hxu : x.1 = u := ha h1
      refine ⟨x.2, ?_, ?_⟩
      · rw [← hxu]
        exact hx
      · rw [← hxu]
        exact h2
    · rintro ⟨t, ht, hts⟩
      exact ⟨(u, t), ht, by rw [← hts]⟩
  rw [hline, hb]

theorem corr_image_rotSite (R : Matrix.orthogonalGroup (Fin 4) ℝ) (C : Finset Site) :
    corr (C.image (rotSite R)) = corr C :=
  corr_image (fun u => R.1.mulVec u) (orth_mulVec_injective R) (fun _ s => s)
    (fun _ B => by rw [Finset.image_id']) C

theorem corr_image_trSite (v : Fin 4 → ℝ) (C : Finset Site) :
    corr (C.image (trSite v)) = corr C :=
  corr_image id Function.injective_id (fun u s => s + u ⬝ᵥ v)
    (fun u B => tel_image_add B (u ⬝ᵥ v)) C

theorem mem_oddSupp {σ : Type*} {d : σ →₀ ℕ} {x : σ} : x ∈ oddSupp d ↔ Odd (d x) := by
  unfold oddSupp
  rw [Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun h0 => ?_, h⟩
    rw [h0] at h
    exact Nat.not_odd_zero h

theorem oddSupp_mapDomain {σ τ : Type*} [DecidableEq τ] (f : σ → τ)
    (hf : Function.Injective f) (d : σ →₀ ℕ) :
    oddSupp (d.mapDomain f) = (oddSupp d).image f := by
  ext y
  rw [mem_oddSupp, Finset.mem_image]
  constructor
  · intro hyodd
    have hy : y ∈ (d.mapDomain f).support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      rw [h0] at hyodd
      exact Nat.not_odd_zero hyodd
    rw [Finsupp.mapDomain_support_of_injective hf] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective hf] at hyodd
    exact ⟨x, mem_oddSupp.mpr hyodd, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact mem_oddSupp.mp hx

theorem oddSupp_add_of_disjoint {σ : Type*} [DecidableEq σ] (d₁ d₂ : σ →₀ ℕ)
    (h : Disjoint d₁.support d₂.support) :
    oddSupp (d₁ + d₂) = oddSupp d₁ ∪ oddSupp d₂ := by
  ext x
  rw [Finset.mem_union, mem_oddSupp, mem_oddSupp, mem_oddSupp, Finsupp.add_apply]
  by_cases h1 : d₁ x = 0
  · rw [h1, zero_add]
    simp
  · have h2 : d₂ x = 0 := by
      by_contra h2
      exact Finset.disjoint_left.mp h (Finsupp.mem_support_iff.mpr h1)
        (Finsupp.mem_support_iff.mpr h2)
    rw [h2, add_zero]
    simp

/-- A relabelling of the sites that preserves the correlation preserves the expectation. -/
theorem ev_rename (f : Site → Site) (hf : Function.Injective f)
    (hcorr : ∀ C : Finset Site, corr (C.image f) = corr C) (p : MvPolynomial Site ℝ) :
    ev (MvPolynomial.rename f p) = ev p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [MvPolynomial.rename_monomial, ev_monomial, ev_monomial, oddSupp_mapDomain f hf, hcorr]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-! ### 6. Two lines and the pair chain -/

theorem corr_union_of_disjoint_dirs (C₁ C₂ : Finset Site)
    (h : Disjoint (C₁.image Prod.fst) (C₂.image Prod.fst)) :
    corr (C₁ ∪ C₂) = corr C₁ * corr C₂ := by
  unfold corr
  rw [Finset.image_union, Finset.prod_union h]
  congr 1
  · refine Finset.prod_congr rfl fun u hu => ?_
    have hl : line u (C₁ ∪ C₂) = line u C₁ := by
      ext s
      simp only [mem_line, Finset.mem_union]
      constructor
      · rintro (h1 | h2)
        · exact h1
        · exact absurd (Finset.mem_image.mpr ⟨(u, s), h2, rfl⟩) (Finset.disjoint_left.mp h hu)
      · exact Or.inl
    rw [hl]
  · refine Finset.prod_congr rfl fun u hu => ?_
    have hl : line u (C₁ ∪ C₂) = line u C₂ := by
      ext s
      simp only [mem_line, Finset.mem_union]
      constructor
      · rintro (h1 | h2)
        · exact absurd hu (Finset.disjoint_left.mp h (Finset.mem_image.mpr ⟨(u, s), h1, rfl⟩))
        · exact h2
      · exact Or.inr
    rw [hl]

theorem corr_line_image (u : Fin 4 → ℝ) (B : Finset ℝ) :
    corr (B.image (fun s : ℝ => ((u, s) : Site))) = tel B := by
  have hsub : (B.image (fun s : ℝ => ((u, s) : Site))).image Prod.fst ⊆ {u} := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    exact Finset.mem_singleton_self u
  rw [corr_eq_prod _ _ hsub, Finset.prod_singleton]
  congr 1
  ext s
  simp only [mem_line, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, hts⟩
    rw [← (Prod.mk.inj hts).2]
    exact ht
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- The direction of the time axis, scaled by `lam`. -/
def eDir (lam : ℝ) : Fin 4 → ℝ := Pi.single 0 lam

theorem eDir_ne_neg (lam : ℝ) (hlam : lam ≠ 0) : eDir lam ≠ -eDir lam := by
  intro h
  have h0 := congrFun h 0
  simp only [eDir, Pi.neg_apply, Pi.single_eq_same] at h0
  apply hlam
  linarith

/-- The pair observable at the position `s`: the spin of the line of `eDir lam` at `s` times
the spin of the opposite line at `-s`. -/
def pairGen (lam : ℝ) (s : ℝ) : MvPolynomial Site ℝ :=
  MvPolynomial.X (eDir lam, s) * MvPolynomial.X (-eDir lam, -s)

/-- The algebra of the pair observables at all positions. -/
def pairHom (lam : ℝ) : MvPolynomial ℝ ℝ →ₐ[ℝ] MvPolynomial Site ℝ :=
  MvPolynomial.aeval (pairGen lam)

theorem monomial_one_eq_prod {σ : Type*} (D : σ →₀ ℕ) :
    (MvPolynomial.monomial D (1 : ℝ)) =
      ∏ n ∈ D.support, (MvPolynomial.X n : MvPolynomial σ ℝ) ^ D n := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  rfl

theorem pairHom_monomial (lam : ℝ) (D : ℝ →₀ ℕ) :
    pairHom lam (MvPolynomial.monomial D 1) =
      MvPolynomial.monomial (D.mapDomain (fun s : ℝ => ((eDir lam, s) : Site)) +
        D.mapDomain (fun s : ℝ => ((-eDir lam, -s) : Site))) 1 := by
  have h : pairHom lam (MvPolynomial.monomial D 1) =
      MvPolynomial.rename (fun s : ℝ => ((eDir lam, s) : Site)) (MvPolynomial.monomial D 1) *
        MvPolynomial.rename (fun s : ℝ => ((-eDir lam, -s) : Site))
          (MvPolynomial.monomial D 1) := by
    rw [monomial_one_eq_prod, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, map_pow, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X, ← mul_pow]
    unfold pairHom
    rw [MvPolynomial.aeval_X]
    rfl
  rw [h, MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

/-- The expectation of a monomial of pair observables: the square of the chain's correlation,
that is, the correlation of the pair chain, with the two-point function `exp (-2 |s - t|)`. -/
theorem ev_pairHom_monomial (lam : ℝ) (hlam : lam ≠ 0) (D : ℝ →₀ ℕ) (c : ℝ) :
    ev (pairHom lam (MvPolynomial.monomial D c)) = c * (tel (oddSupp D) * tel (oddSupp D)) := by
  have hc : MvPolynomial.monomial D c = c • MvPolynomial.monomial D (1 : ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, smul_eq_mul, pairHom_monomial, ev_monomial, one_mul]
  congr 1
  have ha : Function.Injective (fun s : ℝ => ((eDir lam, s) : Site)) :=
    fun s t h => (Prod.mk.inj h).2
  have hb : Function.Injective (fun s : ℝ => ((-eDir lam, -s) : Site)) :=
    fun s t h => neg_injective (Prod.mk.inj h).2
  have hne : eDir lam ≠ -eDir lam := eDir_ne_neg lam hlam
  have hdisj : Disjoint (D.mapDomain (fun s : ℝ => ((eDir lam, s) : Site))).support
      (D.mapDomain (fun s : ℝ => ((-eDir lam, -s) : Site))).support := by
    rw [Finsupp.mapDomain_support_of_injective ha, Finsupp.mapDomain_support_of_injective hb,
      Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨t, _, ht⟩
    exact hne (Prod.mk.inj ht).1.symm
  have hdirs : Disjoint (((oddSupp D).image (fun s : ℝ => ((eDir lam, s) : Site))).image Prod.fst)
      (((oddSupp D).image (fun s : ℝ => ((-eDir lam, -s) : Site))).image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨y, hy, hyv⟩
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact hne hyv.symm
  have himg : (oddSupp D).image (fun s : ℝ => ((-eDir lam, -s) : Site)) =
      ((oddSupp D).image (fun s : ℝ => -s)).image (fun s : ℝ => ((-eDir lam, s) : Site)) := by
    rw [Finset.image_image]
    rfl
  rw [oddSupp_add_of_disjoint _ _ hdisj, oddSupp_mapDomain _ ha, oddSupp_mapDomain _ hb,
    corr_union_of_disjoint_dirs _ _ hdirs, corr_line_image, himg, corr_line_image,
    tel_image_neg]

/-! ### 7. The observables of positive time and the two-point formula -/

/-- The positive positions. -/
abbrev PosIdx : Type := {s : ℝ // 0 < s}

/-- The positions of odd exponent of a monomial in the positive positions. -/
def posSet (D : PosIdx →₀ ℕ) : Finset ℝ := (oddSupp D).image Subtype.val

theorem posSet_pos (D : PosIdx →₀ ℕ) : ∀ a ∈ posSet D, 0 < a := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨s, _, rfl⟩
  exact s.2

/-- The even part of the expectation of a polynomial in the pair observables of positive
time: it is the expectation. -/
def Efun : MvPolynomial PosIdx ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials PosIdx ℝ).constr ℝ (fun D => Ee (posSet D))

/-- The odd part: the component on the one excited state of the pair chain. -/
def Ofun : MvPolynomial PosIdx ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials PosIdx ℝ).constr ℝ (fun D => Oo (posSet D))

theorem Efun_monomial (D : PosIdx →₀ ℕ) (r : ℝ) :
    Efun (MvPolynomial.monomial D r) = r * Ee (posSet D) := by
  have h : MvPolynomial.monomial D r = r • (MvPolynomial.basisMonomials PosIdx ℝ) D := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  unfold Efun
  rw [Module.Basis.constr_basis, smul_eq_mul]

theorem Ofun_monomial (D : PosIdx →₀ ℕ) (r : ℝ) :
    Ofun (MvPolynomial.monomial D r) = r * Oo (posSet D) := by
  have h : MvPolynomial.monomial D r = r • (MvPolynomial.basisMonomials PosIdx ℝ) D := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  unfold Ofun
  rw [Module.Basis.constr_basis, smul_eq_mul]

/-- The reflection of a positive position. -/
def negV (s : PosIdx) : ℝ := -s.1

/-- The translation of a positive position by `τ`. -/
def shV (τ : ℝ) (s : PosIdx) : ℝ := s.1 + τ

theorem negV_injective : Function.Injective negV := fun s t h =>
  Subtype.ext (neg_injective h)

theorem shV_injective (τ : ℝ) : Function.Injective (shV τ) := fun s t h =>
  Subtype.ext (add_right_cancel h)

/-- **The two-point formula of the pair chain.**  A polynomial of positive time, reflected,
against a polynomial of positive time translated by `τ ≥ 0`: the product of the expectations
plus `exp (-2 τ)` times the product of the odd parts. -/
theorem twoPoint (lam : ℝ) (hlam : lam ≠ 0) (τ : ℝ) (hτ : 0 ≤ τ)
    (q q' : MvPolynomial PosIdx ℝ) :
    ev (pairHom lam (MvPolynomial.rename negV q * MvPolynomial.rename (shV τ) q')) =
      Efun q * Efun q' + Real.exp (-(2 * τ)) * (Ofun q * Ofun q') := by
  induction q using MvPolynomial.induction_on' with
  | monomial D r =>
    induction q' using MvPolynomial.induction_on' with
    | monomial D' r' =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, ev_pairHom_monomial lam hlam, Efun_monomial,
        Efun_monomial, Ofun_monomial, Ofun_monomial]
      have hdisj : Disjoint (D.mapDomain negV).support (D'.mapDomain (shV τ)).support := by
        rw [Finsupp.mapDomain_support_of_injective negV_injective,
          Finsupp.mapDomain_support_of_injective (shV_injective τ), Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨s, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨t, _, ht⟩
        have h1 : t.1 + τ = -s.1 := ht
        linarith [s.2, t.2]
      have hA : (oddSupp D).image negV = (posSet D).image (fun s : ℝ => -s) := by
        unfold posSet
        rw [Finset.image_image]
        rfl
      have hB : (oddSupp D').image (shV τ) = (posSet D').image (fun s : ℝ => s + τ) := by
        unfold posSet
        rw [Finset.image_image]
        rfl
      rw [oddSupp_add_of_disjoint _ _ hdisj, oddSupp_mapDomain _ negV_injective,
        oddSupp_mapDomain _ (shV_injective τ), hA, hB,
        tel_sq_reflect_union (posSet D) (posSet D') (posSet_pos D) (posSet_pos D') τ hτ]
      ring
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, mul_add, map_add, map_add, h₁, h₂, map_add, map_add]
      ring
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, add_mul, map_add, map_add, h₁, h₂, map_add, map_add]
    ring

/-- The expectation of a polynomial of positive time is its even part. -/
theorem ev_pairHom_pos (lam : ℝ) (hlam : lam ≠ 0) (q : MvPolynomial PosIdx ℝ) :
    ev (pairHom lam (MvPolynomial.rename Subtype.val q)) = Efun q := by
  induction q using MvPolynomial.induction_on' with
  | monomial D r =>
    rw [MvPolynomial.rename_monomial, ev_pairHom_monomial lam hlam, Efun_monomial,
      oddSupp_mapDomain _ Subtype.val_injective, tel_mul_self]
    rfl
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]

/-! ### 8. The time reflection on the pair observables -/

theorem theta_mulVec_single (t : ℝ) :
    (LatticeGaugeModel4D.thetaMat4D).1.mulVec (Pi.single 0 t) = Pi.single 0 (-t) := by
  funext i
  simp only [LatticeGaugeModel4D.thetaMat4D, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

theorem theta_theta_mulVec (u : Fin 4 → ℝ) :
    (LatticeGaugeModel4D.thetaMat4D).1.mulVec
      ((LatticeGaugeModel4D.thetaMat4D).1.mulVec u) = u := by
  funext i
  simp only [LatticeGaugeModel4D.thetaMat4D, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

theorem rotSite_theta_theta :
    rotSite LatticeGaugeModel4D.thetaMat4D ∘ rotSite LatticeGaugeModel4D.thetaMat4D = id := by
  funext x
  change ((LatticeGaugeModel4D.thetaMat4D.1.mulVec
    (LatticeGaugeModel4D.thetaMat4D.1.mulVec x.1), x.2) : Site) = x
  rw [theta_theta_mulVec]

theorem rotSite_theta_trSite (t : ℝ) :
    rotSite LatticeGaugeModel4D.thetaMat4D ∘ trSite (Pi.single 0 t) =
      trSite (Pi.single 0 (-t)) ∘ rotSite LatticeGaugeModel4D.thetaMat4D := by
  rw [rotSite_trSite, theta_mulVec_single]

theorem rotSite_theta_eDir (lam s : ℝ) :
    rotSite LatticeGaugeModel4D.thetaMat4D (eDir lam, s) = (-eDir lam, s) := by
  change ((LatticeGaugeModel4D.thetaMat4D.1.mulVec (eDir lam), s) : Site) = (-eDir lam, s)
  unfold eDir
  rw [theta_mulVec_single, Pi.single_neg]

theorem rotSite_theta_neg_eDir (lam s : ℝ) :
    rotSite LatticeGaugeModel4D.thetaMat4D (-eDir lam, s) = (eDir lam, s) := by
  change ((LatticeGaugeModel4D.thetaMat4D.1.mulVec (-eDir lam), s) : Site) = (eDir lam, s)
  unfold eDir
  rw [Matrix.mulVec_neg, theta_mulVec_single, Pi.single_neg, neg_neg]

/-- The time reflection swaps the two lines of a pair: on the pair observables it is the
reversal `s ↦ -s`. -/
theorem rename_theta_pairGen (lam s : ℝ) :
    MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D) (pairGen lam s) =
      pairGen lam (-s) := by
  unfold pairGen
  rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, rotSite_theta_eDir,
    rotSite_theta_neg_eDir, neg_neg, mul_comm]

theorem trSite_eDir (lam t s : ℝ) :
    trSite (Pi.single 0 t) (eDir lam, s) = (eDir lam, s + lam * t) := by
  change ((eDir lam, s + eDir lam ⬝ᵥ Pi.single 0 t) : Site) = (eDir lam, s + lam * t)
  rw [dotProduct_single]
  refine Prod.ext rfl ?_
  simp only [eDir, Pi.single_eq_same]

theorem trSite_neg_eDir (lam t s : ℝ) :
    trSite (Pi.single 0 t) (-eDir lam, -s) = (-eDir lam, -(s + lam * t)) := by
  change ((-eDir lam, -s + (-eDir lam) ⬝ᵥ Pi.single 0 t) : Site) = (-eDir lam, -(s + lam * t))
  rw [dotProduct_single]
  refine Prod.ext rfl ?_
  simp only [eDir, Pi.neg_apply, Pi.single_eq_same]
  ring

/-- The time translation by `t` moves the pair observable at `s` to `s + lam * t`. -/
theorem rename_tr_pairGen (lam t s : ℝ) :
    MvPolynomial.rename (trSite (Pi.single 0 t)) (pairGen lam s) = pairGen lam (s + lam * t) := by
  unfold pairGen
  rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, trSite_eDir, trSite_neg_eDir]

/-- The algebra of the pair observables of positive time. -/
def posHom (lam : ℝ) : MvPolynomial PosIdx ℝ →ₐ[ℝ] MvPolynomial Site ℝ :=
  MvPolynomial.aeval (fun s : PosIdx => pairGen lam s.1)

theorem posHom_eq (lam : ℝ) (q : MvPolynomial PosIdx ℝ) :
    posHom lam q = pairHom lam (MvPolynomial.rename Subtype.val q) := by
  have h : posHom lam = (pairHom lam).comp (MvPolynomial.rename Subtype.val) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, posHom, pairHom, MvPolynomial.aeval_X, MvPolynomial.rename_X]
  rw [h]
  rfl

theorem refl_posHom (lam : ℝ) (q : MvPolynomial PosIdx ℝ) :
    MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D) (posHom lam q) =
      pairHom lam (MvPolynomial.rename negV q) := by
  have h : (MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D)).comp (posHom lam) =
      (pairHom lam).comp (MvPolynomial.rename negV) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, posHom, pairHom, MvPolynomial.aeval_X, MvPolynomial.rename_X]
    exact rename_theta_pairGen lam s.1
  exact AlgHom.congr_fun h q

theorem trans_posHom (lam t : ℝ) (q : MvPolynomial PosIdx ℝ) :
    MvPolynomial.rename (trSite (Pi.single 0 t)) (posHom lam q) =
      pairHom lam (MvPolynomial.rename (shV (lam * t)) q) := by
  have h : (MvPolynomial.rename (trSite (Pi.single 0 t))).comp (posHom lam) =
      (pairHom lam).comp (MvPolynomial.rename (shV (lam * t))) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp only [AlgHom.comp_apply, posHom, pairHom, MvPolynomial.aeval_X, MvPolynomial.rename_X]
    exact rename_tr_pairGen lam t s.1
  exact AlgHom.congr_fun h q

/-- The translation of a positive position by `τ ≥ 0` is a positive position. -/
def shP (τ : ℝ) (hτ : 0 ≤ τ) (s : PosIdx) : PosIdx := ⟨s.1 + τ, add_pos_of_pos_of_nonneg s.2 hτ⟩

theorem trans_posHom_mem (lam t : ℝ) (hlt : 0 ≤ lam * t) (q : MvPolynomial PosIdx ℝ) :
    MvPolynomial.rename (trSite (Pi.single 0 t)) (posHom lam q) =
      posHom lam (MvPolynomial.rename (shP (lam * t) hlt) q) := by
  rw [trans_posHom, posHom_eq, MvPolynomial.rename_rename]
  rfl

/-- **The two-point formula on the observables of positive time.** -/
theorem pos_twoPoint (lam : ℝ) (hlam : 0 < lam) (q : MvPolynomial PosIdx ℝ) (t : ℝ)
    (ht : 0 ≤ t) :
    ev (MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D) (posHom lam q) *
        MvPolynomial.rename (trSite (Pi.single 0 t)) (posHom lam q)) =
      Efun q * Efun q + Real.exp (-(2 * (lam * t))) * (Ofun q * Ofun q) := by
  rw [refl_posHom, trans_posHom, ← map_mul,
    twoPoint lam hlam.ne' (lam * t) (mul_nonneg hlam.le ht) q q]

theorem pos_ev (lam : ℝ) (hlam : 0 < lam) (q : MvPolynomial PosIdx ℝ) :
    ev (posHom lam q) = Efun q := by
  rw [posHom_eq, ev_pairHom_pos lam hlam.ne']

theorem pos_twoPoint_zero (lam : ℝ) (hlam : 0 < lam) (q : MvPolynomial PosIdx ℝ) :
    ev (MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D) (posHom lam q) *
        posHom lam q) = Efun q * Efun q + Ofun q * Ofun q := by
  have h := pos_twoPoint lam hlam q 0 le_rfl
  have h0 : MvPolynomial.rename (trSite (Pi.single 0 (0 : ℝ))) (posHom lam q) = posHom lam q := by
    rw [Pi.single_zero, trSite_zero, MvPolynomial.rename_id]
    rfl
  rw [h0] at h
  rw [h]
  simp

/-! ### 9. The datum -/

theorem rename_mem_span_X (f : Site → Site) (a : MvPolynomial Site ℝ)
    (ha : a ∈ Submodule.span ℝ (Set.range (MvPolynomial.X : Site → MvPolynomial Site ℝ))) :
    MvPolynomial.rename f a ∈
      Submodule.span ℝ (Set.range (MvPolynomial.X : Site → MvPolynomial Site ℝ)) := by
  refine Submodule.span_induction (fun y hy => ?_) (by simp)
    (fun x y _ _ hx hy => by
      rw [map_add]
      exact Submodule.add_mem _ hx hy)
    (fun r x _ hx => by
      rw [map_smul]
      exact Submodule.smul_mem _ r hx) ha
  rcases hy with ⟨x, rfl⟩
  rw [MvPolynomial.rename_X]
  exact Submodule.subset_span ⟨f x, rfl⟩

/-- **THE DATUM.**  The polynomial algebra of the spins at the sites, with the expectation of
independent two-state Markov chains on the lines; the Euclidean group acts on the sites; the
observables of positive time are the polynomials in the pair observables of the time axis at
positive positions.  No gauge group occurs. -/
abbrev spinDatum (lam : ℝ) (hlam : 0 < lam) : EuclideanDatum where
  Obs := MvPolynomial Site ℝ
  ev := ev
  ev_one := ev_one
  ev_sq_nonneg := ev_mul_self_nonneg
  fields := Submodule.span ℝ (Set.range (MvPolynomial.X : Site → MvPolynomial Site ℝ))
  fields_gen := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_mono Submodule.subset_span
  rot R := MvPolynomial.rename (rotSite R)
  rot_one a := by
    rw [rotSite_one, MvPolynomial.rename_id]
    rfl
  rot_mul R R' a := by
    rw [MvPolynomial.rename_rename, rotSite_mul]
  rot_fields R a ha := rename_mem_span_X (rotSite R) a ha
  ev_rot R a := ev_rename (rotSite R) (rotSite_injective R) (corr_image_rotSite R) a
  tr4 v := MvPolynomial.rename (trSite v)
  tr4_zero a := by
    rw [trSite_zero, MvPolynomial.rename_id]
    rfl
  tr4_add v w a := by
    rw [MvPolynomial.rename_rename, trSite_add]
  tr4_fields v a ha := rename_mem_span_X (trSite v) a ha
  ev_tr4 v a := ev_rename (trSite v) (trSite_injective v) (corr_image_trSite v) a
  rot_tr4 R v a := by
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, rotSite_trSite]
  θmat := LatticeGaugeModel4D.thetaMat4D
  θmat_eq := rfl
  refl := MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D)
  refl_eq _ := rfl
  refl_refl a := by
    rw [MvPolynomial.rename_rename, rotSite_theta_theta, MvPolynomial.rename_id]
    rfl
  trans t := MvPolynomial.rename (trSite (Pi.single 0 t))
  trans_eq _ _ := rfl
  refl_trans t a := by
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, rotSite_theta_trSite]
  Pos := (posHom lam).range
  trans_pos t ht a ha := by
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp ha
    rw [trans_posHom_mem lam t (mul_nonneg hlam.le ht) q]
    exact (AlgHom.mem_range _).mpr ⟨_, rfl⟩
  rp a ha := by
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp ha
    rw [pos_twoPoint_zero lam hlam q]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem ev_X (x : Site) : ev (MvPolynomial.X x) = 0 := by
  have h : (MvPolynomial.X x : MvPolynomial Site ℝ) =
      MvPolynomial.monomial (Finsupp.single x 1) 1 := rfl
  rw [h, ev_monomial, one_mul]
  have hodd : oddSupp (Finsupp.single x 1) = insert x ∅ := by
    ext y
    rw [mem_oddSupp, Finsupp.single_apply]
    split_ifs with hxy
    · simp [hxy]
    · simp [Ne.symm hxy]
  rw [hodd]
  exact corr_insert_alone ∅ x.1 x.2 (by simp)

theorem ev_X_pow_even (x : Site) (n : ℕ) (hn : Even n) : ev (MvPolynomial.X x ^ n) = 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, ev_monomial, one_mul]
  have hodd : oddSupp (Finsupp.single x n) = ∅ := by
    ext y
    rw [mem_oddSupp, Finsupp.single_apply]
    split_ifs with hxy
    · simp [Nat.not_odd_iff_even.mpr hn]
    · simp
  rw [hodd, corr_empty]

/-- **The fourth cumulant of a spin is `-2`**: a field of the datum is not Gaussian. -/
theorem spinDatum_cumulant4 (lam : ℝ) (hlam : 0 < lam) (x : Site) :
    LatticeGaugeModel4D.ConnectedCumulant4 (spinDatum lam hlam) (MvPolynomial.X x) = -2 := by
  unfold LatticeGaugeModel4D.ConnectedCumulant4
  change ev ((MvPolynomial.X x - algebraMap ℝ (MvPolynomial Site ℝ) (ev (MvPolynomial.X x))) ^ 4) -
    3 * (ev ((MvPolynomial.X x -
      algebraMap ℝ (MvPolynomial Site ℝ) (ev (MvPolynomial.X x))) ^ 2)) ^ 2 = -2
  rw [ev_X, map_zero, sub_zero, ev_X_pow_even x 4 ⟨2, rfl⟩, ev_X_pow_even x 2 ⟨1, rfl⟩]
  norm_num

theorem Ofun_X_pos (s : PosIdx) : 0 < Ofun (MvPolynomial.X s) := by
  have h : (MvPolynomial.X s : MvPolynomial PosIdx ℝ) =
      MvPolynomial.monomial (Finsupp.single s 1) 1 := rfl
  rw [h, Ofun_monomial, one_mul]
  have hodd : oddSupp (Finsupp.single s 1) = {s} := by
    ext y
    rw [mem_oddSupp, Finsupp.single_apply, Finset.mem_singleton]
    split_ifs with hsy
    · simp [hsy]
    · simp [Ne.symm hsy]
  have hne : ¬ Even (1 : ℕ) := by decide
  unfold posSet Oo
  rw [hodd, Finset.image_singleton, Finset.card_singleton, ite_eq_right hne]
  exact Real.exp_pos _

/-- **Positive time variance**: the pair observable at the position `1` has reflected variance
`> 0`. -/
theorem spinDatum_posVar (lam : ℝ) (hlam : 0 < lam) :
    LatticeGaugeModel4D.HasPositiveTimeVariance (spinDatum lam hlam) := by
  refine ⟨posHom lam (MvPolynomial.X ⟨1, one_pos⟩), (AlgHom.mem_range _).mpr ⟨_, rfl⟩, ?_⟩
  change 0 < ev (MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D)
      (posHom lam (MvPolynomial.X ⟨1, one_pos⟩)) * posHom lam (MvPolynomial.X ⟨1, one_pos⟩)) -
    (ev (posHom lam (MvPolynomial.X ⟨1, one_pos⟩))) ^ 2
  rw [pos_twoPoint_zero lam hlam, pos_ev lam hlam]
  have h := Ofun_X_pos ⟨1, one_pos⟩
  have hring : Efun (MvPolynomial.X (⟨1, one_pos⟩ : PosIdx)) *
      Efun (MvPolynomial.X (⟨1, one_pos⟩ : PosIdx)) +
      Ofun (MvPolynomial.X (⟨1, one_pos⟩ : PosIdx)) *
      Ofun (MvPolynomial.X (⟨1, one_pos⟩ : PosIdx)) -
      Efun (MvPolynomial.X (⟨1, one_pos⟩ : PosIdx)) ^ 2 =
      Ofun (MvPolynomial.X (⟨1, one_pos⟩ : PosIdx)) *
      Ofun (MvPolynomial.X (⟨1, one_pos⟩ : PosIdx)) := by ring
  rw [hring]
  exact mul_pos h h

/-- **The reflected two-point function decays exactly exponentially on the observables of
positive time**, at the rate `2 lam`. -/
theorem spinDatum_twoPoint (lam : ℝ) (hlam : 0 < lam) (x : (spinDatum lam hlam).Obs)
    (hx : x ∈ (spinDatum lam hlam).Pos) (t : ℝ) (ht : 0 ≤ t) :
    (spinDatum lam hlam).ev ((spinDatum lam hlam).refl x * (spinDatum lam hlam).trans t x) -
        ((spinDatum lam hlam).ev x) ^ 2 =
      Real.exp (-(2 * lam * t)) *
        ((spinDatum lam hlam).ev ((spinDatum lam hlam).refl x * x) -
          ((spinDatum lam hlam).ev x) ^ 2) := by
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hx
  change ev (MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D) (posHom lam q) *
      MvPolynomial.rename (trSite (Pi.single 0 t)) (posHom lam q)) - (ev (posHom lam q)) ^ 2 =
    Real.exp (-(2 * lam * t)) *
      (ev (MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D) (posHom lam q) *
        posHom lam q) - (ev (posHom lam q)) ^ 2)
  rw [pos_twoPoint lam hlam q t ht, pos_twoPoint_zero lam hlam q, pos_ev lam hlam q]
  have hexp : Real.exp (-(2 * (lam * t))) = Real.exp (-(2 * lam * t)) := by
    congr 1
    ring
  rw [hexp]
  ring

theorem spinDatum_var_nonneg (lam : ℝ) (hlam : 0 < lam) (x : (spinDatum lam hlam).Obs)
    (hx : x ∈ (spinDatum lam hlam).Pos) :
    0 ≤ (spinDatum lam hlam).ev ((spinDatum lam hlam).refl x * x) -
      ((spinDatum lam hlam).ev x) ^ 2 := by
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hx
  change 0 ≤ ev (MvPolynomial.rename (rotSite LatticeGaugeModel4D.thetaMat4D) (posHom lam q) *
      posHom lam q) - (ev (posHom lam q)) ^ 2
  rw [pos_twoPoint_zero lam hlam q, pos_ev lam hlam q]
  have hring : Efun q * Efun q + Ofun q * Ofun q - Efun q ^ 2 = Ofun q * Ofun q := by ring
  rw [hring]
  exact mul_self_nonneg _

/-! ### 10. What I-STATE and I-E1 ask of a datum -/

theorem exp_neg_two_le : Real.exp (-2) ≤ 17 / 20 := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  calc Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    _ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    _ ≤ 17 / 20 := by norm_num

/-- The reflected variance of an observable. -/
def reflVar (𝔇 : EuclideanDatum) (x : 𝔇.Obs) : ℝ := 𝔇.ev (𝔇.refl x * x) - (𝔇.ev x) ^ 2

/-- **WHAT I-STATE AND I-E1 ASK OF A DATUM, WITH THE DATUM'S OWN EXPECTATION AT EVERY RUNG.**
Along a sequence whose defects at the rungs are `1/80`, a datum passes both interfaces with
`evLat m := ev` as soon as (i) its reflected two-point function on the observables of positive
time has an exponential bound at a rate `r` with `exp (-(r · a_UV · M)) ≤ 17/20`, and (ii) that
function is continuous in the time.  No lattice, no group and no measure occur in (i) or (ii). -/
theorem interfaces_of_cluster_bound (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ)
    (M : ℕ) (hM : 0 < M) (hbar : ∀ m : ℕ, A (β m) (rungN M m) = 1 / 80)
    (𝔇 : EuclideanDatum) (K : 𝔇.Obs → ℝ) (r : ℝ)
    (hr : Real.exp (-(r * (a_UV * (M : ℝ)))) ≤ 17 / 20)
    (hc : ∀ x ∈ 𝔇.Pos, ∀ t : ℝ, 0 ≤ t →
      |𝔇.ev (𝔇.refl x * 𝔇.trans t x) - (𝔇.ev x) ^ 2| ≤ K x * Real.exp (-(r * t)))
    (hcont : ∀ x ∈ 𝔇.Pos, ∀ t : ℝ, 0 ≤ t → ∀ s : ℕ → ℝ, (∀ m, 0 ≤ s m) →
      Filter.Tendsto s Filter.atTop (nhds t) →
      Filter.Tendsto (fun m : ℕ => 𝔇.ev (𝔇.refl x * 𝔇.trans (s m) x)) Filter.atTop
        (nhds (𝔇.ev (𝔇.refl x * 𝔇.trans t x)))) :
    InterfaceIState A a_UV β M 𝔇 (fun _ => 𝔇.ev) (fun x _ => K x) ∧
      InterfaceIE1 a_UV 𝔇 (fun _ => 𝔇.ev) (fun x _ => K x) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  constructor
  · refine ⟨fun x hx m R _ => ?_⟩
    have h13 : (0 : ℝ) < (13 : ℝ) ^ m := by positivity
    have h13ne : (13 : ℝ) ^ m ≠ 0 := h13.ne'
    have ht : 0 ≤ a_UV / (13 : ℝ) ^ m * (R : ℝ) := by positivity
    have hK0 : 0 ≤ K x := by
      have h0 := hc x hx 0 le_rfl
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
      exact le_trans (abs_nonneg _) h0
    have hN : (rungN M m : ℝ) = (13 : ℝ) ^ m * (M : ℝ) := by simp [rungN]
    have hy0 : 0 ≤ (R : ℝ) / (rungN M m : ℝ) := by
      rw [hN]
      positivity
    have hrt : r * (a_UV / (13 : ℝ) ^ m * (R : ℝ)) =
        r * (a_UV * (M : ℝ)) * ((R : ℝ) / (rungN M m : ℝ)) := by
      rw [hN]
      field_simp
    have hexp : Real.exp (-(r * (a_UV / (13 : ℝ) ^ m * (R : ℝ)))) ≤
        (68 * (1 / 80 : ℝ)) ^ ((R : ℝ) / (rungN M m : ℝ)) := by
      have h1 : Real.exp (-(r * (a_UV / (13 : ℝ) ^ m * (R : ℝ)))) =
          Real.exp (-(r * (a_UV * (M : ℝ)))) ^ ((R : ℝ) / (rungN M m : ℝ)) := by
        rw [← Real.exp_mul, hrt, neg_mul]
      rw [h1]
      refine Real.rpow_le_rpow (Real.exp_pos _).le ?_ hy0
      have h17 : (68 * (1 / 80 : ℝ)) = 17 / 20 := by norm_num
      rw [h17]
      exact hr
    change |𝔇.ev (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) - (𝔇.ev x) ^ 2| ≤
      K x * (68 * A (β m) (rungN M m)) ^ ((R : ℝ) / (rungN M m : ℝ))
    rw [hbar m]
    exact le_trans (hc x hx _ ht) (mul_le_mul_of_nonneg_left hexp hK0)
  · refine ⟨fun x _ => ⟨K x, fun _ => le_rfl⟩, fun a => tendsto_const_nhds, ?_⟩
    intro x hx t ht R hR
    exact hcont x hx t ht (fun m => a_UV / (13 : ℝ) ^ m * (R m : ℝ)) (fun m => by positivity) hR

/-! ### 11. The spin datum passes both interfaces -/

theorem spinDatum_cluster (lam : ℝ) (hlam : 0 < lam) (x : (spinDatum lam hlam).Obs)
    (hx : x ∈ (spinDatum lam hlam).Pos) (t : ℝ) (ht : 0 ≤ t) :
    |(spinDatum lam hlam).ev ((spinDatum lam hlam).refl x * (spinDatum lam hlam).trans t x) -
        ((spinDatum lam hlam).ev x) ^ 2| ≤
      reflVar (spinDatum lam hlam) x * Real.exp (-(2 * lam * t)) := by
  unfold reflVar
  rw [spinDatum_twoPoint lam hlam x hx t ht,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (spinDatum_var_nonneg lam hlam x hx))]
  exact le_of_eq (mul_comm _ _)

theorem spinDatum_continuity (lam : ℝ) (hlam : 0 < lam) (x : (spinDatum lam hlam).Obs)
    (hx : x ∈ (spinDatum lam hlam).Pos) (t : ℝ) (ht : 0 ≤ t) (s : ℕ → ℝ) (hs : ∀ m, 0 ≤ s m)
    (hst : Filter.Tendsto s Filter.atTop (nhds t)) :
    Filter.Tendsto
      (fun m : ℕ => (spinDatum lam hlam).ev
        ((spinDatum lam hlam).refl x * (spinDatum lam hlam).trans (s m) x)) Filter.atTop
      (nhds ((spinDatum lam hlam).ev
        ((spinDatum lam hlam).refl x * (spinDatum lam hlam).trans t x))) := by
  have hform : ∀ τ : ℝ, 0 ≤ τ →
      (spinDatum lam hlam).ev ((spinDatum lam hlam).refl x * (spinDatum lam hlam).trans τ x) =
        ((spinDatum lam hlam).ev x) ^ 2 +
          Real.exp (-(2 * lam * τ)) * reflVar (spinDatum lam hlam) x := by
    intro τ hτ
    have h := spinDatum_twoPoint lam hlam x hx τ hτ
    unfold reflVar
    linarith
  have hfun : (fun m : ℕ => (spinDatum lam hlam).ev
      ((spinDatum lam hlam).refl x * (spinDatum lam hlam).trans (s m) x)) =
      fun m : ℕ => ((spinDatum lam hlam).ev x) ^ 2 +
        Real.exp (-(2 * lam * s m)) * reflVar (spinDatum lam hlam) x :=
    funext fun m => hform (s m) (hs m)
  rw [hfun, hform t ht]
  have hexp : Filter.Tendsto (fun m : ℕ => Real.exp (-(2 * lam * s m))) Filter.atTop
      (nhds (Real.exp (-(2 * lam * t)))) :=
    (Real.continuous_exp.tendsto _).comp ((hst.const_mul (2 * lam)).neg)
  exact (hexp.mul_const _).const_add _

/-- The scale of the datum for the spacing `a_UV` and the base side `M`: the pair chain then
decays by `exp (-2)` over the physical time `a_UV · M`. -/
def lamOf (a_UV : ℝ) (M : ℕ) : ℝ := 1 / (a_UV * (M : ℝ))

theorem lamOf_pos {a_UV : ℝ} (ha : 0 < a_UV) {M : ℕ} (hM : 0 < M) : 0 < lamOf a_UV M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold lamOf
  positivity

/-- **I-STATE AND I-E1 FOR THE SPIN DATUM**, for any defect function `A` whose values at the
rungs are `1/80`: the lattice enters through that one constant. -/
theorem spin_interfaces (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (hbar : ∀ m : ℕ, A (β m) (rungN M m) = 1 / 80) :
    InterfaceIState A a_UV β M (spinDatum (lamOf a_UV M) (lamOf_pos ha hM))
        (fun _ => (spinDatum (lamOf a_UV M) (lamOf_pos ha hM)).ev)
        (fun x _ => reflVar (spinDatum (lamOf a_UV M) (lamOf_pos ha hM)) x) ∧
      InterfaceIE1 a_UV (spinDatum (lamOf a_UV M) (lamOf_pos ha hM))
        (fun _ => (spinDatum (lamOf a_UV M) (lamOf_pos ha hM)).ev)
        (fun x _ => reflVar (spinDatum (lamOf a_UV M) (lamOf_pos ha hM)) x) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hane : a_UV ≠ 0 := ha.ne'
  refine interfaces_of_cluster_bound A a_UV ha β M hM hbar
    (spinDatum (lamOf a_UV M) (lamOf_pos ha hM))
    (reflVar (spinDatum (lamOf a_UV M) (lamOf_pos ha hM))) (2 * lamOf a_UV M) ?_
    (fun x hx t ht => spinDatum_cluster _ _ x hx t ht)
    (fun x hx t ht s hs hst => spinDatum_continuity _ _ x hx t ht s hs hst)
  have h2 : 2 * lamOf a_UV M * (a_UV * (M : ℝ)) = 2 := by
    unfold lamOf
    field_simp
  rw [h2]
  exact exp_neg_two_le

/-! ### 12. The Schwinger and Wightman families of a datum whose smearing map is zero -/

/-- The family that is the constant at order zero and zero at every higher order.  With the
smearing map `0` it is the family of Schwinger distributions of any datum, and it passes every
Wightman clause of the witness. -/
def sch : ∀ n : ℕ, TemperedDistribution (ClayYangMillsDefs.SpacetimeN n) ℂ
  | 0 => TemperedDistribution.delta (0 : ClayYangMillsDefs.SpacetimeN 0)
  | (_ + 1) => 0

theorem sch_zero_apply (F : SchwartzMap (ClayYangMillsDefs.SpacetimeN 0) ℂ) :
    sch 0 F = F 0 := rfl

theorem sch_succ_apply (n : ℕ) (F : SchwartzMap (ClayYangMillsDefs.SpacetimeN (n + 1)) ℂ) :
    sch (n + 1) F = 0 := rfl

/-- The family is invariant under every map of the test functions that is a composition with a
map of the points. -/
theorem sch_comp (n : ℕ)
    (T : SchwartzMap (ClayYangMillsDefs.SpacetimeN n) ℂ →L[ℂ]
      SchwartzMap (ClayYangMillsDefs.SpacetimeN n) ℂ)
    (g : ClayYangMillsDefs.SpacetimeN n → ClayYangMillsDefs.SpacetimeN n)
    (hT : ∀ (F : SchwartzMap (ClayYangMillsDefs.SpacetimeN n) ℂ)
      (x : ClayYangMillsDefs.SpacetimeN n), T F x = F (g x))
    (F : SchwartzMap (ClayYangMillsDefs.SpacetimeN n) ℂ) : sch n (T F) = sch n F := by
  cases n with
  | zero =>
    rw [sch_zero_apply, sch_zero_apply, hT]
    exact congrArg F (Subsingleton.elim _ _)
  | succ k => rfl

/-! ### 13. The term -/

section Witness

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d)

/-- The datum of the witness at the spacing `a_UV` and the base `M_UV`. -/
abbrev wDatum (a_UV : ℝ) (ha : 0 < a_UV) (M_UV : ℕ) (hM : 0 < M_UV) : EuclideanDatum :=
  spinDatum (lamOf a_UV (2 * M_UV)) (lamOf_pos ha (Nat.mul_pos (by decide) hM))

/-- **THE TERM.**  For every group, every carrier, every base `M_UV > 0`, every spacing
`a_UV > 0` and every coupling sequence whose defects at the rungs are `1/80`: a term of
`BlockedContinuumLimitWitness`, built from the spin datum.  No field of it is a statement about
a gauge theory: the group and the carrier enter only through the hypothesis `hbar`. -/
def spinWitness (M_UV : ℕ) (hM : 0 < M_UV) (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ)
    (hbar : ∀ m : ℕ, LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β m)
      (rungN (2 * M_UV) m) = 1 / 80) :
    ClayYangMillsDefs.BlockedContinuumLimitWitness G C M_UV a_UV β where
  datum := wDatum a_UV ha M_UV hM
  evLat := fun _ => (wDatum a_UV ha M_UV hM).ev
  Ksup := fun x _ => reflVar (wDatum a_UV ha M_UV hM) x
  I_STATE := (spin_interfaces (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV ha β
    (2 * M_UV) (Nat.mul_pos (by decide) hM) hbar).1
  I_E1 := (spin_interfaces (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV ha β
    (2 * M_UV) (Nat.mul_pos (by decide) hM) hbar).2
  hPosVar := spinDatum_posVar _ _
  repScheme :=
    { l := Filter.atTop
      hl_neBot := Filter.atTop_neBot
      hl_atTop := le_rfl
      datum := W4Bridge.toTimeAxisDatum (wDatum a_UV ha M_UV hM)
      evLat := fun _ => (wDatum a_UV ha M_UV hM).ev
      Ksup := fun x _ => reflVar (wDatum a_UV ha M_UV hM) x
      state := ⟨(spin_interfaces (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV ha β
        (2 * M_UV) (Nat.mul_pos (by decide) hM) hbar).1.hcluster⟩
      e1Along :=
        ⟨(spin_interfaces (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV ha β
            (2 * M_UV) (Nat.mul_pos (by decide) hM) hbar).2.hK,
          (spin_interfaces (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV ha β
            (2 * M_UV) (Nat.mul_pos (by decide) hM) hbar).2.hlim,
          (spin_interfaces (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV ha β
            (2 * M_UV) (Nat.mul_pos (by decide) hM) hbar).2.hlim_shift⟩ }
  a_field := MvPolynomial.X ((0, 0) : Site)
  ha_field := Submodule.subset_span ⟨((0, 0) : Site), rfl⟩
  U4_lat := fun _ => -2
  M0 := 0
  c4 := 2
  hc4 := by norm_num
  hU4_ceil := fun _ _ => le_refl _
  hU4_lim := by
    rw [spinDatum_cumulant4]
    exact tendsto_const_nhds
  smearObs := 0
  hSmear_pos := fun _ _ => Subalgebra.zero_mem _
  hSmear_refl := fun _ => map_zero _
  hSmear_rot := fun _ _ => map_zero _
  schwingerLat := fun _ => sch
  schwinger := sch
  hSchwinger_zero := fun F => by
    rw [sch_zero_apply, (wDatum a_UV ha M_UV hM).ev_one]
    simp
  hSchwinger_lat_one := fun _ F => by
    rw [sch_succ_apply 0 F]
    simp
  hSchwinger_one := fun F => by
    rw [sch_succ_apply 0 F]
    simp
  hSchwinger_shift := fun n a F =>
    sch_comp n (ClayYangMillsDefs.schwartzShiftN n a) (fun x => x - fun _ => a)
      (fun _ _ => rfl) F
  hSchwinger_perm := fun n perm F =>
    sch_comp n (ClayYangMillsDefs.schwartzPermN n perm)
      (fun x => ClayYangMillsDefs.permEquivN n perm x) (fun _ _ => rfl) F
  C_rot := 0
  hSchwinger_lim := fun _ => tendsto_const_nhds
  hSchwinger_rot := fun n R F m => by
    rw [sch_comp n (ClayYangMillsDefs.schwartzO4N n R)
      (fun x => ClayYangMillsDefs.o4EquivN n R x) (fun _ _ => rfl) F, sub_self, norm_zero]
    simp [O4Restoration.symanzikAnisotropyBound]
  wightman := sch
  hWightman_zero := fun _ => rfl
  hWightman_one := fun _ => rfl
  hWightman_shift := fun n a F =>
    sch_comp n (ClayYangMillsDefs.schwartzShiftN n a) (fun x => x - fun _ => a)
      (fun _ _ => rfl) F
  hWightman_lorentz := fun n Λ F =>
    sch_comp n (ClayYangMillsDefs.schwartzLorentzN n Λ)
      (fun x => ClayYangMillsDefs.lorentzEquivN n Λ x) (fun _ _ => rfl) F
  hWightman_locality := fun n i hi F _ =>
    sch_comp n (ClayYangMillsDefs.schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩))
      (fun x => ClayYangMillsDefs.permEquivN n (Equiv.swap i ⟨i.1 + 1, hi⟩) x)
      (fun _ _ => rfl) F

/-- **THE STRUCTURE IS INHABITED BY A DATUM THAT IS NOT A GAUGE THEORY**, at every carrier and
along every sequence whose defects at the rungs are `1/80`. -/
theorem blockedWitness_nonempty (M_UV : ℕ) (hM : 0 < M_UV) (a_UV : ℝ) (ha : 0 < a_UV)
    (β : ℕ → ℝ)
    (hbar : ∀ m : ℕ, LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β m)
      (rungN (2 * M_UV) m) = 1 / 80) :
    Nonempty (ClayYangMillsDefs.BlockedContinuumLimitWitness G C M_UV a_UV β) :=
  ⟨spinWitness G C M_UV hM a_UV ha β hbar⟩

/-- **THE FIELD `blockedOfOrbit` OF THE BRIDGE IS A THEOREM**, for every group, every carrier,
every base and every spacing. -/
def blockedOfOrbit_of_spin (M_UV : ℕ) (hM : 0 < M_UV) (a_UV : ℝ) (ha : 0 < a_UV)
    (D : W4Bridge.DirectRung0Weld (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq))
    (hD : D.M = 2 * M_UV) :
    ClayYangMillsDefs.BlockedContinuumLimitWitness G C M_UV a_UV D.β :=
  spinWitness G C M_UV hM a_UV ha D.β (fun m => by
    have h := D.hbar m
    rw [hD] at h
    exact h)

/-- The datum of the term is the spin datum, its smearing map is zero, and its Schwinger and
Wightman distributions vanish at every order `≥ 1`. -/
theorem spinWitness_facts (M_UV : ℕ) (hM : 0 < M_UV) (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ)
    (hbar : ∀ m : ℕ, LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β m)
      (rungN (2 * M_UV) m) = 1 / 80) :
    (spinWitness G C M_UV hM a_UV ha β hbar).datum = wDatum a_UV ha M_UV hM ∧
    (spinWitness G C M_UV hM a_UV ha β hbar).smearObs = 0 ∧
    (∀ n : ℕ, (spinWitness G C M_UV hM a_UV ha β hbar).schwinger (n + 1) = 0) ∧
    (∀ n : ℕ, (spinWitness G C M_UV hM a_UV ha β hbar).wightman (n + 1) = 0) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end Witness

/-! ### 14. On SU(2): the bridge is its cold schedule -/

/-- **ON SU(2) THE BUNDLE IS INHABITED IFF A BAR-HITTING ORBIT OF EVEN BASE EXISTS.**  The blocked
field of the bundle is a theorem; what is left is the orbit. -/
theorem su2_bridge_iff_orbit :
    Nonempty (ClayYangMillsDefs.NonAbelian4DCrossoverAndBlockedBridge
        LatticeGaugeModel4D.SU2Group
        ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier) ↔
      ∃ M_UV : ℕ, 0 < M_UV ∧
        ∃ D : W4Bridge.DirectRung0Weld
          (LatticeGaugeModel4D.swapDefect4D LatticeGaugeModel4D.SU2Group
            ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq),
          D.M = 2 * M_UV := by
  rw [BlockedWitnessTransport.su2_bridge_iff]
  constructor
  · rintro ⟨M_UV, a_UV, hM, _, D, hD, _⟩
    exact ⟨M_UV, hM, D, hD⟩
  · rintro ⟨M_UV, hM, D, hD⟩
    exact ⟨M_UV, 1, hM, one_pos, D, hD,
      ⟨blockedOfOrbit_of_spin LatticeGaugeModel4D.SU2Group
        ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier M_UV hM 1 one_pos D hD⟩⟩

/-- **ON SU(2) THE BUNDLE IS INHABITED IFF A COLD SCHEDULE OF EVEN BASE WHOSE COUPLINGS TEND TO
    INFINITY EXISTS (§9.1 `T8`).** -/
theorem su2_bridge_iff_cold :
    Nonempty (ClayYangMillsDefs.NonAbelian4DCrossoverAndBlockedBridge
        LatticeGaugeModel4D.SU2Group
        ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier) ↔
      ∃ M_UV : ℕ, 0 < M_UV ∧
        ∃ c : ContinuumRungBridge4D.ColdUnbounded
          (LatticeGaugeModel4D.swapDefect4D LatticeGaugeModel4D.SU2Group
            ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq),
          c.M = 2 * M_UV := by
  rw [su2_bridge_iff_orbit]
  constructor
  · rintro ⟨M_UV, hM, hD⟩
    exact ⟨M_UV, hM, (BlockedWitnessTransport.su2_cold_iff_orbit (2 * M_UV)).mpr hD⟩
  · rintro ⟨M_UV, hM, hc⟩
    exact ⟨M_UV, hM, (BlockedWitnessTransport.su2_cold_iff_orbit (2 * M_UV)).mp hc⟩

/-! ### 15. The hypotheses of the term: the base, the spacing, and a closed term on SU(2) -/

section Hypotheses

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d)

omit [T2Space G] [SecondCountableTopology G] in
/-- At the side `0` the defect is `0` by definition, for every group. -/
theorem swapDefect4D_zero_side (β : ℝ) :
    LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β 0 = 0 := by
  unfold LatticeGaugeModel4D.swapDefect4D
  exact dite_eq_right (lt_irrefl 0)

/-- The base need not be assumed positive: at the base `0` no sequence has defects `1/80` at
the rungs. -/
theorem blockedWitness_nonempty_of_bar (M_UV : ℕ) (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ)
    (hbar : ∀ m : ℕ, LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β m)
      (rungN (2 * M_UV) m) = 1 / 80) :
    Nonempty (ClayYangMillsDefs.BlockedContinuumLimitWitness G C M_UV a_UV β) := by
  rcases Nat.eq_zero_or_pos M_UV with h0 | hpos
  · exfalso
    have h := hbar 0
    have hr : rungN (2 * M_UV) 0 = 0 := by
      rw [rungN_zero, h0]
    rw [hr, swapDefect4D_zero_side] at h
    norm_num at h
  · exact ⟨spinWitness G C M_UV hpos a_UV ha β hbar⟩

/-- **THE SPACING CANNOT BE `0`.**  At the spacing `0` every translation of I-STATE is the
identity, the cluster bound forces the reflected variance of every observable of positive time
to vanish at every rung, and the limit contradicts the positive time variance: the structure is
empty.  So `0 < a_UV` is not a convenience of the term above. -/
theorem blockedWitness_isEmpty_at_zero_spacing (M_UV : ℕ) (hM : 0 < M_UV) (β : ℕ → ℝ)
    (hbar : ∀ m : ℕ, LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β m)
      (rungN (2 * M_UV) m) = 1 / 80) :
    IsEmpty (ClayYangMillsDefs.BlockedContinuumLimitWitness G C M_UV 0 β) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨a₀, ha₀, hpos⟩ := W.hPosVar
  have hM2 : 0 < 2 * M_UV := Nat.mul_pos (by decide) hM
  have hzero : ∀ m : ℕ, W.evLat m (W.datum.refl a₀ * a₀) - (W.evLat m a₀) ^ 2 = 0 := by
    intro m
    have hNpos : (0 : ℝ) < (rungN (2 * M_UV) m : ℝ) := by
      exact_mod_cast rungN_pos hM2 m
    have hb : ∀ k : ℕ, |W.evLat m (W.datum.refl a₀ * a₀) - (W.evLat m a₀) ^ 2| ≤
        W.Ksup a₀ m * (17 / 20 : ℝ) ^ k := by
      intro k
      have h := W.I_STATE.hcluster a₀ ha₀ m (rungN (2 * M_UV) m * k) (le_of_eq (hbar m))
      rw [hbar m] at h
      have h0 : (0 : ℝ) / (13 : ℝ) ^ m * ((rungN (2 * M_UV) m * k : ℕ) : ℝ) = 0 := by
        rw [zero_div, zero_mul]
      rw [h0, W.datum.trans_zero] at h
      have hexp : (((rungN (2 * M_UV) m * k : ℕ) : ℝ)) / (rungN (2 * M_UV) m : ℝ) = (k : ℝ) := by
        rw [Nat.cast_mul]
        field_simp
      have h17 : (68 * (1 / 80 : ℝ)) = 17 / 20 := by norm_num
      rw [hexp, h17, Real.rpow_natCast] at h
      exact h
    have hlim : Filter.Tendsto (fun k : ℕ => W.Ksup a₀ m * (17 / 20 : ℝ) ^ k) Filter.atTop
        (nhds (W.Ksup a₀ m * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at hlim
    have hle : |W.evLat m (W.datum.refl a₀ * a₀) - (W.evLat m a₀) ^ 2| ≤ 0 :=
      ge_of_tendsto' hlim hb
    exact abs_nonpos_iff.mp hle
  have h1 := W.I_E1.hlim (W.datum.refl a₀ * a₀)
  have h2 := (W.I_E1.hlim a₀).pow 2
  have h3 := h1.sub h2
  have h4 : (fun m : ℕ => W.evLat m (W.datum.refl a₀ * a₀) - (W.evLat m a₀) ^ 2) =
      fun _ => (0 : ℝ) := funext hzero
  rw [h4] at h3
  have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
  linarith

end Hypotheses

/-- **A CLOSED TERM ON SU(2).**  The hypothesis on the defects is not empty: along the last cold
couplings of the rungs (`LastColdCoupling.lastCold_bar`) the defects are `1/80`, so for every
base and every spacing the structure has a term with no hypothesis left. -/
theorem su2_blockedWitness_closed (M_UV : ℕ) (hM : 0 < M_UV) (a_UV : ℝ) (ha : 0 < a_UV) :
    Nonempty (ClayYangMillsDefs.BlockedContinuumLimitWitness LatticeGaugeModel4D.SU2Group
      ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier M_UV a_UV
      (fun m : ℕ => LastColdCoupling.lastCold (rungN (2 * M_UV) m))) :=
  ⟨spinWitness LatticeGaugeModel4D.SU2Group
    ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier M_UV hM a_UV ha
    (fun m : ℕ => LastColdCoupling.lastCold (rungN (2 * M_UV) m))
    (fun m => LastColdCoupling.lastCold_bar (rungN_pos (Nat.mul_pos (by decide) hM) m))⟩

/-- The closed term at the base `1` and the spacing `1`. -/
theorem su2_blockedWitness_one_one :
    Nonempty (ClayYangMillsDefs.BlockedContinuumLimitWitness LatticeGaugeModel4D.SU2Group
      ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier 1 1
      (fun m : ℕ => LastColdCoupling.lastCold (rungN (2 * 1) m))) :=
  su2_blockedWitness_closed 1 one_pos 1 one_pos

/-! ### 16. The conclusions of the weld, with no lattice -/

/-- **THE CONCLUSIONS OF THE WELD ARE MET BY THE SPIN DATUM WITH NO LATTICE AT ALL.**  With the
constant symbol `A β N := 1/80` in place of a lattice defect, the tree's own gap transfer
(`massGap_of_cold_rungs`) gives the spin datum the mass gap `(13/80)/(M · a_UV)`; it has
positive time variance and it is not a generalised free field. -/
theorem spinDatum_weld_conclusions (a_UV : ℝ) (ha : 0 < a_UV) (M : ℕ) (hM : 0 < M) :
    (spinDatum (lamOf a_UV M) (lamOf_pos ha hM)).HasMassGap
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      LatticeGaugeModel4D.HasPositiveTimeVariance (spinDatum (lamOf a_UV M) (lamOf_pos ha hM)) ∧
      (spinDatum (lamOf a_UV M) (lamOf_pos ha hM)).NotGeneralizedFree := by
  have hI := spin_interfaces (fun _ _ => (1 / 80 : ℝ)) a_UV ha (fun _ => 0) M hM (fun _ => rfl)
  refine ⟨massGap_of_cold_rungs (fun _ _ => (1 / 80 : ℝ)) a_UV ha (fun _ _ => by norm_num)
    (fun _ => 0) M hM (fun _ => le_rfl) _ _ _ hI.1 hI.2, spinDatum_posVar _ _, ?_⟩
  refine LatticeGaugeModel4D.notGeneralizedFree_of_hasNegativeConnectedFourCumulant
    ⟨MvPolynomial.X ((0, 0) : Site), Submodule.subset_span ⟨((0, 0) : Site), rfl⟩, ?_⟩
  rw [spinDatum_cumulant4]
  norm_num

end

end Aperanton.SpinTelegraphWitness

#print axioms Aperanton.SpinTelegraphWitness.tel_insert_top
#print axioms Aperanton.SpinTelegraphWitness.rep_all
#print axioms Aperanton.SpinTelegraphWitness.ev_mul_self_nonneg
#print axioms Aperanton.SpinTelegraphWitness.twoPoint
#print axioms Aperanton.SpinTelegraphWitness.spinDatum
#print axioms Aperanton.SpinTelegraphWitness.spinDatum_cumulant4
#print axioms Aperanton.SpinTelegraphWitness.spinDatum_posVar
#print axioms Aperanton.SpinTelegraphWitness.spinDatum_twoPoint
#print axioms Aperanton.SpinTelegraphWitness.interfaces_of_cluster_bound
#print axioms Aperanton.SpinTelegraphWitness.spin_interfaces
#print axioms Aperanton.SpinTelegraphWitness.spinWitness
#print axioms Aperanton.SpinTelegraphWitness.blockedWitness_nonempty
#print axioms Aperanton.SpinTelegraphWitness.blockedOfOrbit_of_spin
#print axioms Aperanton.SpinTelegraphWitness.spinWitness_facts
#print axioms Aperanton.SpinTelegraphWitness.su2_bridge_iff_orbit
#print axioms Aperanton.SpinTelegraphWitness.su2_bridge_iff_cold
#print axioms Aperanton.SpinTelegraphWitness.blockedWitness_nonempty_of_bar
#print axioms Aperanton.SpinTelegraphWitness.blockedWitness_isEmpty_at_zero_spacing
#print axioms Aperanton.SpinTelegraphWitness.su2_blockedWitness_closed
#print axioms Aperanton.SpinTelegraphWitness.su2_blockedWitness_one_one
#print axioms Aperanton.SpinTelegraphWitness.spinDatum_weld_conclusions
