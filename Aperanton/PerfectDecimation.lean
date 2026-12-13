/-
  Aperanton/PerfectDecimation.lean -- APERANTON, THE PERFECT DECIMATION: THE COVER, THE EXACT
  DECIMATION OVER IT, THE ROW OF THE DECIMATED WEIGHT OF SU(2), AND THE COLD WINDOW TO 241/2000.

  I (the ledger §73(f), 2026-10-29).  THE COVER IN THE KERNEL.  A set L₁ of links of ℤ⁴ that is
  INDEPENDENT (no two of its links lie in one plaquette) and meets EVERY plaquette is the one
  decimation under which the fibre (the L₁ links given the rest) is an exact product measure,
  each integrated link having the one-link law of its six fixed staples.  The combinatorial fact
  is decided in the bare kernel: the period-2 cover found by exact-cover search
  (STDLIB/scripts/aperanton_perfect_cover.pl, record
  STDLIB/build/aperanton/perfect_cover.2026-10-29a.txt, 17 search nodes), one link per site of
  the 2⁴ torus, its direction d(s) read from the site's bits with the first coordinate as the
  pointer (direction 0 if x₂ = x₃ = x₄; else 1 if x₄ = x₁ and x₃ ≠ x₁; else 2 if x₂ = x₁ and
  x₄ ≠ x₁; else 3), meets each of the 96 plaquettes of the torus in EXACTLY ONE link
  (`perfect_cover`), is independent (`cover_independent`), has sixteen members (`cover_card`).
  Every theorem of Part I is `decide` over Fin 16 × Fin 4.

  II to IV (2026-11-21; staked on
  `DOCS/III-EXOTHEN-II-THE-ALPOGE-CLAIMS-OF-2026-11-20-READ-AGAINST-THE-FOUR-ROADS.md`, section
  31, before any Lean).  WHAT THE COVER BUYS, PROVED ON THE KERNEL'S OWN LATTICE.
    D    (Part II).  On a box with every side even, `IsCover e` (the direction of the link `e` is
         the cover's direction at the parity word of its site) singles out exactly one link of
         every plaquette (`cover_plaq`, `existsUnique_cover`); Wilson's action is a sum over the
         cover links of the energy of their stars (`plaqSum_eq_sum_cover`); the integral over all
         links is the integral over the kept links of the integral over the cover links
         (`integral_linkHaar_eq_iterated`); the decimated weight is a product over the cover
         links of one-link integrals (`decimatedWeight_eq_prod`); and
         `swapDefect4D_eq_decimated`: the swap defect is the swap combination of the integrals
         of the decimated weights.  `plaq_unique_of_two_links`: on a box with every side at
         least three, two distinct links lie in at most one plaquette.
    ROW  (Part III).  For three distinct links `a`, `x`, `y`, the logarithm of the one-link
         integral of the star of `a` is, as a function of the value of `x`, a constant plus a
         pairing with a matrix, up to `etaD t` for each common plaquette, and `pair_expansion`
         says how that matrix and that remainder move with `y`.  The counts: twelve
         (`sum_triPlaq_le`) and ninety (`sum_medPlaq_le`).  `su2_decimated_interdep`: on a box
         with every side even and at least three, at every coupling `t ≥ 0`, the decimated
         weight of SU(2) on the kept links has Dobrushin's interdependence matrix `decimC t`,
         whose rows sum to at most `alphaD t` (`decimC_row_le`).
    GATE (Part IV).  Sites a function does not read (`Measure.Free`, `Measure.CondFree`,
         `Measure.gibbs_mul_sweep`); the mean of a function that reads no cover link is its mean
         under the decimated weight (`gibbs_wilson_eq_gibbs_decimated`); the decimated row has
         range one along half the level of a box of time extent `2k + 2` (`rangeOne_decimC`);
         `decimated_cov_le`, `abs_plaquette_shift_le_decimated`,
         `abs_defectSlope_cons_le_decimated`, `swapDefect4D_le_decimated`; and
    CLOSING  `su2_cold_window_le_241`: there is a side `N₁` from which, at every side `N ≥ N₁`
         and every coupling `0 ≤ β ≤ 241/2000`,
         `swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1/80`.

  HOW THE NUMBER IS OBTAINED, AND WHAT IT REPLACES.  `241/2000` in the kernel's coupling is `0.241`
  where the plaquette term is normalised to `[-1, 1]`.  Until 2026-11-21 the row sum of the
  decimated weight had one home, the instrument `STDLIB/scripts/aperanton_decimation_rowsum.awk`
  (twelve direct neighbours at `(4β/(3π))·m(5β)`, ninety mediated at `β²/(3π) + β²|D(5β)|/2`, a
  crossing of one read near `β = 0.244`).  That reading is REPLACED BY A PROOF: the constants of
  the row are `cDir`, `cMed` of `Su2OneLinkSharpRow4D` (its Part 8), the row is
  `su2_decimated_interdep`, and the numerical statement is `alphaD_le`:
  `alphaD (241 / 2000) ≤ 9973 / 10000`.  The proved constants are the ones the proof gives; they
  are not asserted to equal the instrument's two entries, and no crossing point is claimed.  The
  window of the row of Wilson's weight itself (`Su2OneLinkSharpRow4D`, Part 7) ends at `π/48`,
  which is `0.1309` in the normalised units.

  The texts of II, III and IV were compiled outside the library on 2026-11-21
  (`exothen2/decim/DecimLat.lean`, `DecimRow.lean`, `DecimGate.lean`; commits `93b6f3038e`,
  `78c2ad2a38`, `87f38e671c`).  The proofs are those texts.  What differs is the hypotheses, each
  time a weakening that a linter of the build named:
    in Part A of IV the section no longer assumes `[Fintype S]`; six theorems ask `[Finite S]`,
      `gibbs_mul_sweep` keeps `[Fintype S]` (its statement holds a Gibbs mean), and
      `eq_of_free_of_agree` no longer asks `[DecidablePred A]`;
    twenty-nine theorems (nineteen of II, four of III, six of IV) carry an `omit [...] in` line:
      their statements and proofs never used the instances named there (for example
      `plaq_unique_of_two_links` needs no `[∀ μ, NeZero (N μ)]`, `merge_cover` no structure on the
      group at all).
  Eight lines longer than one hundred characters were wrapped (seven of I, one heading).

  WHAT THIS IS NOT (LAW 51).  A bounded window: `β ≤ 241/2000` is strong coupling.  It is not
  (UNB), and nothing here says anything of a coupling above the window.  The rung `0.305` has no
  proof.  The four-dimensional continuum gap is not proved.  No `sorry`, no added axiom, no
  `native_decide`.
-/
import Aperanton.Su2OneLinkSharpRow4D

set_option linter.style.header false
set_option autoImplicit false

/-! # I. The cover on the torus of side two (2026-10-29) -/

namespace Aperanton

/-- the i-th bit of a site of the 2⁴ torus (sites are Fin 16, bit i the coordinate x_{i+1}).
Named `siteBit` since 2026-11-18: `FluxCore` declares `Aperanton.bit`; the root imports both. -/
def siteBit (s : Fin 16) (i : Fin 4) : Fin 2 := ⟨(s.val / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- the neighbour of s one step in direction i (the torus has period 2, so forward = backward) -/
def flip (s : Fin 16) (i : Fin 4) : Fin 16 :=
  ⟨(s.val ^^^ (2 ^ i.val)) % 16, Nat.mod_lt _ (by decide)⟩

/-- THE COVER'S DIRECTION at a site: the rule read off the search's record -/
def coverDir (s : Fin 16) : Fin 4 :=
  let x1 := siteBit s 0; let x2 := siteBit s 1; let x3 := siteBit s 2; let x4 := siteBit s 3
  if x2 = x3 ∧ x3 = x4 then 0
  else if x4 = x1 ∧ x3 ≠ x1 then 1
  else if x2 = x1 ∧ x4 ≠ x1 then 2
  else 3

/-- membership in L₁: the link (s, k) is integrated iff k is the cover's direction at s -/
def inL1 (l : Fin 16 × Fin 4) : Bool := decide (coverDir l.1 = l.2)

/-- the four links of the (i, j)-plaquette at s: the two direction-i sides and the two
direction-j sides -/
def plaqLinks (s : Fin 16) (i j : Fin 4) : List (Fin 16 × Fin 4) :=
  [(s, i), (flip s j, i), (s, j), (flip s i, j)]

/-- how many of a plaquette's links are integrated -/
def coverCount (s : Fin 16) (i j : Fin 4) : Nat := (plaqLinks s i j).countP inL1

/-- THE PERFECT COVER: every plaquette of the 2⁴ torus meets L₁ in exactly one link -/
theorem perfect_cover : ∀ s : Fin 16, ∀ i j : Fin 4, i < j → coverCount s i j = 1 := by decide

/-- L₁ IS INDEPENDENT: two integrated links of one plaquette are the same link -/
theorem cover_independent : ∀ s : Fin 16, ∀ i j : Fin 4, i < j →
    ∀ l₁ ∈ plaqLinks s i j, ∀ l₂ ∈ plaqLinks s i j,
      inL1 l₁ = true → inL1 l₂ = true → l₁ = l₂ := by decide

/-- ONE LINK PER SITE: L₁ has sixteen members on the sixteen sites, density one quarter of the
sixty-four links -/
theorem cover_card :
    (Finset.univ.filter (fun l : Fin 16 × Fin 4 => inL1 l = true)).card = 16 := by decide

/-- every link of the torus lies in exactly six plaquettes (the incidence the row-sum count rests
on) -/
def linkPlaqCount (l : Fin 16 × Fin 4) : Nat :=
  (Finset.univ.filter
    (fun t : Fin 16 × Fin 4 × Fin 4 => t.2.1 < t.2.2 ∧ l ∈ plaqLinks t.1 t.2.1 t.2.2)).card

theorem link_in_six : ∀ l : Fin 16 × Fin 4, linkPlaqCount l = 6 := by decide

end Aperanton

/-! # II. The cover on a box with even sides, the exact decimation, and the geometry of two
links (2026-11-21) -/

namespace Aperanton.PerfectCoverDecimation4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D

/-! ## Part 1. The cover on the torus of side two, in the form the lattice uses -/

/-- Of the four links of a plaquette of the `2⁴` torus exactly one is a cover link. -/
theorem cover_exactly_one : ∀ s : Fin 16, ∀ i j : Fin 4, i < j →
    (coverDir s = i ∧ coverDir (flip s i) ≠ j ∧ coverDir (flip s j) ≠ i ∧ coverDir s ≠ j) ∨
    (coverDir s ≠ i ∧ coverDir (flip s i) = j ∧ coverDir (flip s j) ≠ i ∧ coverDir s ≠ j) ∨
    (coverDir s ≠ i ∧ coverDir (flip s i) ≠ j ∧ coverDir (flip s j) = i ∧ coverDir s ≠ j) ∨
    (coverDir s ≠ i ∧ coverDir (flip s i) ≠ j ∧ coverDir (flip s j) ≠ i ∧ coverDir s = j) := by
  decide

/-- A step in the direction `i` flips the bit `i` and no other. -/
theorem siteBit_flip : ∀ (s : Fin 16) (i j : Fin 4),
    siteBit (flip s i) j = if j = i then siteBit s j + 1 else siteBit s j := by
  decide

/-- A site of the `2⁴` torus is its four bits. -/
theorem eq_of_siteBit : ∀ s t : Fin 16, (∀ i : Fin 4, siteBit s i = siteBit t i) → s = t := by
  decide

theorem fin2_add_one_val : ∀ b : Fin 2, (b + 1).val = 1 - b.val := by decide

lemma siteBit_val (s : Fin 16) (i : Fin 4) : (siteBit s i).val = s.val / 2 ^ i.val % 2 := rfl

/-! ## Part 2. The parity word of a site of a box with even sides -/

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The parity word of a site: the site of the `2⁴` torus with the same parities. -/
def siteWord (x : Site4D N) : Fin 16 :=
  ⟨(x 0).val % 2 + 2 * ((x 1).val % 2) + 4 * ((x 2).val % 2) + 8 * ((x 3).val % 2), by omega⟩

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma siteWord_val (x : Site4D N) :
    (siteWord x).val =
      (x 0).val % 2 + 2 * ((x 1).val % 2) + 4 * ((x 2).val % 2) + 8 * ((x 3).val % 2) := rfl

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma siteBit_siteWord_zero (x : Site4D N) : (siteBit (siteWord x) 0).val = (x 0).val % 2 := by
  rw [siteBit_val, siteWord_val]
  have h : (2 : ℕ) ^ ((0 : Fin 4) : ℕ) = 1 := by decide
  rw [h]
  omega

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma siteBit_siteWord_one (x : Site4D N) : (siteBit (siteWord x) 1).val = (x 1).val % 2 := by
  rw [siteBit_val, siteWord_val]
  have h : (2 : ℕ) ^ ((1 : Fin 4) : ℕ) = 2 := by decide
  rw [h]
  omega

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma siteBit_siteWord_two (x : Site4D N) : (siteBit (siteWord x) 2).val = (x 2).val % 2 := by
  rw [siteBit_val, siteWord_val]
  have h : (2 : ℕ) ^ ((2 : Fin 4) : ℕ) = 4 := by decide
  rw [h]
  omega

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma siteBit_siteWord_three (x : Site4D N) :
    (siteBit (siteWord x) 3).val = (x 3).val % 2 := by
  rw [siteBit_val, siteWord_val]
  have h : (2 : ℕ) ^ ((3 : Fin 4) : ℕ) = 8 := by decide
  rw [h]
  omega

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma siteBit_siteWord (x : Site4D N) (i : Fin 4) :
    (siteBit (siteWord x) i).val = (x i).val % 2 := by
  fin_cases i
  · exact siteBit_siteWord_zero x
  · exact siteBit_siteWord_one x
  · exact siteBit_siteWord_two x
  · exact siteBit_siteWord_three x

/-- On an even circle a step changes the parity. -/
lemma val_shift_same {μ : Fin 4} (h2 : 2 ≤ N μ) (hE : Even (N μ)) (x : Site4D N) :
    ((shiftSite4D x μ) μ).val % 2 = 1 - (x μ).val % 2 := by
  have hs : (shiftSite4D x μ) μ = x μ + 1 := by
    unfold shiftSite4D
    rw [Function.update_self]
  rw [hs]
  obtain ⟨m, hm⟩ := hE
  rcases val_add_one_cases h2 (x μ) with h | ⟨h, h'⟩
  · rw [h]
    omega
  · rw [h]
    omega

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma val_shift_other {μ ν : Fin 4} (hne : ν ≠ μ) (x : Site4D N) :
    (shiftSite4D x μ) ν = x ν := by
  unfold shiftSite4D
  rw [Function.update_of_ne hne]

/-- **A step of the box is a step of the `2⁴` torus on the parity words.** -/
theorem siteWord_shift (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : Site4D N) (μ : Fin 4) :
    siteWord (shiftSite4D x μ) = flip (siteWord x) μ := by
  refine eq_of_siteBit _ _ fun j ↦ Fin.ext ?_
  rw [siteBit_siteWord, siteBit_flip]
  split_ifs with hj
  · subst hj
    rw [val_shift_same (h2 j) (hE j) x, fin2_add_one_val, siteBit_siteWord]
  · rw [val_shift_other hj, siteBit_siteWord]

/-! ## Part 3. The cover links of the box -/

/-- A cover link: its direction is the cover's direction at the parity word of its site. -/
def IsCover (e : Link4D N) : Prop := coverDir (siteWord e.1) = e.2

instance instDecidablePredIsCover : DecidablePred (IsCover (N := N)) := fun e ↦ by
  unfold IsCover
  infer_instance

/-- **THE COVER ON THE BOX.** On a box with every side even and at least two, exactly one of the
four links of a plaquette is a cover link. -/
theorem cover_plaq (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : Site4D N) {μ ν : Fin 4} (hμν : μ < ν) :
    (IsCover (x, μ) ∧ ¬ IsCover (shiftSite4D x μ, ν) ∧ ¬ IsCover (shiftSite4D x ν, μ) ∧
        ¬ IsCover (x, ν)) ∨
    (¬ IsCover (x, μ) ∧ IsCover (shiftSite4D x μ, ν) ∧ ¬ IsCover (shiftSite4D x ν, μ) ∧
        ¬ IsCover (x, ν)) ∨
    (¬ IsCover (x, μ) ∧ ¬ IsCover (shiftSite4D x μ, ν) ∧ IsCover (shiftSite4D x ν, μ) ∧
        ¬ IsCover (x, ν)) ∨
    (¬ IsCover (x, μ) ∧ ¬ IsCover (shiftSite4D x μ, ν) ∧ ¬ IsCover (shiftSite4D x ν, μ) ∧
        IsCover (x, ν)) := by
  have h := cover_exactly_one (siteWord x) μ ν hμν
  have e1 : IsCover (x, μ) ↔ coverDir (siteWord x) = μ := Iff.rfl
  have e2 : IsCover (shiftSite4D x μ, ν) ↔ coverDir (flip (siteWord x) μ) = ν := by
    change coverDir (siteWord (shiftSite4D x μ)) = ν ↔ _
    rw [siteWord_shift h2 hE x μ]
  have e3 : IsCover (shiftSite4D x ν, μ) ↔ coverDir (flip (siteWord x) ν) = μ := by
    change coverDir (siteWord (shiftSite4D x ν)) = μ ↔ _
    rw [siteWord_shift h2 hE x ν]
  have e4 : IsCover (x, ν) ↔ coverDir (siteWord x) = ν := Iff.rfl
  rw [e1, e2, e3, e4]
  exact h

/-- **EVERY PLAQUETTE HAS EXACTLY ONE COVER LINK.** -/
theorem existsUnique_cover (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (p : Plaquette4D N) : ∃! e : Link4D N, e ∈ plaqBoundary p ∧ IsCover e := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  have hmem : ∀ e : Link4D N, e ∈ plaqBoundary (N := N) (x, ⟨(μ, ν), hμν⟩) ↔
      e = (x, μ) ∨ e = (shiftSite4D x μ, ν) ∨ e = (shiftSite4D x ν, μ) ∨ e = (x, ν) := by
    intro e
    unfold plaqBoundary
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases cover_plaq h2 hE x hμν with ⟨c1, n2, n3, n4⟩ | ⟨n1, c2, n3, n4⟩ | ⟨n1, n2, c3, n4⟩ |
    ⟨n1, n2, n3, c4⟩
  · refine ⟨(x, μ), ⟨(hmem _).mpr (Or.inl rfl), c1⟩, fun e he ↦ ?_⟩
    rcases (hmem e).mp he.1 with h | h | h | h
    · exact h
    · exact (n2 (h ▸ he.2)).elim
    · exact (n3 (h ▸ he.2)).elim
    · exact (n4 (h ▸ he.2)).elim
  · refine ⟨(shiftSite4D x μ, ν), ⟨(hmem _).mpr (Or.inr (Or.inl rfl)), c2⟩, fun e he ↦ ?_⟩
    rcases (hmem e).mp he.1 with h | h | h | h
    · exact (n1 (h ▸ he.2)).elim
    · exact h
    · exact (n3 (h ▸ he.2)).elim
    · exact (n4 (h ▸ he.2)).elim
  · refine ⟨(shiftSite4D x ν, μ), ⟨(hmem _).mpr (Or.inr (Or.inr (Or.inl rfl))), c3⟩,
      fun e he ↦ ?_⟩
    rcases (hmem e).mp he.1 with h | h | h | h
    · exact (n1 (h ▸ he.2)).elim
    · exact (n2 (h ▸ he.2)).elim
    · exact h
    · exact (n4 (h ▸ he.2)).elim
  · refine ⟨(x, ν), ⟨(hmem _).mpr (Or.inr (Or.inr (Or.inr rfl))), c4⟩, fun e he ↦ ?_⟩
    rcases (hmem e).mp he.1 with h | h | h | h
    · exact (n1 (h ▸ he.2)).elim
    · exact (n2 (h ▸ he.2)).elim
    · exact (n3 (h ▸ he.2)).elim
    · exact h

/-! ## Part 4. Wilson's action, plaquette by plaquette, over the cover links -/

section Action

variable {G : Type*} [Group G]

/-- A plaquette that holds the cover link `a` holds no other cover link. -/
lemma not_mem_plaqBoundary_of_cover (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {a a' : Link4D N} (ha : IsCover a) (ha' : IsCover a') (hne : a ≠ a') {p : Plaquette4D N}
    (hp : a ∈ plaqBoundary p) : a' ∉ plaqBoundary p := by
  intro hp'
  obtain ⟨e, -, huniq⟩ := existsUnique_cover h2 hE p
  exact hne ((huniq a ⟨hp, ha⟩).trans (huniq a' ⟨hp', ha'⟩).symm)

/-- **EVERY PLAQUETTE IS COUNTED ONCE IN THE STARS OF THE COVER LINKS.** Wilson's action is the
sum, over the cover links, of the plaquette terms of the six plaquettes of the link. -/
theorem plaqSum_eq_sum_cover (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (s : G → ℝ) (U : Link4D N → G) :
    Klitys.plaqSum s U = ∑ a ∈ Finset.univ.filter (fun a : Link4D N ↦ IsCover a),
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p),
        s (plaquetteHolonomy4D U p) := by
  have hone : ∀ p : Plaquette4D N,
      ∑ a ∈ Finset.univ.filter (fun a : Link4D N ↦ IsCover a),
        (if a ∈ plaqBoundary p then s (plaquetteHolonomy4D U p) else 0) =
      s (plaquetteHolonomy4D U p) := by
    intro p
    obtain ⟨e, ⟨hep, hec⟩, huniq⟩ := existsUnique_cover h2 hE p
    rw [Finset.sum_eq_single e]
    · simp only [hep, ↓reduceIte]
    · intro b hb hbe
      have hbc := (Finset.mem_filter.mp hb).2
      have hnot : b ∉ plaqBoundary p := fun hbp ↦ hbe (huniq b ⟨hbp, hbc⟩)
      simp only [hnot, ↓reduceIte]
    · intro he
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hec⟩) he
  unfold Klitys.plaqSum
  calc ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)
      = ∑ p : Plaquette4D N, ∑ a ∈ Finset.univ.filter (fun a : Link4D N ↦ IsCover a),
          (if a ∈ plaqBoundary p then s (plaquetteHolonomy4D U p) else 0) :=
        Finset.sum_congr rfl fun p _ ↦ (hone p).symm
    _ = ∑ a ∈ Finset.univ.filter (fun a : Link4D N ↦ IsCover a), ∑ p : Plaquette4D N,
          (if a ∈ plaqBoundary p then s (plaquetteHolonomy4D U p) else 0) := Finset.sum_comm
    _ = ∑ a ∈ Finset.univ.filter (fun a : Link4D N ↦ IsCover a),
          ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p),
            s (plaquetteHolonomy4D U p) :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.sum_filter _ _).symm

/-- The star of a cover link does not feel the value of another cover link. -/
lemma star_update_of_cover (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (s : G → ℝ) {a a' : Link4D N} (ha : IsCover a) (ha' : IsCover a') (hne : a ≠ a')
    (U : Link4D N → G) (g : G) :
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p),
        s (plaquetteHolonomy4D (Function.update U a' g) p) =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p),
        s (plaquetteHolonomy4D U p) := by
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [plaquetteHolonomy4D_update_of_not_mem U
    (not_mem_plaqBoundary_of_cover h2 hE ha ha' hne (Finset.mem_filter.mp hp).2) g]

end Action

#print axioms plaqSum_eq_sum_cover
#print axioms star_update_of_cover

/-! ## Part 5. The cover links integrated out: the decimated weight -/

section Decimated

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The cover links, as a type. -/
abbrev CoverLink (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Type := {e : Link4D N // IsCover e}

/-- The kept links, as a type. -/
abbrev KeptLink (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Type := {e : Link4D N // ¬ IsCover e}

/-- A configuration, from its cover links and its kept links. -/
def merge (u₁ : CoverLink N → G) (u₀ : KeptLink N → G) : Link4D N → G :=
  fun e ↦ if h : IsCover e then u₁ ⟨e, h⟩ else u₀ ⟨e, h⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma merge_cover (u₁ : CoverLink N → G) (u₀ : KeptLink N → G) {e : Link4D N}
    (h : IsCover e) : merge u₁ u₀ e = u₁ ⟨e, h⟩ := by
  unfold merge
  simp only [h, ↓reduceDIte]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma merge_kept (u₁ : CoverLink N → G) (u₀ : KeptLink N → G) {e : Link4D N}
    (h : ¬ IsCover e) : merge u₁ u₀ e = u₀ ⟨e, h⟩ := by
  unfold merge
  simp only [h, ↓reduceDIte]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_merge :
    Continuous fun z : (CoverLink N → G) × (KeptLink N → G) ↦ merge z.1 z.2 := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : IsCover e
  · have hfun : (fun z : (CoverLink N → G) × (KeptLink N → G) ↦ merge z.1 z.2 e) =
        fun z ↦ z.1 ⟨e, h⟩ := funext fun z ↦ merge_cover z.1 z.2 h
    rw [hfun]
    exact (continuous_apply (⟨e, h⟩ : CoverLink N)).comp continuous_fst
  · have hfun : (fun z : (CoverLink N → G) × (KeptLink N → G) ↦ merge z.1 z.2 e) =
        fun z ↦ z.2 ⟨e, h⟩ := funext fun z ↦ merge_kept z.1 z.2 h
    rw [hfun]
    exact (continuous_apply (⟨e, h⟩ : KeptLink N)).comp continuous_snd

omit [T2Space G] in
/-- **THE INTEGRAL OVER ALL LINKS, AS AN ITERATED INTEGRAL: the cover links first.** -/
theorem integral_linkHaar_eq_iterated {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(linkHaar4D G N) =
      ∫ u₀ : KeptLink N → G, (∫ u₁ : CoverLink N → G, F (merge u₁ u₀)
        ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G))
        ∂(Measure.pi fun _ : KeptLink N ↦ probHaar G) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G)
    (fun e : Link4D N ↦ IsCover e)
  have hback : ∀ U : Link4D N → G,
      merge (fun a : CoverLink N ↦ U a.1) (fun k : KeptLink N ↦ U k.1) = U := fun U ↦ by
    funext e
    by_cases h : IsCover e
    · exact merge_cover _ _ h
    · exact merge_kept _ _ h
  have h1 := hmp.integral_comp'
    (fun z : (CoverLink N → G) × (KeptLink N → G) ↦ F (merge z.1 z.2))
  have h2 : ∫ U : Link4D N → G, F U ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) =
      ∫ z : (CoverLink N → G) × (KeptLink N → G), F (merge z.1 z.2)
        ∂((Measure.pi fun _ : CoverLink N ↦ probHaar G).prod
          (Measure.pi fun _ : KeptLink N ↦ probHaar G)) := by
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    exact congrArg F (hback U).symm
  have hcont : Continuous fun z : (CoverLink N → G) × (KeptLink N → G) ↦ F (merge z.1 z.2) :=
    hF.comp continuous_merge
  have hint : Integrable (fun z : (CoverLink N → G) × (KeptLink N → G) ↦ F (merge z.1 z.2))
      ((Measure.pi fun _ : CoverLink N ↦ probHaar G).prod
        (Measure.pi fun _ : KeptLink N ↦ probHaar G)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact h2.trans (integral_prod_symm _ hint)

/-- **THE DECIMATED WEIGHT.** Wilson's weight with the cover links integrated out, as a function
of the kept links. -/
noncomputable def decimatedWeight (s : G → ℝ) (t : ℝ) (u₀ : KeptLink N → G) : ℝ :=
  ∫ u₁ : CoverLink N → G, wilsonBoltzmann4D s t (merge u₁ u₀)
    ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G)

omit [T2Space G] in
/-- **THE PARTITION FUNCTION IS THE INTEGRAL OF THE DECIMATED WEIGHT.** -/
theorem wilsonPartition4D_eq_integral_decimated {s : G → ℝ} (hs : Continuous s) (t : ℝ) :
    wilsonPartition4D G s t N =
      ∫ u₀, decimatedWeight s t u₀ ∂(Measure.pi fun _ : KeptLink N ↦ probHaar G) :=
  integral_linkHaar_eq_iterated (continuous_wilsonBoltzmann4D G hs t)

omit [∀ (μ : Fin 4), NeZero (N μ)] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A plaquette reads its four links and no other. -/
lemma plaquetteHolonomy4D_congr {U U' : Link4D N → G} {p : Plaquette4D N}
    (h : ∀ e ∈ plaqBoundary p, U e = U' e) :
    plaquetteHolonomy4D U p = plaquetteHolonomy4D U' p := by
  have hm : ∀ e : Link4D N, e ∈ plaqBoundary p ↔
      e = (p.1, p.2.1.1) ∨ e = (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
        e = (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ e = (p.1, p.2.1.2) := by
    intro e
    unfold plaqBoundary
    simp only [Finset.mem_insert, Finset.mem_singleton]
  simp only [plaquetteHolonomy4D]
  rw [h _ ((hm _).mpr (Or.inl rfl)), h _ ((hm _).mpr (Or.inr (Or.inl rfl))),
    h _ ((hm _).mpr (Or.inr (Or.inr (Or.inl rfl)))),
    h _ ((hm _).mpr (Or.inr (Or.inr (Or.inr rfl))))]

/-- The plaquette terms of the star of a cover link, as a function of the kept links and of the
value of the cover link. -/
def starEnergy (s : G → ℝ) (a : CoverLink N) (u₀ : KeptLink N → G) (g : G) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p),
    s (plaquetteHolonomy4D (Function.update (merge (fun _ ↦ 1) u₀) a.1 g) p)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The star of a cover link reads the kept links and that cover link alone. -/
lemma star_merge_eq (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) (s : G → ℝ)
    (a : CoverLink N) (u₁ : CoverLink N → G) (u₀ : KeptLink N → G) :
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p),
        s (plaquetteHolonomy4D (merge u₁ u₀) p) = starEnergy s a u₀ (u₁ a) := by
  unfold starEnergy
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hap := (Finset.mem_filter.mp hp).2
  refine congrArg s (plaquetteHolonomy4D_congr fun e he ↦ ?_)
  by_cases hea : e = a.1
  · rw [hea, Function.update_self, merge_cover _ _ a.2]
  · have hnc : ¬ IsCover e := fun hc ↦
      not_mem_plaqBoundary_of_cover h2 hE a.2 hc (Ne.symm hea) hap he
    rw [Function.update_of_ne hea, merge_kept _ _ hnc, merge_kept _ _ hnc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **WILSON'S WEIGHT IS A PRODUCT OVER THE COVER LINKS.** On a box with every side even, at
fixed kept links, the weight is a product of one factor for each cover link, and the factor of a
cover link reads that link alone. -/
theorem wilsonBoltzmann4D_merge (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (s : G → ℝ) (t : ℝ) (u₁ : CoverLink N → G) (u₀ : KeptLink N → G) :
    wilsonBoltzmann4D s t (merge u₁ u₀) =
      ∏ a : CoverLink N, Real.exp (t * starEnergy s a u₀ (u₁ a)) := by
  have hsub : ∏ a ∈ Finset.univ.filter (fun a : Link4D N ↦ IsCover a),
        Real.exp (t * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p),
          s (plaquetteHolonomy4D (merge u₁ u₀) p)) =
      ∏ a : CoverLink N,
        Real.exp (t * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p),
          s (plaquetteHolonomy4D (merge u₁ u₀) p)) :=
    Finset.prod_subtype (Finset.univ.filter (fun a : Link4D N ↦ IsCover a))
      (fun x ↦ by simp)
      (fun a : Link4D N ↦ Real.exp (t * ∑ p ∈ Finset.univ.filter
        (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p),
        s (plaquetteHolonomy4D (merge u₁ u₀) p)))
  rw [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, plaqSum_eq_sum_cover h2 hE, Finset.mul_sum,
    Real.exp_sum, hsub]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have key : Real.exp (t * ∑ p ∈ Finset.univ.filter
        (fun p : Plaquette4D N ↦ a.1 ∈ plaqBoundary p),
        s (plaquetteHolonomy4D (merge u₁ u₀) p)) =
      Real.exp (t * starEnergy s a u₀ (u₁ a)) := by
    rw [star_merge_eq h2 hE s a u₁ u₀]
  exact key

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE DECIMATED WEIGHT IS A PRODUCT OF ONE-LINK INTEGRALS**, one for each cover link: at
fixed kept links the cover links are independent. -/
theorem decimatedWeight_eq_prod (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (s : G → ℝ) (t : ℝ) (u₀ : KeptLink N → G) :
    decimatedWeight s t u₀ =
      ∏ a : CoverLink N, ∫ g, Real.exp (t * starEnergy s a u₀ g) ∂(probHaar G) := by
  unfold decimatedWeight
  have hfun : (fun u₁ : CoverLink N → G ↦ wilsonBoltzmann4D s t (merge u₁ u₀)) =
      fun u₁ ↦ ∏ a : CoverLink N, Real.exp (t * starEnergy s a u₀ (u₁ a)) :=
    funext fun u₁ ↦ wilsonBoltzmann4D_merge h2 hE s t u₁ u₀
  rw [hfun]
  exact integral_fintype_prod_eq_prod
    (fun (a : CoverLink N) (g : G) ↦ Real.exp (t * starEnergy s a u₀ g))

end Decimated

/-! ## Part 6. The swap defect through the decimated weights -/

section Defect

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **THE EXACT DECIMATION OF THE SWAP DEFECT.** At every coupling `β ≥ 0` and every side, the
swap defect is the defect of the two decimated weights: no error term. -/
theorem swapDefect4D_eq_decimated {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] :
    swapDefect4D G s β L =
      2 * Real.log (∫ u₀, decimatedWeight s β u₀
          ∂(Measure.pi fun _ : KeptLink (boxHalf4D L) ↦ probHaar G)) -
        Real.log (∫ u₀, decimatedWeight s β u₀
          ∂(Measure.pi fun _ : KeptLink (boxFull4D L) ↦ probHaar G)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold swapDefect4D
  simp only [hL, ↓reduceDIte, max_eq_left hβ]
  rw [wilsonPartition4D_eq_integral_decimated hs β, wilsonPartition4D_eq_integral_decimated hs β]

end Defect

/-! ## Part 7. Two distinct links lie in at most one plaquette -/

section Geometry

open Aperanton.Ekpyrosis (shiftSite4D_self shiftSite4D_of_ne)

omit [∀ (μ : Fin 4), NeZero (N μ)] in
/-- The links of a plaquette, in coordinates: a link `(z, d)` of the plaquette `(x; μ < ν)` has
its direction in the plane, and its site agrees with `x` off the other direction `o` of the
plane, where it is `x o` or `x o + 1`. -/
lemma mem_plaqBoundary_coords {x z : Site4D N} {μ ν d : Fin 4} {hμν : μ < ν}
    (h : ((z, d) : Link4D N) ∈ plaqBoundary (N := N) (x, ⟨(μ, ν), hμν⟩)) :
    ∃ o : Fin 4, o ≠ d ∧ ((μ = d ∧ ν = o) ∨ (μ = o ∧ ν = d)) ∧
      (∀ j : Fin 4, j ≠ o → z j = x j) ∧ (z o = x o ∨ z o = x o + 1) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  unfold plaqBoundary at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩ | ⟨hz, hd⟩
  · refine ⟨ν, ?_, Or.inl ⟨hd.symm, rfl⟩, fun j _ ↦ by rw [hz], Or.inl (by rw [hz])⟩
    rw [hd]
    exact hne.symm
  · refine ⟨μ, ?_, Or.inr ⟨rfl, hd.symm⟩, fun j hj ↦ ?_, Or.inr ?_⟩
    · rw [hd]
      exact hne
    · rw [hz, shiftSite4D_of_ne x hj]
    · rw [hz, shiftSite4D_self]
  · refine ⟨ν, ?_, Or.inl ⟨hd.symm, rfl⟩, fun j hj ↦ ?_, Or.inr ?_⟩
    · rw [hd]
      exact hne.symm
    · rw [hz, shiftSite4D_of_ne x hj]
    · rw [hz, shiftSite4D_self]
  · refine ⟨μ, ?_, Or.inr ⟨rfl, hd.symm⟩, fun j _ ↦ by rw [hz], Or.inl (by rw [hz])⟩
    rw [hd]
    exact hne

private lemma dir_same {μ ν d o₁ o₂ : Fin 4} (hμν : μ < ν)
    (h1 : (μ = d ∧ ν = o₁) ∨ (μ = o₁ ∧ ν = d)) (h2 : (μ = d ∧ ν = o₂) ∨ (μ = o₂ ∧ ν = d)) :
    o₂ = o₁ := by
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact b'.symm.trans b
  · exact absurd (a.trans b'.symm) (ne_of_lt hμν)
  · exact absurd (a'.trans b.symm) (ne_of_lt hμν)
  · exact a'.symm.trans a

private lemma dir_other {μ ν d d' o₁ o₂ : Fin 4} (hdd : d ≠ d')
    (h1 : (μ = d ∧ ν = o₁) ∨ (μ = o₁ ∧ ν = d)) (h2 : (μ = d' ∧ ν = o₂) ∨ (μ = o₂ ∧ ν = d')) :
    o₁ = d' := by
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact absurd (a.symm.trans a') hdd
  · exact b.symm.trans b'
  · exact a.symm.trans a'
  · exact absurd (b.symm.trans b') hdd

private lemma plane_eq {μ ν μ' ν' d o : Fin 4} (hμν : μ < ν) (hμν' : μ' < ν')
    (h1 : (μ = d ∧ ν = o) ∨ (μ = o ∧ ν = d)) (h3 : (μ' = d ∧ ν' = o) ∨ (μ' = o ∧ ν' = d)) :
    μ = μ' ∧ ν = ν' := by
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h3 with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact ⟨a.trans a'.symm, b.trans b'.symm⟩
  · rw [a, b] at hμν
    rw [a', b'] at hμν'
    exact absurd hμν (lt_asymm hμν')
  · rw [a, b] at hμν
    rw [a', b'] at hμν'
    exact absurd hμν (lt_asymm hμν')
  · exact ⟨a.trans a'.symm, b.trans b'.symm⟩

lemma zmod_two_ne_zero {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  have hdvd := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- In a commutative ring where `2` is not zero: two distinct points that both lie in
`{a, a + 1}` and in `{b, b + 1}` force `a = b`. -/
private lemma two_point {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    {a b s s' : R} (hs : s = a ∨ s = a + 1) (hs' : s' = a ∨ s' = a + 1)
    (ht : s = b ∨ s = b + 1) (ht' : s' = b ∨ s' = b + 1) (hne : s ≠ s') : a = b := by
  rcases hs with hs | hs <;> rcases hs' with hs' | hs'
  · exact absurd (hs.trans hs'.symm) hne
  · rcases ht with ht | ht
    · exact hs.symm.trans ht
    · rcases ht' with ht' | ht'
      · exact absurd (by linear_combination hs - hs' - ht + ht') h2
      · exact absurd (ht.trans ht'.symm) hne
  · rcases ht' with ht' | ht'
    · exact hs'.symm.trans ht'
    · rcases ht with ht | ht
      · exact absurd (by linear_combination -hs + ht + hs' - ht') h2
      · exact absurd (ht.trans ht'.symm) hne
  · exact absurd (hs.trans hs'.symm) hne

omit [∀ (μ : Fin 4), NeZero (N μ)] in
/-- **TWO DISTINCT LINKS LIE IN AT MOST ONE PLAQUETTE**, on a box with every side at least
three. -/
theorem plaq_unique_of_two_links (h3 : ∀ μ : Fin 4, 3 ≤ N μ) {e e' : Link4D N} (hne : e ≠ e')
    {p q : Plaquette4D N} (hp : e ∈ plaqBoundary p) (hp' : e' ∈ plaqBoundary p)
    (hq : e ∈ plaqBoundary q) (hq' : e' ∈ plaqBoundary q) : p = q := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  obtain ⟨y, ⟨⟨μ', ν'⟩, hμν'⟩⟩ := q
  obtain ⟨z, d⟩ := e
  obtain ⟨z', d'⟩ := e'
  obtain ⟨o₁, ho₁, hpl₁, hc₁, hv₁⟩ := mem_plaqBoundary_coords hp
  obtain ⟨o₂, -, hpl₂, hc₂, hv₂⟩ := mem_plaqBoundary_coords hp'
  obtain ⟨o₃, -, hpl₃, hc₃, hv₃⟩ := mem_plaqBoundary_coords hq
  obtain ⟨o₄, -, hpl₄, hc₄, hv₄⟩ := mem_plaqBoundary_coords hq'
  have hμν0 : μ < ν := hμν
  have hμν0' : μ' < ν' := hμν'
  by_cases hdd : d = d'
  · -- the two links have the same direction: their sites differ, in one coordinate
    subst hdd
    have hzz : z ≠ z' := fun h ↦ hne (by rw [h])
    have h21 : o₂ = o₁ := dir_same hμν0 hpl₁ hpl₂
    have h43 : o₄ = o₃ := dir_same hμν0' hpl₃ hpl₄
    subst h21
    subst h43
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ z' j := by
      by_contra hcon
      exact hzz (funext fun j ↦ by_contra fun hj ↦ hcon ⟨j, hj⟩)
    have hj1 : j = o₂ := by
      by_contra hjn
      exact hj ((hc₁ j hjn).trans (hc₂ j hjn).symm)
    have hj3 : j = o₄ := by
      by_contra hjn
      exact hj ((hc₃ j hjn).trans (hc₄ j hjn).symm)
    have hoo : o₂ = o₄ := hj1.symm.trans hj3
    subst hoo
    subst hj1
    obtain ⟨hm, hn⟩ := plane_eq hμν0 hμν0' hpl₁ hpl₃
    subst hm
    subst hn
    have hxy : x = y := by
      funext i
      by_cases hi : i = j
      · subst hi
        exact two_point (zmod_two_ne_zero (h3 i)) hv₁ hv₂ hv₃ hv₄ hj
      · exact (hc₁ i hi).symm.trans (hc₃ i hi)
    subst hxy
    rfl
  · -- the two links have different directions: the other direction of each is the other link's
    have h1 : o₁ = d' := dir_other hdd hpl₁ hpl₂
    have h3' : o₃ = d' := dir_other hdd hpl₃ hpl₄
    have h2 : o₂ = d := dir_other (Ne.symm hdd) hpl₂ hpl₁
    have h4 : o₄ = d := dir_other (Ne.symm hdd) hpl₄ hpl₃
    subst h1
    subst h2
    rw [h3'] at hpl₃ hc₃
    rw [h4] at hc₄
    obtain ⟨hm, hn⟩ := plane_eq hμν0 hμν0' hpl₁ hpl₃
    subst hm
    subst hn
    have hxy : x = y := by
      funext i
      by_cases hi : i = o₁
      · subst hi
        exact (hc₂ i ho₁).symm.trans (hc₄ i ho₁)
      · exact (hc₁ i hi).symm.trans (hc₃ i hi)
    subst hxy
    rfl

end Geometry

#print axioms plaq_unique_of_two_links

#print axioms integral_linkHaar_eq_iterated
#print axioms wilsonBoltzmann4D_merge
#print axioms decimatedWeight_eq_prod
#print axioms swapDefect4D_eq_decimated

#print axioms existsUnique_cover

end Aperanton.PerfectCoverDecimation4D

/-! # III. The row of the decimated weight of SU(2) on the kept links (2026-11-21) -/

open MeasureTheory

namespace Aperanton.PerfectCoverDecimation4D

open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D

local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 8. The star of a link, split at a second link -/

section StarSplit

variable {G : Type*} [Group G]

/-- A link that shares no plaquette with `a` does not enter the staple energy of `a`. -/
lemma stapleEnergy_update_of_no_common (s : G → ℝ) (ω : Link4D N → G) {a e : Link4D N}
    (hno : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → e ∉ plaqBoundary p) (x h : G) :
    stapleEnergy s (Function.update ω e x) a h = stapleEnergy s ω a h := by
  unfold stapleEnergy
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hap := (Finset.mem_filter.mp hp).2
  have hep := hno p hap
  have hne : e ≠ a := fun h' ↦ hep (by rw [h']; exact hap)
  rw [Function.update_comm hne, plaquetteHolonomy4D_update_of_not_mem _ hep]

/-- The plaquette terms of the star of `a` other than that of the plaquette `p₀`. -/
def restEnergy (s : G → ℝ) (ω : Link4D N → G) (a : Link4D N) (p₀ : Plaquette4D N) (h : G) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀),
    s (plaquetteHolonomy4D (Function.update ω a h) p)

lemma stapleEnergy_eq_rest_add (s : G → ℝ) (ω : Link4D N → G) {a : Link4D N}
    {p₀ : Plaquette4D N} (hp₀ : a ∈ plaqBoundary p₀) (h : G) :
    stapleEnergy s ω a h =
      restEnergy s ω a p₀ h + s (plaquetteHolonomy4D (Function.update ω a h) p₀) := by
  unfold stapleEnergy restEnergy
  have hmem : p₀ ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩
  have hset : Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀) =
      (Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p)).erase p₀ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  rw [hset, Finset.sum_erase_add _ _ hmem]

/-- A link `x` whose only plaquette with `a` is `p₀` does not enter the rest. -/
lemma restEnergy_update_of_unique (s : G → ℝ) (ω : Link4D N → G) {a x : Link4D N}
    {p₀ : Plaquette4D N}
    (hu : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → x ∈ plaqBoundary p → p = p₀)
    (hxa : x ≠ a) (g h : G) :
    restEnergy s (Function.update ω x g) a p₀ h = restEnergy s ω a p₀ h := by
  unfold restEnergy
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hap, hpp⟩ := (Finset.mem_filter.mp hp).2
  have hxp : x ∉ plaqBoundary p := fun hx ↦ hpp (hu p hap hx)
  rw [Function.update_comm hxa, plaquetteHolonomy4D_update_of_not_mem _ hxp]

end StarSplit

/-! ## Part 9. SU(2): the rest of a star as a pairing, and the staple of a plaquette in two of
its links -/

section StarSU2

lemma chi_one : χ (1 : SU2Group) = 2 := by
  rw [chi_eq, su2FundRep.ρ_one]
  simp

/-- A matrix of the shape is determined by its pairing. -/
lemma pr_injective {A A' : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (hA' : QShape A')
    (h : ∀ g : SU2Group, pr A g = pr A' g) : A = A' := by
  obtain ⟨r, u, -, -, hDu⟩ := exists_polar (qShape_sub hA hA')
  have h0 : pr (A - A') u⁻¹ = 0 := by
    rw [pr_sub, h u⁻¹, sub_self]
  rw [hDu, pr_smul, pr_rho, mul_inv_cancel, chi_one] at h0
  have hr : r = 0 := by linarith
  have hz : A - A' = 0 := by
    rw [hDu, hr, Complex.ofReal_zero, zero_smul]
  exact sub_eq_zero.mp hz

/-- The triangle inequality of the norm of the first column, for a finite sum. -/
lemma sqrt_qn_sum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Real.sqrt (qn (∑ i ∈ s, M i)) ≤ ∑ i ∈ s, Real.sqrt (qn (M i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : qn (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      unfold qn
      simp
    rw [Finset.sum_empty, Finset.sum_empty, h0, Real.sqrt_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact le_trans (sqrt_qn_add_le _ _) (add_le_add le_rfl ih)

/-- The rest of the star of `a`, away from the plaquette `p₀`, is the pairing with a matrix of
the shape of norm at most five. -/
lemma exists_rest_matrix (hN : ∀ μ : Fin 4, 2 ≤ N μ) (ω : Link4D N → SU2Group) (a : Link4D N)
    {p₀ : Plaquette4D N} (hp₀ : a ∈ plaqBoundary p₀) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, QShape B ∧ qn B ≤ 25 ∧
      ∀ h : SU2Group, restEnergy χ ω a p₀ h = pr B h := by
  have hex : ∀ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀),
      ∃ v : SU2Group, ∀ h : SU2Group,
        χ (plaquetteHolonomy4D (Function.update ω a h) p) = χ (v * h) :=
    fun p hp ↦ exists_staple_member hN chi_conj_all chi_inv_all (Finset.mem_filter.mp hp).2.1 ω
  choose! v hv using hex
  have hset : Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀) =
      (linkStaplePlaquettes N a).erase p₀ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_linkStaplePlaquettes_iff]
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  have hcard : (Finset.univ.filter
      (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀)).card = 5 := by
    rw [hset, Finset.card_erase_of_mem ((mem_linkStaplePlaquettes_iff a p₀).mpr hp₀),
      card_linkStaplePlaquettes hN a]
  refine ⟨∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀),
    su2FundRep.ρ (v p), qShape_sum _ _ fun p _ ↦ qShape_rho (v p), ?_, fun h ↦ ?_⟩
  · have h1 := qn_sum_le (Finset.univ.filter
      (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀)) fun p ↦ su2FundRep.ρ (v p)
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ a ∈ plaqBoundary p ∧ p ≠ p₀),
        qn (su2FundRep.ρ (v p)) = 5 := by
      rw [Finset.sum_congr rfl fun p _ ↦ qn_rho (v p), Finset.sum_const, hcard]
      norm_num
    rw [h2, hcard] at h1
    norm_num at h1
    exact h1
  · unfold restEnergy
    rw [pr_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hv p hp h, pr_rho]

/-- **The staple of a plaquette in two of its links.** For two distinct links `a`, `x` with `x`
in the plaquette `p₀`: the pairing of a matrix `K` of the shape with the staple member of `a`,
as a function of the value `g` of the link `x`, is the pairing of `g` with a matrix of the shape
of the same norm. -/
lemma exists_bilin (hN : ∀ μ : Fin 4, 2 ≤ N μ) {a x : Link4D N} {p₀ : Plaquette4D N}
    (hx : x ∈ plaqBoundary p₀) (hne : a ≠ x) (ω : Link4D N → SU2Group)
    {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : QShape K) :
    ∃ K'' : Matrix (Fin 2) (Fin 2) ℂ, QShape K'' ∧ qn K'' = qn K ∧
      ∀ (g v : SU2Group),
        (∀ h : SU2Group, χ (plaquetteHolonomy4D
          (Function.update (Function.update ω x g) a h) p₀) = χ (v * h)) →
        pr K v = pr K'' g := by
  obtain ⟨r, k, -, hr2, hKk⟩ := exists_polar hK
  obtain ⟨w, hw⟩ := exists_staple_member hN chi_conj_all chi_inv_all hx (Function.update ω a k)
  refine ⟨(r : ℂ) • su2FundRep.ρ w, qShape_smul (qShape_rho w) r, ?_, fun g v hv ↦ ?_⟩
  · rw [qn_smul, qn_rho, mul_one, hr2]
  · rw [hKk, pr_smul, pr_rho, pr_smul, pr_rho, class_comm chi_conj_all k v, ← hv k,
      Function.update_comm hne.symm, hw g]

end StarSU2

/-! ## Part 10. The factor of one link under a change of two other links -/

noncomputable section Pair

lemma pr_zero (g : SU2Group) : pr 0 g = 0 := by
  have h := pr_sub 0 0 g
  rw [sub_zero] at h
  linarith

lemma qShape_zero : QShape (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := qShape_sub qShape_one qShape_one
  rwa [sub_self] at h

lemma qn_zero : qn (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  unfold qn
  simp

lemma sqrt_qn_sub_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Real.sqrt (qn (A - B)) ≤ Real.sqrt (qn A) + Real.sqrt (qn B) := by
  have h := sqrt_qn_add_le A (((-1 : ℝ) : ℂ) • B)
  have e1 : A + ((-1 : ℝ) : ℂ) • B = A - B := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_eq_add_neg]
  have e2 : qn (((-1 : ℝ) : ℂ) • B) = qn B := by
    rw [qn_smul]
    norm_num
  rw [e1, e2] at h
  exact h

/-- The norm of the matrix of the first-order term, for a matrix of norm at most `5 t`. -/
lemma sqrt_qn_meanMat_le {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) {t : ℝ} (ht : 0 ≤ t)
    (hqM : qn M ≤ (5 * t) ^ 2) : Real.sqrt (qn (meanMat t M)) ≤ t * mbar (10 * t) := by
  have hs0 := Real.sqrt_nonneg (qn M)
  have hs : Real.sqrt (qn M) ≤ 5 * t := by
    have h := Real.sqrt_le_sqrt hqM
    rwa [Real.sqrt_sq (by linarith)] at h
  have h1 : vm (2 * Real.sqrt (qn M)) ≤ mbar (10 * t) :=
    le_trans (vm_le_mbar (by linarith)) (mbar_mono (by linarith) (by linarith))
  have h0 : 0 ≤ vm (2 * Real.sqrt (qn M)) := vm_nonneg (by linarith)
  rw [qn_meanMat t hM, Real.sqrt_sq (mul_nonneg ht h0)]
  exact mul_le_mul_of_nonneg_left h1 ht

/-- The logarithm of the one-link integral of the star of the link `a`. -/
def logFactor (t : ℝ) (Ω : Link4D N → SU2Group) (a : Link4D N) : ℝ :=
  Real.log (∫ h, Real.exp (t * stapleEnergy χ Ω a h) ∂(probHaar SU2Group))

/-- The constant of the expansion of one factor whose rest matrix is `B`. -/
def cOf (t : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.log (∫ g, Real.exp (pr ((t : ℂ) • B) g) ∂(probHaar SU2Group)) +
    2 * t ^ 2 * vq (2 * Real.sqrt (qn ((t : ℂ) • B))) -
    t ^ 2 * vm (2 * Real.sqrt (qn ((t : ℂ) • B))) ^ 2 / 3

/-- **THE EXPANSION OF THE FACTOR OF `a` IN THE VALUE OF A SECOND LINK `x`.** The two links lie in
the plaquette `p₀` and in no other; `B` is the rest matrix of the star of `a` away from `p₀`, and
`L` carries the pairing of the first-order matrix with the staple member of `a` to a pairing with
the value of `x`. Then the logarithm of the factor is a constant plus the pairing of `L` with the
value of `x`, up to `etaD t`. -/
lemma logFactor_expansion (hN : ∀ μ : Fin 4, 2 ≤ N μ) {a x : Link4D N} {p₀ : Plaquette4D N}
    (hp₀ : a ∈ plaqBoundary p₀)
    (hu : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → x ∈ plaqBoundary p → p = p₀) (hxa : x ≠ a)
    (Ω : Link4D N → SU2Group) {t : ℝ} (ht : 0 ≤ t) {B L : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : QShape B) (hqB : qn B ≤ 25)
    (hBr : ∀ h : SU2Group, restEnergy χ Ω a p₀ h = pr B h)
    (hL : ∀ g v : SU2Group, (∀ h : SU2Group, χ (plaquetteHolonomy4D
        (Function.update (Function.update Ω x g) a h) p₀) = χ (v * h)) →
        pr (meanMat t ((t : ℂ) • B)) v = pr L g) (g : SU2Group) :
    |logFactor t (Function.update Ω x g) a - cOf t B - pr L g| ≤ etaD t := by
  obtain ⟨v, hv⟩ := exists_staple_member hN chi_conj_all chi_inv_all hp₀ (Function.update Ω x g)
  have hE : ∀ h : SU2Group, t * stapleEnergy χ (Function.update Ω x g) a h =
      pr ((t : ℂ) • B + (t : ℂ) • su2FundRep.ρ v) h := fun h ↦ by
    rw [stapleEnergy_eq_rest_add χ (Function.update Ω x g) hp₀ h,
      restEnergy_update_of_unique χ Ω hu hxa g h, hBr h, hv h, pr_add, pr_smul, pr_smul, pr_rho]
    ring
  have hqM : qn ((t : ℂ) • B) ≤ (5 * t) ^ 2 := by
    rw [qn_smul]
    have h := mul_le_mul_of_nonneg_left hqB (sq_nonneg t)
    linarith
  have key := su2_logZ_expansion (qShape_smul hB t) ht hqM v
  unfold logFactor cOf
  simp_rw [hE]
  rw [← hL g v hv]
  exact key

/-- The number of plaquettes that hold the three links. -/
def triPlaq (a x y : Link4D N) : ℕ :=
  (Finset.univ.filter (fun p : Plaquette4D N ↦
    a ∈ plaqBoundary p ∧ x ∈ plaqBoundary p ∧ y ∈ plaqBoundary p)).card

/-- The number of pairs of distinct plaquettes of the link `a`, the first with the link `x` and
the second with the link `y`. -/
def medPlaq (a x y : Link4D N) : ℕ :=
  (Finset.univ.filter (fun pq : Plaquette4D N × Plaquette4D N ↦
    pq.1 ≠ pq.2 ∧ a ∈ plaqBoundary pq.1 ∧ a ∈ plaqBoundary pq.2 ∧
      x ∈ plaqBoundary pq.1 ∧ y ∈ plaqBoundary pq.2)).card

/-- **PAIR, THE FACTOR OF ONE LINK UNDER A CHANGE OF TWO OTHER LINKS.** On a box with every side
at least three, for three distinct links `a`, `x`, `y` and a new value `h₁` of `y`: the logarithm
of the factor of `a`, as a function of the value `g` of `x`, is a constant plus the pairing of `g`
with a matrix of the shape, up to `etaD t` for each common plaquette of `a` and `x`; and under the
change of `y` the matrix moves by at most `2 t mbar(10 t)` for each plaquette of the three links
and by `t²` for each pair of plaquettes of `a` that joins `x` to `y`, while the remainder moves by
at most `2 etaD t` for each of them. -/
theorem pair_expansion (h3 : ∀ μ : Fin 4, 3 ≤ N μ) {a x y : Link4D N} (hax : a ≠ x)
    (hay : a ≠ y) (hxy : x ≠ y) (Ω : Link4D N → SU2Group) (h₁ : SU2Group) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ (c c' : ℝ) (L L' : Matrix (Fin 2) (Fin 2) ℂ), QShape L ∧ QShape L' ∧
      (∀ g : SU2Group, |logFactor t (Function.update Ω x g) a - c - pr L g| ≤
        etaD t * (commonPlaq a x : ℝ)) ∧
      Real.sqrt (qn (L' - L)) ≤
        2 * (t * mbar (10 * t)) * (triPlaq a x y : ℝ) + t ^ 2 * (medPlaq a x y : ℝ) ∧
      ∀ g : SU2Group,
        |(logFactor t (Function.update (Function.update Ω y h₁) x g) a - c' - pr L' g) -
          (logFactor t (Function.update Ω x g) a - c - pr L g)| ≤
          2 * etaD t * ((triPlaq a x y : ℝ) + (medPlaq a x y : ℝ)) := by
  have hN : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hη := etaD_nonneg ht
  have hmb : 0 ≤ t * mbar (10 * t) := mul_nonneg ht (mbar_nonneg (by linarith))
  have hT0 : (0 : ℝ) ≤ (triPlaq a x y : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ (medPlaq a x y : ℝ) := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ (commonPlaq a x : ℝ) := Nat.cast_nonneg _
  have hP2 : 0 ≤ 2 * (t * mbar (10 * t)) * (triPlaq a x y : ℝ) + t ^ 2 * (medPlaq a x y : ℝ) :=
    add_nonneg (mul_nonneg (by linarith) hT0) (mul_nonneg (sq_nonneg t) hM0)
  have hP3 : 0 ≤ 2 * etaD t * ((triPlaq a x y : ℝ) + (medPlaq a x y : ℝ)) :=
    mul_nonneg (by linarith) (add_nonneg hT0 hM0)
  by_cases hex : ∃ p₀ : Plaquette4D N, a ∈ plaqBoundary p₀ ∧ x ∈ plaqBoundary p₀
  swap
  · -- no plaquette holds `a` and `x`: the factor of `a` does not read `x`
    have hno : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → x ∉ plaqBoundary p :=
      fun p hap hxp ↦ hex ⟨p, hap, hxp⟩
    have e1 : ∀ (ω : Link4D N → SU2Group) (g : SU2Group),
        logFactor t (Function.update ω x g) a = logFactor t ω a := fun ω g ↦ by
      unfold logFactor
      simp_rw [stapleEnergy_update_of_no_common χ ω hno g]
    refine ⟨logFactor t Ω a, logFactor t (Function.update Ω y h₁) a, 0, 0, qShape_zero,
      qShape_zero, fun g ↦ ?_, ?_, fun g ↦ ?_⟩
    · have k2 := e1 Ω g
      have e : logFactor t (Function.update Ω x g) a - logFactor t Ω a - pr 0 g = 0 := by
        rw [k2, pr_zero]
        ring
      rw [e, abs_zero]
      exact mul_nonneg hη hC0
    · rw [sub_self, qn_zero, Real.sqrt_zero]
      exact hP2
    · have k1 := e1 (Function.update Ω y h₁) g
      have k2 := e1 Ω g
      have e : (logFactor t (Function.update (Function.update Ω y h₁) x g) a -
            logFactor t (Function.update Ω y h₁) a - pr 0 g) -
          (logFactor t (Function.update Ω x g) a - logFactor t Ω a - pr 0 g) = 0 := by
        rw [k1, k2]
        ring
      rw [e, abs_zero]
      exact hP3
  · obtain ⟨p₀, hp₀a, hp₀x⟩ := hex
    have hu : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → x ∈ plaqBoundary p → p = p₀ :=
      fun p hap hxp ↦ plaq_unique_of_two_links h3 hax hap hxp hp₀a hp₀x
    have hC1 : (1 : ℝ) ≤ (commonPlaq a x : ℝ) := by
      have hpos : 0 < commonPlaq a x :=
        Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀a, hp₀x⟩⟩
      exact_mod_cast hpos
    obtain ⟨B, hB, hqB, hBr⟩ := exists_rest_matrix hN Ω a hp₀a
    have hM : QShape ((t : ℂ) • B) := qShape_smul hB t
    have hqM : qn ((t : ℂ) • B) ≤ (5 * t) ^ 2 := by
      rw [qn_smul]
      have h := mul_le_mul_of_nonneg_left hqB (sq_nonneg t)
      linarith
    obtain ⟨L, hL, hqL, hLb⟩ := exists_bilin hN hp₀x hax Ω (qShape_meanMat t hM)
    have hexp : ∀ g : SU2Group,
        |logFactor t (Function.update Ω x g) a - cOf t B - pr L g| ≤ etaD t :=
      fun g ↦ logFactor_expansion hN hp₀a hu hax.symm Ω ht hB hqB hBr hLb g
    have hP1 : ∀ g : SU2Group, |logFactor t (Function.update Ω x g) a - cOf t B - pr L g| ≤
        etaD t * (commonPlaq a x : ℝ) :=
      fun g ↦ le_trans (hexp g) (le_mul_of_one_le_right hη hC1)
    have hsL : Real.sqrt (qn L) ≤ t * mbar (10 * t) := by
      rw [hqL]
      exact sqrt_qn_meanMat_le hM ht hqM
    by_cases hy : y ∈ plaqBoundary p₀
    · -- the plaquette of `a` and `x` holds `y`: the rest matrix stays, the staple member moves
      have huy : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → y ∈ plaqBoundary p → p = p₀ :=
        fun p hap hyp ↦ plaq_unique_of_two_links h3 hay hap hyp hp₀a hy
      have hBr' : ∀ h : SU2Group, restEnergy χ (Function.update Ω y h₁) a p₀ h = pr B h :=
        fun h ↦ by rw [restEnergy_update_of_unique χ Ω huy hay.symm h₁ h, hBr h]
      obtain ⟨L', hL', hqL', hLb'⟩ :=
        exists_bilin hN hp₀x hax (Function.update Ω y h₁) (qShape_meanMat t hM)
      have hexp' : ∀ g : SU2Group,
          |logFactor t (Function.update (Function.update Ω y h₁) x g) a - cOf t B - pr L' g| ≤
            etaD t :=
        fun g ↦ logFactor_expansion hN hp₀a hu hax.symm (Function.update Ω y h₁) ht hB hqB hBr'
          hLb' g
      have hsL' : Real.sqrt (qn L') ≤ t * mbar (10 * t) := by
        rw [hqL']
        exact sqrt_qn_meanMat_le hM ht hqM
      have hT1 : (1 : ℝ) ≤ (triPlaq a x y : ℝ) := by
        have hpos : 0 < triPlaq a x y :=
          Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀a, hp₀x, hy⟩⟩
        exact_mod_cast hpos
      refine ⟨cOf t B, cOf t B, L, L', hL, hL', hP1, ?_, fun g ↦ ?_⟩
      · have h1 := sqrt_qn_sub_le L' L
        have h2 : 2 * (t * mbar (10 * t)) ≤ 2 * (t * mbar (10 * t)) * (triPlaq a x y : ℝ) :=
          le_mul_of_one_le_right (by linarith) hT1
        have h4 : 0 ≤ t ^ 2 * (medPlaq a x y : ℝ) := mul_nonneg (sq_nonneg t) hM0
        linarith
      · have h1 := hexp g
        have h2 := hexp' g
        have h4 : |(logFactor t (Function.update (Function.update Ω y h₁) x g) a - cOf t B -
              pr L' g) - (logFactor t (Function.update Ω x g) a - cOf t B - pr L g)| ≤
            etaD t + etaD t := le_trans (abs_sub _ _) (add_le_add h2 h1)
        have h5 : 2 * etaD t ≤ 2 * etaD t * ((triPlaq a x y : ℝ) + (medPlaq a x y : ℝ)) :=
          le_mul_of_one_le_right (by linarith) (by linarith)
        linarith
    · by_cases hq : ∃ q : Plaquette4D N, a ∈ plaqBoundary q ∧ y ∈ plaqBoundary q
      swap
      · -- no plaquette holds `a` and `y`: the factor of `a` does not read `y`
        have hno : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → y ∉ plaqBoundary p :=
          fun p hap hyp ↦ hq ⟨p, hap, hyp⟩
        have e1 : ∀ g : SU2Group,
            logFactor t (Function.update (Function.update Ω y h₁) x g) a =
              logFactor t (Function.update Ω x g) a := fun g ↦ by
          unfold logFactor
          rw [Function.update_comm hxy.symm]
          simp_rw [stapleEnergy_update_of_no_common χ (Function.update Ω x g) hno h₁]
        refine ⟨cOf t B, cOf t B, L, L, hL, hL, hP1, ?_, fun g ↦ ?_⟩
        · rw [sub_self, qn_zero, Real.sqrt_zero]
          exact hP2
        · rw [e1 g, sub_self, abs_zero]
          exact hP3
      · -- another plaquette of `a` holds `y`: the rest matrix moves
        obtain ⟨q, hqa, hqy⟩ := hq
        have hqp : q ≠ p₀ := fun h ↦ hy (h ▸ hqy)
        obtain ⟨B', hB', hqB', hBr'⟩ := exists_rest_matrix hN (Function.update Ω y h₁) a hp₀a
        obtain ⟨D, hD, hqD, hDd⟩ := exists_difference_matrix hN hay Ω h₁
        have hcy : commonPlaq a y ≤ 1 := Finset.card_le_one.mpr fun p hp p' hp' ↦ by
          have k1 := (Finset.mem_filter.mp hp).2
          have k2 := (Finset.mem_filter.mp hp').2
          exact plaq_unique_of_two_links h3 hay k1.1 k1.2 k2.1 k2.2
        have hqD4 : qn D ≤ 4 := by
          have hc : ((commonPlaq a y : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcy
          have hc0 : (0 : ℝ) ≤ (commonPlaq a y : ℝ) := Nat.cast_nonneg _
          have hcc := mul_nonneg hc0 (sub_nonneg.mpr hc)
          linarith
        have hBD : B' = B + D := pr_injective hB' (qShape_add hB hD) fun h ↦ by
          rw [← hBr' h, pr_add, ← hBr h]
          have k1 := stapleEnergy_eq_rest_add χ (Function.update Ω y h₁) hp₀a h
          have k2 := stapleEnergy_eq_rest_add χ Ω hp₀a h
          have k3 := hDd h
          have k4 : plaquetteHolonomy4D (Function.update (Function.update Ω y h₁) a h) p₀ =
              plaquetteHolonomy4D (Function.update Ω a h) p₀ := by
            rw [Function.update_comm hay.symm, plaquetteHolonomy4D_update_of_not_mem _ hy]
          rw [k4] at k1
          linarith
        have hDB : B' - B = D := by
          rw [hBD, add_sub_cancel_left]
        have hM' : QShape ((t : ℂ) • B') := qShape_smul hB' t
        have hMM : qn ((t : ℂ) • B' - (t : ℂ) • B) ≤ 4 * t ^ 2 := by
          rw [← smul_sub, hDB, qn_smul]
          have h := mul_le_mul_of_nonneg_left hqD4 (sq_nonneg t)
          linarith
        have hKK : qn (meanMat t ((t : ℂ) • B') - meanMat t ((t : ℂ) • B)) ≤ (t ^ 2) ^ 2 := by
          have k1 := meanMat_sub_le hM hM' ht
          have k2 : (t / 2) ^ 2 * qn ((t : ℂ) • B' - (t : ℂ) • B) ≤ (t / 2) ^ 2 * (4 * t ^ 2) :=
            mul_le_mul_of_nonneg_left hMM (sq_nonneg _)
          have k3 : (t / 2) ^ 2 * (4 * t ^ 2) = (t ^ 2) ^ 2 := by ring
          linarith
        obtain ⟨LΔ, hLΔ, hqLΔ, hLbΔ⟩ := exists_bilin hN hp₀x hax Ω
          (qShape_sub (qShape_meanMat t hM') (qShape_meanMat t hM))
        have hsΔ : Real.sqrt (qn LΔ) ≤ t ^ 2 := by
          rw [hqLΔ]
          have k := Real.sqrt_le_sqrt hKK
          rwa [Real.sqrt_sq (sq_nonneg t)] at k
        have hLb' : ∀ g v : SU2Group, (∀ h : SU2Group, χ (plaquetteHolonomy4D
            (Function.update (Function.update (Function.update Ω y h₁) x g) a h) p₀) =
              χ (v * h)) →
            pr (meanMat t ((t : ℂ) • B')) v = pr (L + LΔ) g := fun g v hv ↦ by
          have hv0 : ∀ h : SU2Group, χ (plaquetteHolonomy4D
              (Function.update (Function.update Ω x g) a h) p₀) = χ (v * h) := fun h ↦ by
            rw [← hv h, Function.update_comm hxy.symm, Function.update_comm hay.symm,
              plaquetteHolonomy4D_update_of_not_mem _ hy]
          have k1 := hLb g v hv0
          have k2 := hLbΔ g v hv0
          rw [pr_sub] at k2
          rw [pr_add]
          linarith
        have hexp' : ∀ g : SU2Group,
            |logFactor t (Function.update (Function.update Ω y h₁) x g) a - cOf t B' -
              pr (L + LΔ) g| ≤ etaD t :=
          fun g ↦ logFactor_expansion hN hp₀a hu hax.symm (Function.update Ω y h₁) ht hB' hqB'
            hBr' hLb' g
        have hM1 : (1 : ℝ) ≤ (medPlaq a x y : ℝ) := by
          have hpos : 0 < medPlaq a x y :=
            Finset.card_pos.mpr ⟨(p₀, q), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hqp.symm, hp₀a, hqa, hp₀x, hqy⟩⟩
          exact_mod_cast hpos
        refine ⟨cOf t B, cOf t B', L, L + LΔ, hL, qShape_add hL hLΔ, hP1, ?_, fun g ↦ ?_⟩
        · rw [add_sub_cancel_left]
          have h2 : t ^ 2 ≤ t ^ 2 * (medPlaq a x y : ℝ) :=
            le_mul_of_one_le_right (sq_nonneg t) hM1
          have h4 : 0 ≤ 2 * (t * mbar (10 * t)) * (triPlaq a x y : ℝ) :=
            mul_nonneg (by linarith) hT0
          linarith
        · have h1 := hexp g
          have h2 := hexp' g
          have h4 : |(logFactor t (Function.update (Function.update Ω y h₁) x g) a - cOf t B' -
                pr (L + LΔ) g) - (logFactor t (Function.update Ω x g) a - cOf t B - pr L g)| ≤
              etaD t + etaD t := le_trans (abs_sub _ _) (add_le_add h2 h1)
          have h5 : 2 * etaD t ≤ 2 * etaD t * ((triPlaq a x y : ℝ) + (medPlaq a x y : ℝ)) :=
            le_mul_of_one_le_right (by linarith) (by linarith)
          linarith

end Pair

/-! ## Part 11. The counts of the row -/

section Counting

/-- The incidence of a link and a plaquette, as a natural number. -/
def inc (e : Link4D N) (p : Plaquette4D N) : ℕ := if e ∈ plaqBoundary p then 1 else 0

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma inc_of_mem {e : Link4D N} {p : Plaquette4D N} (h : e ∈ plaqBoundary p) : inc e p = 1 :=
  ite_eq_left h

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma inc_of_not_mem {e : Link4D N} {p : Plaquette4D N} (h : e ∉ plaqBoundary p) :
    inc e p = 0 := ite_eq_right h

lemma commonPlaq_eq (a x : Link4D N) :
    commonPlaq a x = ∑ p : Plaquette4D N, inc a p * inc x p := by
  unfold commonPlaq inc
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : a ∈ plaqBoundary p <;> by_cases h2 : x ∈ plaqBoundary p <;> simp [h1, h2]

lemma triPlaq_eq (a x y : Link4D N) :
    triPlaq a x y = ∑ p : Plaquette4D N, inc a p * inc x p * inc y p := by
  unfold triPlaq inc
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : a ∈ plaqBoundary p <;> by_cases h2 : x ∈ plaqBoundary p <;>
    by_cases h3 : y ∈ plaqBoundary p <;> simp [h1, h2, h3]

lemma medPlaq_eq (a x y : Link4D N) :
    medPlaq a x y = ∑ p : Plaquette4D N, ∑ q : Plaquette4D N,
      (if p ≠ q then 1 else 0) * inc a p * inc a q * inc x p * inc y q := by
  unfold medPlaq inc
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h0 : p = q
  · subst h0
    simp
  · by_cases h1 : a ∈ plaqBoundary p <;> by_cases h2 : a ∈ plaqBoundary q <;>
      by_cases h3 : x ∈ plaqBoundary p <;> by_cases h4 : y ∈ plaqBoundary q <;>
      simp [h0, h1, h2, h3, h4]

/-- Exactly one cover link lies in a plaquette. -/
lemma sum_inc_cover (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (p : Plaquette4D N) : ∑ a : CoverLink N, inc a.1 p = 1 := by
  obtain ⟨e, ⟨hep, hec⟩, huniq⟩ := existsUnique_cover h2 hE p
  rw [Finset.sum_eq_single (⟨e, hec⟩ : CoverLink N)]
  · exact inc_of_mem hep
  · intro b _ hb
    refine inc_of_not_mem fun hbp ↦ hb (Subtype.ext ?_)
    exact huniq b.1 ⟨hbp, b.2⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A link lies in six plaquettes. -/
lemma sum_inc_plaq (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) :
    ∑ p : Plaquette4D N, inc e p = 6 := by
  have hset : Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p) =
      linkStaplePlaquettes N e := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_linkStaplePlaquettes_iff]
  have h := Finset.card_filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p) Finset.univ
  rw [hset, card_linkStaplePlaquettes hN e] at h
  exact h.symm

omit [∀ (μ : Fin 4), NeZero (N μ)] in
lemma card_plaqBoundary_le (p : Plaquette4D N) : (plaqBoundary p).card ≤ 4 := by
  unfold plaqBoundary
  exact Finset.card_le_four

/-- At most three kept links lie in a plaquette. -/
lemma sum_inc_kept_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (q : Plaquette4D N) : ∑ y : KeptLink N, inc y.1 q ≤ 3 := by
  obtain ⟨e, ⟨heq, hec⟩, -⟩ := existsUnique_cover h2 hE q
  have h := Finset.card_filter (fun y : KeptLink N ↦ y.1 ∈ plaqBoundary q) Finset.univ
  have himg : (Finset.univ.filter (fun y : KeptLink N ↦ y.1 ∈ plaqBoundary q)).image
      Subtype.val ⊆ (plaqBoundary q).erase e := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_erase.mpr ⟨fun h' ↦ y.2 ?_, (Finset.mem_filter.mp hy).2⟩
    rw [h']
    exact hec
  have hc1 := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_erase_of_mem heq] at hc1
  have hc2 := card_plaqBoundary_le q
  have h3 : ∑ y : KeptLink N, inc y.1 q =
      (Finset.univ.filter (fun y : KeptLink N ↦ y.1 ∈ plaqBoundary q)).card := h.symm
  omega

/-- At most two kept links other than `x` lie in a plaquette of the kept link `x`. -/
lemma sum_inc_kept_erase_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : KeptLink N) (p : Plaquette4D N) :
    inc x.1 p * ∑ y ∈ Finset.univ.erase x, inc y.1 p ≤ 2 * inc x.1 p := by
  by_cases hx : x.1 ∈ plaqBoundary p
  · have h1 := sum_inc_kept_le h2 hE p
    have h3 := Finset.sum_erase_add (Finset.univ : Finset (KeptLink N))
      (fun y ↦ inc y.1 p) (Finset.mem_univ x)
    rw [inc_of_mem hx] at h3 ⊢
    omega
  · rw [inc_of_not_mem hx]
    simp

/-- A link of a plaquette lies in five other plaquettes. -/
lemma sum_other_plaq (hN : ∀ μ : Fin 4, 2 ≤ N μ) (a : Link4D N) (p : Plaquette4D N) :
    inc a p * ∑ q : Plaquette4D N, (if p ≠ q then 1 else 0) * inc a q = 5 * inc a p := by
  by_cases ha : a ∈ plaqBoundary p
  · have h6 := sum_inc_plaq hN a
    have h1 : ∀ q : Plaquette4D N, inc a q =
        (if p ≠ q then 1 else 0) * inc a q + (if p = q then inc a q else 0) := fun q ↦ by
      by_cases hpq : p = q
      · subst hpq
        simp
      · simp [hpq]
    have hsplit : ∑ q : Plaquette4D N, inc a q =
        ∑ q : Plaquette4D N, (if p ≠ q then 1 else 0) * inc a q + inc a p := by
      calc ∑ q : Plaquette4D N, inc a q
          = ∑ q : Plaquette4D N,
              ((if p ≠ q then 1 else 0) * inc a q + (if p = q then inc a q else 0)) :=
            Finset.sum_congr rfl fun q _ ↦ h1 q
        _ = ∑ q : Plaquette4D N, (if p ≠ q then 1 else 0) * inc a q +
              ∑ q : Plaquette4D N, (if p = q then inc a q else 0) := Finset.sum_add_distrib
        _ = ∑ q : Plaquette4D N, (if p ≠ q then 1 else 0) * inc a q + inc a p := by
            rw [Finset.sum_ite_eq]
            simp
    rw [inc_of_mem ha] at hsplit ⊢
    omega
  · rw [inc_of_not_mem ha]
    simp

/-- The plaquettes of a link `x`, counted with their cover links. -/
lemma sum_commonPlaq_cover (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : Link4D N) : ∑ a : CoverLink N, commonPlaq a.1 x = 6 := by
  calc ∑ a : CoverLink N, commonPlaq a.1 x
      = ∑ a : CoverLink N, ∑ p : Plaquette4D N, inc a.1 p * inc x p :=
        Finset.sum_congr rfl fun a _ ↦ commonPlaq_eq _ _
    _ = ∑ p : Plaquette4D N, ∑ a : CoverLink N, inc a.1 p * inc x p := Finset.sum_comm
    _ = ∑ p : Plaquette4D N, inc x p :=
        Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_mul, sum_inc_cover h2 hE p, one_mul]
    _ = 6 := sum_inc_plaq h2 x

/-- **THE FIRST COUNT OF THE ROW: twelve.** The plaquettes that hold a cover link, the kept link
`x` and a second kept link, summed over the second kept link. -/
lemma sum_triPlaq_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : KeptLink N) :
    ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 ≤ 12 := by
  have hstep : ∀ p : Plaquette4D N,
      ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, inc a.1 p * inc x.1 p * inc y.1 p ≤
        2 * inc x.1 p := fun p ↦ by
    have h1 : ∀ y : KeptLink N, ∑ a : CoverLink N, inc a.1 p * inc x.1 p * inc y.1 p =
        inc x.1 p * inc y.1 p := fun y ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_mul, sum_inc_cover h2 hE p, one_mul]
    calc ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, inc a.1 p * inc x.1 p * inc y.1 p
        = ∑ y ∈ Finset.univ.erase x, inc x.1 p * inc y.1 p :=
          Finset.sum_congr rfl fun y _ ↦ h1 y
      _ = inc x.1 p * ∑ y ∈ Finset.univ.erase x, inc y.1 p := by rw [Finset.mul_sum]
      _ ≤ 2 * inc x.1 p := sum_inc_kept_erase_le h2 hE x p
  calc ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, triPlaq a.1 x.1 y.1
      = ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, ∑ p : Plaquette4D N,
          inc a.1 p * inc x.1 p * inc y.1 p :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun a _ ↦ triPlaq_eq _ _ _
    _ = ∑ y ∈ Finset.univ.erase x, ∑ p : Plaquette4D N, ∑ a : CoverLink N,
          inc a.1 p * inc x.1 p * inc y.1 p :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    _ = ∑ p : Plaquette4D N, ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N,
          inc a.1 p * inc x.1 p * inc y.1 p := Finset.sum_comm
    _ ≤ ∑ p : Plaquette4D N, 2 * inc x.1 p := Finset.sum_le_sum fun p _ ↦ hstep p
    _ = 2 * 6 := by rw [← Finset.mul_sum, sum_inc_plaq h2 x.1]
    _ = 12 := by norm_num

lemma sum_reorder {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (v : Finset δ) (F : γ → β → δ → α → ℕ) :
    ∑ y ∈ s, ∑ a ∈ t, ∑ p ∈ u, ∑ q ∈ v, F p a q y =
      ∑ p ∈ u, ∑ a ∈ t, ∑ q ∈ v, ∑ y ∈ s, F p a q y := by
  calc ∑ y ∈ s, ∑ a ∈ t, ∑ p ∈ u, ∑ q ∈ v, F p a q y
      = ∑ a ∈ t, ∑ y ∈ s, ∑ p ∈ u, ∑ q ∈ v, F p a q y := Finset.sum_comm
    _ = ∑ a ∈ t, ∑ p ∈ u, ∑ y ∈ s, ∑ q ∈ v, F p a q y :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a ∈ t, ∑ p ∈ u, ∑ q ∈ v, ∑ y ∈ s, F p a q y :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    _ = ∑ p ∈ u, ∑ a ∈ t, ∑ q ∈ v, ∑ y ∈ s, F p a q y := Finset.sum_comm

/-- **THE SECOND COUNT OF THE ROW: ninety.** The pairs of distinct plaquettes of a cover link, the
first with the kept link `x` and the second with a second kept link, summed over the second kept
link. -/
lemma sum_medPlaq_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : KeptLink N) :
    ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, medPlaq a.1 x.1 y.1 ≤ 90 := by
  have hY : ∀ q : Plaquette4D N, ∑ y ∈ Finset.univ.erase x, inc y.1 q ≤ 3 := fun q ↦
    le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) (sum_inc_kept_le h2 hE q)
  have h1 : ∀ (p : Plaquette4D N) (a : CoverLink N),
      ∑ q : Plaquette4D N, ∑ y ∈ Finset.univ.erase x,
        (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * inc y.1 q ≤
        15 * inc x.1 p * inc a.1 p := fun p a ↦ by
    calc ∑ q : Plaquette4D N, ∑ y ∈ Finset.univ.erase x,
          (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * inc y.1 q
        = ∑ q : Plaquette4D N, (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p *
            ∑ y ∈ Finset.univ.erase x, inc y.1 q :=
          Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * 3 :=
          Finset.sum_le_sum fun q _ ↦ Nat.mul_le_mul_left _ (hY q)
      _ = 3 * inc x.1 p *
            (inc a.1 p * ∑ q : Plaquette4D N, (if p ≠ q then 1 else 0) * inc a.1 q) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = 15 * inc x.1 p * inc a.1 p := by
          rw [sum_other_plaq h2 a.1 p]
          ring
  have hstep : ∀ p : Plaquette4D N,
      ∑ a : CoverLink N, ∑ q : Plaquette4D N, ∑ y ∈ Finset.univ.erase x,
        (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * inc y.1 q ≤
        15 * inc x.1 p := fun p ↦ by
    calc ∑ a : CoverLink N, ∑ q : Plaquette4D N, ∑ y ∈ Finset.univ.erase x,
          (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * inc y.1 q
        ≤ ∑ a : CoverLink N, 15 * inc x.1 p * inc a.1 p :=
          Finset.sum_le_sum fun a _ ↦ h1 p a
      _ = 15 * inc x.1 p * ∑ a : CoverLink N, inc a.1 p := by rw [Finset.mul_sum]
      _ = 15 * inc x.1 p := by rw [sum_inc_cover h2 hE p, mul_one]
  calc ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, medPlaq a.1 x.1 y.1
      = ∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, ∑ p : Plaquette4D N,
          ∑ q : Plaquette4D N,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * inc y.1 q :=
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun a _ ↦ medPlaq_eq _ _ _
    _ = ∑ p : Plaquette4D N, ∑ a : CoverLink N, ∑ q : Plaquette4D N,
          ∑ y ∈ Finset.univ.erase x,
            (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * inc y.1 q :=
        sum_reorder _ _ _ _ fun (p : Plaquette4D N) (a : CoverLink N) (q : Plaquette4D N)
          (y : KeptLink N) ↦
          (if p ≠ q then 1 else 0) * inc a.1 p * inc a.1 q * inc x.1 p * inc y.1 q
    _ ≤ ∑ p : Plaquette4D N, 15 * inc x.1 p := Finset.sum_le_sum fun p _ ↦ hstep p
    _ = 15 * 6 := by rw [← Finset.mul_sum, sum_inc_plaq h2 x.1]
    _ = 90 := by norm_num

end Counting

/-! ## Part 12. The decimated weight is a weight -/

section DecimatedWeight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem continuous_decimatedWeight {s : G → ℝ} (hs : Continuous s) (t : ℝ) :
    Continuous (decimatedWeight s t : (KeptLink N → G) → ℝ) := by
  have hc : Continuous fun z : (KeptLink N → G) × (CoverLink N → G) ↦
      wilsonBoltzmann4D s t (merge z.2 z.1) :=
    (continuous_wilsonBoltzmann4D G hs t).comp (continuous_merge.comp continuous_swap)
  have h := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : CoverLink N ↦ probHaar G)
    (f := fun (u₀ : KeptLink N → G) (u₁ : CoverLink N → G) ↦
      wilsonBoltzmann4D s t (merge u₁ u₀)) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- **THE DECIMATED WEIGHT IS A WEIGHT**, with the bounds of Wilson's weight. -/
theorem decimated_weight {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (t : ℝ) :
    Measure.Weight (decimatedWeight s t : (KeptLink N → G) → ℝ)
      (Real.exp (-(|t| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b))))
      (Real.exp (|t| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b))) := by
  have hW := wilson_weight (N := N) hs hb t
  have hint : ∀ u₀ : KeptLink N → G, Integrable
      (fun u₁ : CoverLink N → G ↦ wilsonBoltzmann4D s t (merge u₁ u₀))
      (Measure.pi fun _ : CoverLink N ↦ probHaar G) := fun u₀ ↦ by
    have hcont : Continuous fun u₁ : CoverLink N → G ↦ wilsonBoltzmann4D s t (merge u₁ u₀) :=
      (continuous_wilsonBoltzmann4D G hs t).comp
        (continuous_merge.comp (continuous_id.prodMk continuous_const))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst : ∀ c : ℝ, ∫ _u₁ : CoverLink N → G, c
      ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G) = c := fun c ↦ by simp
  refine ⟨(continuous_decimatedWeight hs t).measurable, Real.exp_pos _, fun u₀ ↦ ?_,
    fun u₀ ↦ ?_⟩
  · unfold decimatedWeight
    calc Real.exp (-(|t| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b)))
        = ∫ _u₁ : CoverLink N → G, Real.exp (-(|t| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b)))
            ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G) := (hconst _).symm
      _ ≤ ∫ u₁ : CoverLink N → G, wilsonBoltzmann4D s t (merge u₁ u₀)
            ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G) :=
          integral_mono (integrable_const _) (hint u₀) fun u₁ ↦ hW.lo _
  · unfold decimatedWeight
    calc ∫ u₁ : CoverLink N → G, wilsonBoltzmann4D s t (merge u₁ u₀)
          ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G)
        ≤ ∫ _u₁ : CoverLink N → G, Real.exp (|t| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b))
            ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G) :=
          integral_mono (hint u₀) (integrable_const _) fun u₁ ↦ hW.hi _
      _ = Real.exp (|t| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b)) := hconst _

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A change of a kept link, seen in the whole configuration. -/
lemma merge_update_kept (u₁ : CoverLink N → G) (u₀ : KeptLink N → G) (x : KeptLink N) (g : G) :
    merge u₁ (Function.update u₀ x g) = Function.update (merge u₁ u₀) x.1 g := by
  funext e
  by_cases he : e = x.1
  · subst he
    rw [Function.update_self, merge_kept _ _ x.2]
    exact Function.update_self x g u₀
  · rw [Function.update_of_ne he]
    by_cases hc : IsCover e
    · rw [merge_cover _ _ hc, merge_cover _ _ hc]
    · rw [merge_kept _ _ hc, merge_kept _ _ hc]
      exact Function.update_of_ne (fun h ↦ he (congrArg Subtype.val h)) _ _

end DecimatedWeight

/-! ## Part 13. ROW: the row of the decimated weight of SU(2) on the kept links -/

noncomputable section Row

/-- The one-link integral of a star is positive. -/
lemma factor_pos (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (t : ℝ) (Ω : Link4D N → SU2Group)
    (a : Link4D N) :
    0 < ∫ h, Real.exp (t * stapleEnergy χ Ω a h) ∂(probHaar SU2Group) := by
  obtain ⟨A, -, hA⟩ := exists_staple_matrix h2 Ω a
  simp_rw [hA]
  exact integral_exp_pos (integrable_haar (Real.continuous_exp.comp
    (continuous_const.mul (continuous_pr A))))

/-- The logarithm of the decimated weight is the sum of the logarithms of the factors. -/
lemma log_decimatedWeight (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) (t : ℝ)
    (u : KeptLink N → SU2Group) :
    Real.log (decimatedWeight χ t u) =
      ∑ a : CoverLink N, logFactor t (merge (fun _ ↦ 1) u) a.1 := by
  have hpos : ∀ a ∈ (Finset.univ : Finset (CoverLink N)),
      (∫ g, Real.exp (t * starEnergy χ a u g) ∂(probHaar SU2Group)) ≠ 0 :=
    fun a _ ↦ (factor_pos h2 t (merge (fun _ ↦ 1) u) a.1).ne'
  rw [decimatedWeight_eq_prod h2 hE χ t u, Real.log_prod hpos]
  rfl

/-- **The matrix of the decimated row of SU(2).** Between two kept links: `cDir t` for each
plaquette of the two links, counted with its cover link, and `cMed t` for each pair of distinct
plaquettes of one cover link that joins them. -/
def decimC (t : ℝ) (x y : KeptLink N) : ℝ :=
  if x = y then 0 else
    cDir t * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
      cMed t * ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ)

lemma decimC_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : KeptLink N) : 0 ≤ decimC t x y := by
  unfold decimC
  split_ifs
  · exact le_rfl
  · exact add_nonneg (mul_nonneg (cDir_nonneg ht) (Nat.cast_nonneg _))
      (mul_nonneg (cMed_nonneg ht) (Nat.cast_nonneg _))

/-- **THE ROW SUMS OF THE DECIMATED ROW ARE AT MOST `alphaD t`.** -/
theorem decimC_row_le (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {t : ℝ}
    (ht : 0 ≤ t) (x : KeptLink N) : ∑ y : KeptLink N, decimC t x y ≤ alphaD t := by
  have hD := sum_triPlaq_le h2 hE x
  have hM := sum_medPlaq_le h2 hE x
  have hxx : decimC t x x = 0 := by
    unfold decimC
    rw [ite_eq_left rfl]
  have hsplit : ∑ y : KeptLink N, decimC t x y = ∑ y ∈ Finset.univ.erase x, decimC t x y := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hxx, add_zero]
  have hterm : ∀ y ∈ Finset.univ.erase x, decimC t x y =
      cDir t * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
        cMed t * ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) := fun y hy ↦ by
    unfold decimC
    rw [ite_eq_right (Finset.ne_of_mem_erase hy).symm]
  rw [hsplit, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum]
  have hD' : ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) ≤
      12 := by exact_mod_cast hD
  have hM' : ((∑ y ∈ Finset.univ.erase x, ∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) ≤
      90 := by exact_mod_cast hM
  have k1 := mul_le_mul_of_nonneg_left hD' (cDir_nonneg ht)
  have k2 := mul_le_mul_of_nonneg_left hM' (cMed_nonneg ht)
  unfold alphaD
  linarith

/-- The algebra of the row entry. -/
lemma row_algebra {L1 ρ κ S d m η ND NM tt : ℝ} (hsw : L1 ≤ ρ * (κ * S) + d)
    (hS : S ≤ 2 * m * ND + tt * NM) (hρκ : 0 ≤ ρ * κ) (hd : d = 2 * η * (ND + NM)) :
    L1 / 2 ≤ (ρ * (κ * m) + η) * ND + (ρ * (κ / 2 * tt) + η) * NM := by
  have h1 := mul_le_mul_of_nonneg_left hS hρκ
  rw [hd] at hsw
  linarith

/-- **ROW, THE ROW OF THE DECIMATED WEIGHT OF SU(2).** On a box with every side even and at least
three, at every coupling `t ≥ 0`: a change of a kept link `y` moves the conditional law of a kept
link `x` under the decimated weight by at most `decimC t x y`, in total variation. -/
theorem su2_decimated_interdep (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {t : ℝ} (ht : 0 ≤ t) :
    Measure.Interdep (probHaar SU2Group)
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) (decimC t) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hWt := decimated_weight (N := N) continuous_chi su2_abs_charPlaq_le t
  intro x y hxy ω h₁
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Link4D N → SU2Group, Ω = merge (fun _ ↦ 1) ω := ⟨_, rfl⟩
  have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hax : ∀ a : CoverLink N, a.1 ≠ x.1 := fun a h ↦ x.2 (h ▸ a.2)
  have hay : ∀ a : CoverLink N, a.1 ≠ y.1 := fun a h ↦ y.2 (h ▸ a.2)
  have hpair := fun a : CoverLink N ↦ pair_expansion h3 (hax a) (hay a) hxy' Ω h₁ ht
  choose c c' L L' hL hL' hP1 hP2 hP3 using hpair
  -- the logarithm of the weight, as a function of the value of `x`
  have hlog : ∀ g : SU2Group, Real.log (decimatedWeight χ t (Function.update ω x g)) =
      ∑ a : CoverLink N, logFactor t (Function.update Ω x.1 g) a.1 := fun g ↦ by
    rw [log_decimatedWeight h2 hE, merge_update_kept, ← hΩ]
  have hlog' : ∀ g : SU2Group,
      Real.log (decimatedWeight χ t (Function.update (Function.update ω y h₁) x g)) =
        ∑ a : CoverLink N,
          logFactor t (Function.update (Function.update Ω y.1 h₁) x.1 g) a.1 := fun g ↦ by
    rw [log_decimatedWeight h2 hE, merge_update_kept, merge_update_kept, ← hΩ]
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 2) (Fin 2) ℂ, K = ∑ a : CoverLink N, L a := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Matrix (Fin 2) (Fin 2) ℂ, K' = ∑ a : CoverLink N, L' a :=
    ⟨_, rfl⟩
  have hKq : QShape K := by
    rw [hK]
    exact qShape_sum _ _ fun a _ ↦ hL a
  have hKq' : QShape K' := by
    rw [hK']
    exact qShape_sum _ _ fun a _ ↦ hL' a
  obtain ⟨H, hH⟩ : ∃ H : SU2Group → ℝ, H = fun g ↦
      Real.log (decimatedWeight χ t (Function.update ω x g)) - ∑ a : CoverLink N, c a -
        pr K g := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ H' : SU2Group → ℝ, H' = fun g ↦
      Real.log (decimatedWeight χ t (Function.update (Function.update ω y h₁) x g)) -
        ∑ a : CoverLink N, c' a - pr K' g := ⟨_, rfl⟩
  have hHm : Measurable H := by
    rw [hH]
    exact ((Real.measurable_log.comp (hWt.meas.comp (Measure.measurable_update_spin ω x))).sub
      measurable_const).sub (continuous_pr K).measurable
  have hHm' : Measurable H' := by
    rw [hH']
    exact ((Real.measurable_log.comp (hWt.meas.comp
      (Measure.measurable_update_spin (Function.update ω y h₁) x))).sub
      measurable_const).sub (continuous_pr K').measurable
  have hHsum : ∀ g : SU2Group, H g = ∑ a : CoverLink N,
      (logFactor t (Function.update Ω x.1 g) a.1 - c a - pr (L a) g) := fun g ↦ by
    rw [hH]
    beta_reduce
    rw [hlog g, hK, pr_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hHsum' : ∀ g : SU2Group, H' g = ∑ a : CoverLink N,
      (logFactor t (Function.update (Function.update Ω y.1 h₁) x.1 g) a.1 - c' a -
        pr (L' a) g) := fun g ↦ by
    rw [hH']
    beta_reduce
    rw [hlog' g, hK', pr_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- the three bounds of the switching estimate
  have hR : ∀ g : SU2Group, |H g| ≤ 6 * etaD t := fun g ↦ by
    rw [hHsum g]
    have h6 : ((∑ a : CoverLink N, commonPlaq a.1 x.1 : ℕ) : ℝ) = 6 := by
      rw [sum_commonPlaq_cover h2 hE x.1]
      norm_num
    calc |∑ a : CoverLink N, (logFactor t (Function.update Ω x.1 g) a.1 - c a - pr (L a) g)|
        ≤ ∑ a : CoverLink N,
            |logFactor t (Function.update Ω x.1 g) a.1 - c a - pr (L a) g| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : CoverLink N, etaD t * (commonPlaq a.1 x.1 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ hP1 a g
      _ = etaD t * ((∑ a : CoverLink N, commonPlaq a.1 x.1 : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
      _ = 6 * etaD t := by
          rw [h6]
          ring
  obtain ⟨ND, hND⟩ : ∃ ND : ℝ, ND = ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨NM, hNM⟩ : ∃ NM : ℝ, NM = ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  have hND' : ND = ∑ a : CoverLink N, (triPlaq a.1 x.1 y.1 : ℝ) := by
    rw [hND, Nat.cast_sum]
  have hNM' : NM = ∑ a : CoverLink N, (medPlaq a.1 x.1 y.1 : ℝ) := by
    rw [hNM, Nat.cast_sum]
  have hd : ∀ g : SU2Group, |H' g - H g| ≤ 2 * etaD t * (ND + NM) := fun g ↦ by
    rw [hHsum g, hHsum' g, ← Finset.sum_sub_distrib, hND', hNM', ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ ↦ hP3 a g)
  have hS : Real.sqrt (qn (K' - K)) ≤ 2 * (t * mbar (10 * t)) * ND + t ^ 2 * NM := by
    have e : K' - K = ∑ a : CoverLink N, (L' a - L a) := by
      rw [hK, hK', Finset.sum_sub_distrib]
    rw [e, hND', hNM', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact le_trans (sqrt_qn_sum_le _ _) (Finset.sum_le_sum fun a _ ↦ hP2 a)
  -- the conditional law of `x`, in the form of the switching estimate
  have hcond : ∀ (u : KeptLink N → SU2Group) (C₀ : ℝ) (Kc : Matrix (Fin 2) (Fin 2) ℂ)
      (Hf : SU2Group → ℝ),
      (∀ g : SU2Group, Real.log (decimatedWeight χ t (Function.update u x g)) =
        C₀ + (pr Kc g + Hf g)) →
      ∀ g : SU2Group, Measure.cond (probHaar SU2Group)
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) x u g =
        Real.exp (pr Kc g + Hf g) /
          ∫ g', Real.exp (pr Kc g' + Hf g') ∂(probHaar SU2Group) := by
    intro u C₀ Kc Hf hlg g
    have hW : ∀ g' : SU2Group, decimatedWeight χ t (Function.update u x g') =
        Real.exp C₀ * Real.exp (pr Kc g' + Hf g') := fun g' ↦ by
      rw [← Real.exp_add, ← hlg g', Real.exp_log (hWt.pos _)]
    unfold Measure.cond Measure.zsite
    rw [hW g]
    simp_rw [hW]
    rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hc1 := hcond ω (∑ a : CoverLink N, c a) K H fun g ↦ by
    rw [hH]
    ring
  have hc2 := hcond (Function.update ω y h₁) (∑ a : CoverLink N, c' a) K' H' fun g ↦ by
    rw [hH']
    ring
  have hsw := su2_switch hKq hKq' hHm hHm' hR hd
  have hη := etaD_nonneg ht
  have hρ : rhoW (2 * (6 * etaD t)) = rhoW (12 * etaD t) := by
    congr 1
    ring
  have hρκ : 0 ≤ rhoW (2 * (6 * etaD t)) * (8 / (3 * Real.pi)) :=
    mul_nonneg (le_trans zero_le_one (one_le_rhoW (by linarith))) (by positivity)
  have hfin := row_algebra hsw hS hρκ rfl
  have e1 : cDir t =
      rhoW (2 * (6 * etaD t)) * (8 / (3 * Real.pi) * (t * mbar (10 * t))) + etaD t := by
    unfold cDir
    rw [hρ]
  have e2 : cMed t = rhoW (2 * (6 * etaD t)) * (8 / (3 * Real.pi) / 2 * t ^ 2) + etaD t := by
    unfold cMed
    rw [hρ]
    ring
  unfold Measure.tv
  simp_rw [hc1, hc2]
  unfold decimC
  rw [ite_eq_right hxy, ← hND, ← hNM, e1, e2]
  exact hfin

end Row

#print axioms pr_injective
#print axioms exists_rest_matrix
#print axioms exists_bilin
#print axioms pair_expansion
#print axioms sum_triPlaq_le
#print axioms sum_medPlaq_le
#print axioms decimated_weight
#print axioms decimC_row_le
#print axioms su2_decimated_interdep

end Aperanton.PerfectCoverDecimation4D

/-! # IV. The gateway to the swap defect, and the window (2026-11-21) -/

open MeasureTheory

/-! ## Part A. Sites a function does not read -/

namespace Aperanton.Measure

section Free

/- The statements of this section are about the one-site conditional law and about sweeps, which
are defined with no finiteness of the set of sites; the theorems of `DobrushinMeasure` that their
proofs call carry `[Fintype S]`.  So a theorem here asks `[Finite S]` exactly when its proof calls
one of those, and `[Fintype S]` only where its statement holds a Gibbs mean. -/
variable {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- The function `f` of the configuration does not read the site `e`. -/
def Free (f : (S → G) → ℝ) (e : S) : Prop := ∀ ω x, f (Function.update ω e x) = f ω

variable (μ) in
/-- The one-site conditional law at `s` does not read the site `e`. -/
def CondFree (W : (S → G) → ℝ) (s e : S) : Prop :=
  ∀ ω x, cond μ W s (Function.update ω e x) = cond μ W s ω

/-- A one-site conditional expectation at `s` does not read `s`. -/
theorem free_condExp_self [Finite S] (W : (S → G) → ℝ) (s : S) (f : (S → G) → ℝ) :
    Free (condExp μ W s f) s := by
  have := Fintype.ofFinite S
  exact fun ω x ↦ condExp_update W s f ω x

omit [IsProbabilityMeasure μ] [Nonempty G] in
/-- A one-site conditional expectation at `s` does not read a site that neither the conditional
law at `s` nor the function reads. -/
theorem free_condExp {W : (S → G) → ℝ} {s e : S} (hse : e ≠ s) (hc : CondFree μ W s e)
    {f : (S → G) → ℝ} (hf : Free f e) : Free (condExp μ W s f) e := by
  intro ω x
  have h : ∀ g : G, f (Function.update (Function.update ω e x) s g) =
      f (Function.update ω s g) := fun g ↦ by
    rw [Function.update_comm hse]
    exact hf _ _
  unfold condExp
  rw [hc ω x]
  simp_rw [h]

omit [IsProbabilityMeasure μ] [Nonempty G] in
/-- A factor that does not read `s` comes out of the one-site conditional expectation at `s`. -/
theorem condExp_mul_of_free {W : (S → G) → ℝ} {s : S} {F : (S → G) → ℝ} (hF : Free F s)
    (h : (S → G) → ℝ) :
    condExp μ W s (fun ω ↦ F ω * h ω) = fun ω ↦ F ω * condExp μ W s h ω := by
  funext ω
  have e : ∀ g : G, cond μ W s ω g * (F (Function.update ω s g) * h (Function.update ω s g)) =
      F ω * (cond μ W s ω g * h (Function.update ω s g)) := fun g ↦ by
    rw [hF ω g]
    ring
  unfold condExp
  simp_rw [e]
  rw [integral_const_mul]

/-- A lower bound of an observable is a lower bound of its one-site conditional expectation. -/
theorem le_condExp [Finite S] {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) {c : ℝ} (hc : ∀ ω, c ≤ f ω) (ω : S → G) :
    c ≤ condExp μ W s f ω := by
  have := Fintype.ofFinite S
  have hf' : Obs (fun ω' ↦ f ω' - c) (K + |c|) :=
    ⟨hf.meas.sub_const c, fun ω' ↦ le_trans (abs_sub _ _) (add_le_add (hf.bd ω') le_rfl)⟩
  have h1 : condExp μ W s (fun ω' ↦ f ω' - c + c) ω =
      condExp μ W s (fun ω' ↦ f ω' - c) ω + c := condExp_add_const (μ := μ) hW s hf' c ω
  have h2 : (fun ω' ↦ f ω' - c + c) = f := funext fun ω' ↦ sub_add_cancel _ _
  rw [h2] at h1
  have h3 : 0 ≤ condExp μ W s (fun ω' ↦ f ω' - c) ω := by
    unfold condExp
    exact integral_nonneg fun g ↦ mul_nonneg (cond_nonneg hW s ω g) (sub_nonneg.mpr (hc _))
  linarith

/-- A lower bound of an observable is a lower bound of its sweep. -/
theorem le_sweep [Finite S] {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Obs f K → ∀ {c : ℝ}, (∀ ω, c ≤ f ω) →
      ∀ ω, c ≤ sweep μ W L f ω := by
  have := Fintype.ofFinite S
  induction L with
  | nil => intro f K _ c hc ω; exact hc ω
  | cons s L ih =>
    intro f K hf c hc ω
    exact ih (condExp_obs hW s hf) (fun ω' ↦ le_condExp hW s hf hc ω') ω

/-- A sweep does not read a site that the function does not read and that no conditional law of
the sweep reads. -/
theorem free_sweep [Finite S] {W : (S → G) → ℝ} {e : S} (L : List S)
    (hL : ∀ s ∈ L, s ≠ e → CondFree μ W s e) :
    ∀ {f : (S → G) → ℝ}, Free f e → Free (sweep μ W L f) e := by
  induction L with
  | nil => intro f hf; exact hf
  | cons s L ih =>
    intro f hf
    have hstep : Free (condExp μ W s f) e := by
      by_cases hse : s = e
      · subst hse
        exact free_condExp_self W s f
      · exact free_condExp (Ne.symm hse) (hL s (List.mem_cons.mpr (Or.inl rfl)) hse) hf
    exact ih (fun s' hs' ↦ hL s' (List.mem_cons.mpr (Or.inr hs'))) hstep

/-- A sweep over sites whose conditional laws do not read each other reads none of them. -/
theorem free_sweep_mem [Finite S] {W : (S → G) → ℝ} (L : List S)
    (hL : ∀ s ∈ L, ∀ s' ∈ L, s ≠ s' → CondFree μ W s s') :
    ∀ (f : (S → G) → ℝ), ∀ s ∈ L, Free (sweep μ W L f) s := by
  induction L with
  | nil => intro f s hs; cases hs
  | cons s₀ L ih =>
    intro f s hs
    have hLL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → CondFree μ W a b := fun a ha b hb hab ↦
      hL a (List.mem_cons.mpr (Or.inr ha)) b (List.mem_cons.mpr (Or.inr hb)) hab
    rcases List.mem_cons.mp hs with hs0 | hs'
    · subst hs0
      exact free_sweep L (fun a ha hne ↦ hL a (List.mem_cons.mpr (Or.inr ha)) s
        (List.mem_cons.mpr (Or.inl rfl)) hne) (free_condExp_self W s f)
    · exact ih hLL (condExp μ W s₀ f) s hs'

/-- Under the Gibbs mean, a sweep over sites that a factor does not read can be dropped. -/
theorem gibbs_mul_sweep [Fintype S] {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {F : (S → G) → ℝ} {KF : ℝ} (hF : Obs F KF) (L : List S) (hFL : ∀ s ∈ L, Free F s) :
    ∀ {h : (S → G) → ℝ} {K : ℝ}, Obs h K →
      gibbs μ W (fun ω ↦ F ω * sweep μ W L h ω) = gibbs μ W (fun ω ↦ F ω * h ω) := by
  induction L with
  | nil => intro h K _; rfl
  | cons s L ih =>
    intro h K hh
    have hFs : Free F s := hFL s (List.mem_cons.mpr (Or.inl rfl))
    have hobs : Obs (fun ω ↦ F ω * h ω) (KF * K) :=
      ⟨hF.meas.mul hh.meas, fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul (hF.bd ω) (hh.bd ω) (abs_nonneg _) hF.nonneg_K⟩
    have h1 := ih (fun s' hs' ↦ hFL s' (List.mem_cons.mpr (Or.inr hs')))
      (condExp_obs (μ := μ) hW s hh)
    have h2 := gibbs_condExp (μ := μ) hW s hobs
    rw [condExp_mul_of_free hFs h] at h2
    exact h1.trans h2

omit [MeasurableSpace G] [Nonempty G] in
/-- A function that reads no site of a set takes equal values at two configurations that agree
off the set. -/
theorem eq_of_free_of_agree [Finite S] {f : (S → G) → ℝ} (A : S → Prop)
    (hf : ∀ e, A e → Free f e) (ω ω' : S → G) (h : ∀ e, ¬ A e → ω e = ω' e) : f ω = f ω' := by
  classical
  have := Fintype.ofFinite S
  have key : ∀ T : Finset S, (∀ e ∈ T, A e) →
      f (fun e ↦ if e ∈ T then ω' e else ω e) = f ω := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a T ha ih =>
      intro hT
      have hTa : ∀ e ∈ T, A e := fun e he ↦ hT e (Finset.mem_insert_of_mem he)
      have hupd : (fun e ↦ if e ∈ insert a T then ω' e else ω e) =
          Function.update (fun e ↦ if e ∈ T then ω' e else ω e) a (ω' a) := by
        funext e
        by_cases hea : e = a
        · subst hea
          simp
        · simp [hea]
      rw [hupd, (hf a (hT a (Finset.mem_insert_self a T))) _ _, ih hTa]
  have hfin := key (Finset.univ.filter A) fun e he ↦ (Finset.mem_filter.mp he).2
  have hω' : (fun e ↦ if e ∈ Finset.univ.filter A then ω' e else ω e) = ω' := by
    funext e
    by_cases he : A e
    · simp [he]
    · simp [he, h e he]
  rw [hω'] at hfin
  exact hfin.symm

end Free

end Aperanton.Measure

namespace Aperanton.PerfectCoverDecimation4D

open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.DefectSlopeLocalShift4D Aperanton.SwapDefectEnlargement
open Aperanton.SimpleLieSharpRateAndE8Group4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Part B. Wilson's weight and the decimated weight -/

section Transfer

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The one-link conditional law of Wilson's weight at `a` does not read a link that shares no
plaquette with `a`. -/
lemma wilson_condFree (s : G → ℝ) (t : ℝ) {a e : Link4D N}
    (hno : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → e ∉ plaqBoundary p) :
    Measure.CondFree (probHaar G) (wilsonBoltzmann4D s t : (Link4D N → G) → ℝ) a e := by
  intro ω x
  funext g
  rw [cond_eq, cond_eq]
  simp_rw [stapleEnergy_update_of_no_common s ω hno x]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- The whole configuration is a measurable function of the kept links. -/
lemma measurable_merge_kept (u₁ : CoverLink N → G) :
    Measurable fun u₀ : KeptLink N → G ↦ merge u₁ u₀ := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  by_cases h : IsCover e
  · have hfun : (fun u₀ : KeptLink N → G ↦ merge u₁ u₀ e) = fun _ ↦ u₁ ⟨e, h⟩ :=
      funext fun u₀ ↦ merge_cover u₁ u₀ h
    rw [hfun]
    exact measurable_const
  · have hfun : (fun u₀ : KeptLink N → G ↦ merge u₁ u₀ e) = fun u₀ ↦ u₀ ⟨e, h⟩ :=
      funext fun u₀ ↦ merge_kept u₁ u₀ h
    rw [hfun]
    exact measurable_pi_apply _

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE INTEGRAL OVER ALL LINKS, AS AN ITERATED INTEGRAL, for an integrable function.** -/
theorem integral_linkHaar_eq_iterated_of_integrable {F : (Link4D N → G) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : Link4D N ↦ probHaar G)) :
    ∫ U, F U ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) =
      ∫ u₀ : KeptLink N → G, (∫ u₁ : CoverLink N → G, F (merge u₁ u₀)
        ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G))
        ∂(Measure.pi fun _ : KeptLink N ↦ probHaar G) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D N ↦ probHaar G)
    (fun e : Link4D N ↦ IsCover e)
  have hback : ∀ U : Link4D N → G,
      merge (fun a : CoverLink N ↦ U a.1) (fun k : KeptLink N ↦ U k.1) = U := fun U ↦ by
    funext e
    by_cases h : IsCover e
    · exact merge_cover _ _ h
    · exact merge_kept _ _ h
  have h1 := hmp.integral_comp'
    (fun z : (CoverLink N → G) × (KeptLink N → G) ↦ F (merge z.1 z.2))
  have h2 : ∫ U : Link4D N → G, F U ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) =
      ∫ z : (CoverLink N → G) × (KeptLink N → G), F (merge z.1 z.2)
        ∂((Measure.pi fun _ : CoverLink N ↦ probHaar G).prod
          (Measure.pi fun _ : KeptLink N ↦ probHaar G)) := by
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    exact congrArg F (hback U).symm
  have hint : Integrable (fun z : (CoverLink N → G) × (KeptLink N → G) ↦ F (merge z.1 z.2))
      ((Measure.pi fun _ : CoverLink N ↦ probHaar G).prod
        (Measure.pi fun _ : KeptLink N ↦ probHaar G)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp
      (hF.congr (Filter.Eventually.of_forall fun U ↦ congrArg F (hback U).symm))
  exact h2.trans (integral_prod_symm _ hint)

/-- **THE MEAN OF A FUNCTION THAT READS NO COVER LINK IS ITS MEAN UNDER THE DECIMATED WEIGHT.** -/
theorem gibbs_wilson_eq_gibbs_decimated {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (t : ℝ) {Φ : (Link4D N → G) → ℝ} {K : ℝ} (hΦ : Measure.Obs Φ K)
    (hfree : ∀ e : Link4D N, IsCover e → Measure.Free Φ e) :
    Measure.gibbs (probHaar G) (wilsonBoltzmann4D s t : (Link4D N → G) → ℝ) Φ =
      Measure.gibbs (probHaar G) (decimatedWeight s t : (KeptLink N → G) → ℝ)
        (fun u₀ ↦ Φ (merge (fun _ ↦ 1) u₀)) := by
  have hW := wilson_weight (N := N) hs hb t
  have hnum : ∫ U, wilsonBoltzmann4D s t U * Φ U ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) =
      ∫ u₀ : KeptLink N → G, decimatedWeight s t u₀ * Φ (merge (fun _ ↦ 1) u₀)
        ∂(Measure.pi fun _ : KeptLink N ↦ probHaar G) := by
    have h1 := integral_linkHaar_eq_iterated_of_integrable
      (Measure.integrable_W_mul (μ := probHaar G) hW hΦ)
    refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun u₀ ↦ ?_))
    have hΦc : ∀ u₁ : CoverLink N → G, Φ (merge u₁ u₀) = Φ (merge (fun _ ↦ 1) u₀) := fun u₁ ↦
      Measure.eq_of_free_of_agree (fun e : Link4D N ↦ IsCover e) hfree _ _ fun e he ↦ by
        rw [merge_kept _ _ he, merge_kept _ _ he]
    have e1 : ∫ u₁ : CoverLink N → G, wilsonBoltzmann4D s t (merge u₁ u₀) * Φ (merge u₁ u₀)
          ∂(Measure.pi fun _ : CoverLink N ↦ probHaar G) =
        decimatedWeight s t u₀ * Φ (merge (fun _ ↦ 1) u₀) := by
      simp_rw [hΦc]
      exact integral_mul_const _ _
    exact e1
  have hden : ∫ U, wilsonBoltzmann4D s t U ∂(Measure.pi fun _ : Link4D N ↦ probHaar G) =
      ∫ u₀ : KeptLink N → G, decimatedWeight s t u₀
        ∂(Measure.pi fun _ : KeptLink N ↦ probHaar G) :=
    integral_linkHaar_eq_iterated (continuous_wilsonBoltzmann4D G hs t)
  unfold Measure.gibbs
  rw [hnum, hden]

end Transfer

/-! ## Part C. Levels on a box of time extent `2 k + 2` -/

section Levels

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Two links of one plaquette, on a box of time extent `2 k + 2`, have levels that differ by at
most one. -/
lemma lev_le_of_common_even {k : ℕ} (hN0 : N 0 = 2 * k + 2) {e e' : Link4D N}
    {p : Plaquette4D N} (he : e ∈ plaqBoundary p) (he' : e' ∈ plaqBoundary p) :
    lev k e' ≤ lev k e + 1 := by
  have h1 := time_of_mem_plaqBoundary he
  have h2 := time_of_mem_plaqBoundary he'
  have hc := val_add_one_cases (n := N 0) (by omega) (p.1 0)
  unfold lev linkTime Nat.dist
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
    rcases hc with hc | ⟨hc, hc'⟩ <;> omega

/-- A link of a plaquette at a site of time `k` has time `k` or `k + 1`. -/
lemma linkTime_of_mem {k : ℕ} (hN0 : N 0 = 2 * k + 2) {p : Plaquette4D N}
    (hp : (p.1 0).val = k) {e : Link4D N} (he : e ∈ plaqBoundary p) :
    linkTime e = k ∨ linkTime e = k + 1 := by
  have h1 := time_of_mem_plaqBoundary he
  have hc := val_add_one_cases (n := N 0) (by omega) (p.1 0)
  unfold linkTime
  rcases h1 with h1 | h1 <;> rw [h1] <;> rcases hc with hc | ⟨hc, hc'⟩ <;> omega

/-- A link on the cut and a link whose time is not next to the cut share no plaquette. -/
lemma no_common_of_cut {k : ℕ} (hN0 : N 0 = 2 * k + 2) {s e : Link4D N}
    (hs : linkTime s = 0 ∨ linkTime s = 2 * k + 1)
    (he : ¬(linkTime e = 2 * k ∨ linkTime e = 2 * k + 1 ∨ linkTime e = 0 ∨ linkTime e = 1)) :
    ∀ q : Plaquette4D N, s ∈ plaqBoundary q → e ∉ plaqBoundary q := by
  intro q hsq heq
  have h1 := time_of_mem_plaqBoundary hsq
  have h2 := time_of_mem_plaqBoundary heq
  have hc := val_add_one_cases (n := N 0) (by omega) (q.1 0)
  have hlt := ZMod.val_lt (q.1 0)
  have hlt' := ZMod.val_lt (q.1 0 + 1)
  unfold linkTime at hs he
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at hs <;> rw [h2] at he <;>
    rcases hc with hc | ⟨hc, hc'⟩ <;> omega

/-- **On a box of time extent `2 k + 2` the decimated row has range one along half the
level.** -/
theorem rangeOne_decimC {k : ℕ} (hN0 : N 0 = 2 * k + 2) (t : ℝ) :
    RangeOne (decimC (N := N) t) (fun x : KeptLink N ↦ lev k x.1 / 2) := by
  intro x y hlev
  have hlev' : lev k x.1 / 2 + 1 < lev k y.1 / 2 := hlev
  have hT : ∀ a : CoverLink N, triPlaq a.1 x.1 y.1 = 0 := fun a ↦ by
    unfold triPlaq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    have h1 := lev_le_of_common_even hN0 hq.2.1 hq.2.2
    omega
  have hM : ∀ a : CoverLink N, medPlaq a.1 x.1 y.1 = 0 := fun a ↦ by
    unfold medPlaq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro pq _ hq
    have h1 := lev_le_of_common_even hN0 hq.2.2.2.1 hq.2.1
    have h2 := lev_le_of_common_even hN0 hq.2.2.1 hq.2.2.2.2
    omega
  unfold decimC
  split_ifs with h
  · rfl
  · simp [hT, hM]

end Levels

/-! ## Part D. The covariance of a plaquette and a function of the cut, from the decimated row -/

section Covariance

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **COV, THE COVARIANCE FROM THE DECIMATED ROW.** On a box with every side even and at least
three and time extent `2 k + 2`, `k = 2 j + 3`, at a coupling `0 ≤ t ≤ 241/2000`: under Wilson's
measure of SU(2), the covariance of a plaquette at a site of time `k` and a positive bounded
function `g` that reads the links of times `0` and `2 k + 1` alone is at most the mean of `g`
times the square of the number of kept links times `4 (9973/10000)^j / (1 - 9973/10000)`.
The cover link of the plaquette and the cover links on the cut are integrated first, one at a
time; what is left lives on the kept links, where the decimated row acts. -/
theorem decimated_cov_le (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {k j : ℕ}
    (hN0 : N 0 = 2 * k + 2) (hkj : k = 2 * j + 3) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 241 / 2000)
    (p : Plaquette4D N) (hp : (p.1 0).val = k)
    {g : (Link4D N → SU2Group) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * k + 1 → Measure.Free g e) :
    |Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
          (fun U ↦ χ (plaquetteHolonomy4D U p) * g U) -
        Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
            (fun U ↦ χ (plaquetteHolonomy4D U p)) *
          Measure.gibbs (probHaar SU2Group)
            (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g| ≤
      Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g *
        ((Fintype.card (KeptLink N) : ℝ) * (4 * (Fintype.card (KeptLink N) : ℝ)) *
          (9973 / 10000) ^ j / (1 - 9973 / 10000)) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  obtain ⟨W, hWdef⟩ : ∃ W : (Link4D N → SU2Group) → ℝ, W = wilsonBoltzmann4D χ t := ⟨_, rfl⟩
  rw [← hWdef]
  obtain ⟨mW, MW, hW⟩ : ∃ mW MW : ℝ, Measure.Weight W mW MW := by
    rw [hWdef]
    exact ⟨_, _, wilson_weight (N := N) hχ su2_abs_charPlaq_le t⟩
  have hcf : ∀ {a e : Link4D N},
      (∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.CondFree (probHaar SU2Group) W a e := fun hno ↦ by
    rw [hWdef]
    exact wilson_condFree χ t hno
  -- the plaquette function and the cover link of the plaquette
  obtain ⟨a, ⟨hap, hac⟩, -⟩ := existsUnique_cover h2 hE p
  obtain ⟨f, hfdef⟩ : ∃ f : (Link4D N → SU2Group) → ℝ,
      f = fun U ↦ χ (plaquetteHolonomy4D U p) := ⟨_, rfl⟩
  have hf : Measure.Obs f 2 := by
    rw [hfdef]
    exact plaq_obs hχ su2_abs_charPlaq_le p
  have hffree : ∀ e : Link4D N, e ∉ plaqBoundary p → Measure.Free f e := fun e he ω x ↦ by
    rw [hfdef]
    exact congrArg χ (plaquetteHolonomy4D_update_of_not_mem ω he x)
  -- its conditional mean at the cover link
  obtain ⟨f', hf'def⟩ : ∃ f' : (Link4D N → SU2Group) → ℝ,
      f' = Measure.condExp (probHaar SU2Group) W a f := ⟨_, rfl⟩
  have hf' : Measure.Obs f' 2 := by
    rw [hf'def]
    exact Measure.condExp_obs hW a hf
  have hf'free : ∀ e : Link4D N,
      (e ≠ a → ∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.Free f' e := fun e he ↦ by
    rw [hf'def]
    by_cases hea : e = a
    · rw [hea]
      exact Measure.free_condExp_self W a f
    · exact Measure.free_condExp hea (hcf (he hea)) (hffree e (he hea p hap))
  have hf'cov : ∀ e : Link4D N, IsCover e → Measure.Free f' e := fun e hec ↦
    hf'free e fun hea q haq ↦ not_mem_plaqBoundary_of_cover h2 hE hac hec (Ne.symm hea) haq
  -- the function of the cut, swept over the cover links of the cut
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  obtain ⟨L, hLdef⟩ : ∃ L : List (Link4D N), L = (Finset.univ.filter (fun e : Link4D N ↦
      IsCover e ∧ (linkTime e = 0 ∨ linkTime e = 2 * k + 1))).toList := ⟨_, rfl⟩
  have hLmem : ∀ s : Link4D N, s ∈ L ↔
      IsCover s ∧ (linkTime s = 0 ∨ linkTime s = 2 * k + 1) := fun s ↦ by
    rw [hLdef, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : (Link4D N → SU2Group) → ℝ,
      g' = Measure.sweep (probHaar SU2Group) W L g := ⟨_, rfl⟩
  have hg'obs : Measure.Obs g' Mg := by
    rw [hg'def]
    exact Measure.sweep_obs hW L hgobs
  have hg'lo : ∀ ω, mg ≤ g' ω := fun ω ↦ by
    rw [hg'def]
    exact Measure.le_sweep hW L hgobs hg.lo ω
  have hLcf : ∀ s ∈ L, ∀ e : Link4D N, IsCover e → s ≠ e →
      Measure.CondFree (probHaar SU2Group) W s e := fun s hs e hec hse ↦
    hcf fun q hsq ↦ not_mem_plaqBoundary_of_cover h2 hE ((hLmem s).mp hs).1 hec hse hsq
  have hg'cov : ∀ e : Link4D N, IsCover e → Measure.Free g' e := fun e hec ↦ by
    rw [hg'def]
    by_cases heL : e ∈ L
    · exact Measure.free_sweep_mem L
        (fun s hs s' hs' hss ↦ hLcf s hs s' ((hLmem s').mp hs').1 hss) g e heL
    · have hne : ¬(linkTime e = 0 ∨ linkTime e = 2 * k + 1) :=
        fun h ↦ heL ((hLmem e).mpr ⟨hec, h⟩)
      exact Measure.free_sweep L (fun s hs hse ↦ hLcf s hs e hec hse)
        (hgfree e (fun h ↦ hne (Or.inl h)) (fun h ↦ hne (Or.inr h)))
  have hg'far : ∀ e : Link4D N,
      ¬(linkTime e = 2 * k ∨ linkTime e = 2 * k + 1 ∨ linkTime e = 0 ∨ linkTime e = 1) →
      Measure.Free g' e := fun e he ↦ by
    rw [hg'def]
    exact Measure.free_sweep L
      (fun s hs _ ↦ hcf (no_common_of_cut hN0 ((hLmem s).mp hs).2 he))
      (hgfree e (fun h ↦ he (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ he (Or.inr (Or.inl h))))
  -- the three means, under Wilson's weight
  have hta := linkTime_of_mem hN0 hp hap
  have hga : Measure.Free g a := hgfree a (by omega) (by omega)
  have hfg : Measure.Obs (fun U ↦ g U * f U) (Mg * 2) :=
    ⟨hgobs.meas.mul hf.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hgobs.bd ω) (hf.bd ω) (abs_nonneg _) hgobs.nonneg_K⟩
  have hE1a : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    have e1 : (fun U ↦ f U * g U) = fun U ↦ g U * f U := funext fun U ↦ mul_comm _ _
    have e3 : (fun U ↦ f' U * g U) = fun U ↦ g U * f' U := funext fun U ↦ mul_comm _ _
    have e2 := Measure.gibbs_condExp (μ := probHaar SU2Group) hW a hfg
    rw [Measure.condExp_mul_of_free hga f, ← hf'def] at e2
    rw [e1, e3]
    exact e2.symm
  have hE1b : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g' U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    rw [hg'def]
    exact Measure.gibbs_mul_sweep hW hf' L (fun s hs ↦ hf'cov s ((hLmem s).mp hs).1) hgobs
  have hE3a : Measure.gibbs (probHaar SU2Group) W g' =
      Measure.gibbs (probHaar SU2Group) W g := by
    rw [hg'def]
    exact Measure.gibbs_sweep hW L hgobs
  have hE2a : Measure.gibbs (probHaar SU2Group) W f' =
      Measure.gibbs (probHaar SU2Group) W f := by
    rw [hf'def]
    exact Measure.gibbs_condExp hW a hf
  -- the transfer to the kept links
  have htr : ∀ {Φ : (Link4D N → SU2Group) → ℝ} {K : ℝ}, Measure.Obs Φ K →
      (∀ e : Link4D N, IsCover e → Measure.Free Φ e) →
      Measure.gibbs (probHaar SU2Group) W Φ =
        Measure.gibbs (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
          (fun u₀ ↦ Φ (merge (fun _ ↦ 1) u₀)) := fun hΦ hfree ↦ by
    rw [hWdef]
    exact gibbs_wilson_eq_gibbs_decimated hχ su2_abs_charPlaq_le t hΦ hfree
  obtain ⟨F, hFdef⟩ : ∃ F : (KeptLink N → SU2Group) → ℝ,
      F = fun u₀ ↦ f' (merge (fun _ ↦ 1) u₀) := ⟨_, rfl⟩
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : (KeptLink N → SU2Group) → ℝ,
      Γ = fun u₀ ↦ g' (merge (fun _ ↦ 1) u₀) := ⟨_, rfl⟩
  have hFval : ∀ u₀ : KeptLink N → SU2Group, F u₀ = f' (merge (fun _ ↦ 1) u₀) := fun u₀ ↦ by
    rw [hFdef]
  have hΓval : ∀ u₀ : KeptLink N → SU2Group, Γ u₀ = g' (merge (fun _ ↦ 1) u₀) := fun u₀ ↦ by
    rw [hΓdef]
  have hmm : Measurable fun u₀ : KeptLink N → SU2Group ↦
      merge (fun _ : CoverLink N ↦ (1 : SU2Group)) u₀ := measurable_merge_kept _
  have hFobs : Measure.Obs F 2 := by
    rw [hFdef]
    exact ⟨hf'.meas.comp hmm, fun u₀ ↦ hf'.bd _⟩
  have hΓw : Measure.Weight Γ mg Mg := by
    rw [hΓdef]
    exact ⟨hg'obs.meas.comp hmm, hg.mpos, fun u₀ ↦ hg'lo _,
      fun u₀ ↦ le_trans (le_abs_self _) (hg'obs.bd _)⟩
  have hD2 : Measure.gibbs (probHaar SU2Group) W f =
      Measure.gibbs (probHaar SU2Group)
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) F := by
    rw [← hE2a, htr hf' hf'cov, hFdef]
  have hD3 : Measure.gibbs (probHaar SU2Group) W g =
      Measure.gibbs (probHaar SU2Group)
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) Γ := by
    rw [← hE3a, htr hg'obs hg'cov, hΓdef]
  have hfg' : Measure.Obs (fun U ↦ f' U * g' U) (2 * Mg) :=
    ⟨hf'.meas.mul hg'obs.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hf'.bd ω) (hg'obs.bd ω) (abs_nonneg _) hf'.nonneg_K⟩
  have hfg'cov : ∀ e : Link4D N, IsCover e → Measure.Free (fun U ↦ f' U * g' U) e :=
    fun e hec ω x ↦ by
      change f' (Function.update ω e x) * g' (Function.update ω e x) = f' ω * g' ω
      rw [hf'cov e hec ω x, hg'cov e hec ω x]
  have hD1 : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group)
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) (fun u₀ ↦ F u₀ * Γ u₀) := by
    have e4 : (fun u₀ : KeptLink N → SU2Group ↦ F u₀ * Γ u₀) =
        fun u₀ ↦ f' (merge (fun _ ↦ 1) u₀) * g' (merge (fun _ ↦ 1) u₀) :=
      funext fun u₀ ↦ by rw [hFval, hΓval]
    rw [hE1a, ← hE1b, htr hfg' hfg'cov, e4]
  -- the oscillation of the conditional mean, on the kept links
  have hla : lev k a ≤ 1 := by
    unfold lev Nat.dist
    omega
  obtain ⟨d, hddef⟩ : ∃ d : KeptLink N → ℝ,
      d = fun x ↦ if commonPlaq a x.1 = 0 then 0 else 4 := ⟨_, rfl⟩
  have hdval : ∀ x : KeptLink N, d x = if commonPlaq a x.1 = 0 then 0 else 4 := fun x ↦ by
    rw [hddef]
  have hFd : Measure.OscBound F d := by
    intro x u₀ v v'
    rw [hFval, hFval, merge_update_kept, merge_update_kept, hdval]
    by_cases hc : commonPlaq a x.1 = 0
    · rw [ite_eq_left hc]
      have hno : ∀ q : Plaquette4D N, a ∈ plaqBoundary q → x.1 ∉ plaqBoundary q := by
        intro q haq hxq
        have hpos : 0 < commonPlaq a x.1 :=
          Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haq, hxq⟩⟩
        omega
      have hfr := hf'free x.1 fun _ ↦ hno
      have e : f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v) =
          f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v') := (hfr _ v).trans (hfr _ v').symm
      have e0 : |f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v) -
          f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v')| = 0 := by
        rw [e, sub_self, abs_zero]
      exact le_of_eq e0
    · rw [ite_eq_right hc]
      have k1 := hf'.bd (Function.update (merge (fun _ ↦ 1) u₀) x.1 v)
      have k2 := hf'.bd (Function.update (merge (fun _ ↦ 1) u₀) x.1 v')
      have k3 := abs_sub (f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v))
        (f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v'))
      linarith
  have hdsum : ∑ x : KeptLink N, d x ≤ 4 * (Fintype.card (KeptLink N) : ℝ) := by
    have k1 : ∑ x : KeptLink N, d x ≤ ∑ _x : KeptLink N, (4 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ by
        rw [hdval]
        split_ifs <;> norm_num
    have k2 : (∑ _x : KeptLink N, (4 : ℝ)) = 4 * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hdlev : ∀ x : KeptLink N, 1 < lev k x.1 / 2 → d x = 0 := fun x hx ↦ by
    have hc : commonPlaq a x.1 = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq
      have k1 := lev_le_of_common_even hN0 hq.1 hq.2
      omega
    rw [hdval, ite_eq_left hc]
  -- the swept function of the cut, on the kept links
  have hΓfree : ∀ x : KeptLink N,
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) →
      ∀ ω v, Γ (Function.update ω x v) = Γ ω := fun x hx ω v ↦ by
    rw [hΓval, hΓval, merge_update_kept]
    exact hg'far x.1 hx _ v
  have hreads : ∀ x : KeptLink N, lev k x.1 / 2 < 1 + j →
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) := by
    intro x hx h
    unfold lev Nat.dist at hx
    omega
  -- the comparison theorem on the kept links
  have hrow : ∀ x : KeptLink N, ∑ y : KeptLink N, decimC t x y ≤ 9973 / 10000 := fun x ↦
    le_trans (decimC_row_le h2 hE ht x) (le_trans (alphaD_mono ht ht1) alphaD_le)
  obtain ⟨mD, MD, hWD⟩ : ∃ mD MD : ℝ, Measure.Weight
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) mD MD :=
    ⟨_, _, decimated_weight hχ su2_abs_charPlaq_le t⟩
  have hcov := Measure.cov_le (μ := probHaar SU2Group) hWD (decimC t)
    (fun x y ↦ decimC_nonneg ht x y) (su2_decimated_interdep h3 hE ht) (9973 / 10000)
    (by norm_num) (by norm_num) hrow (fun x : KeptLink N ↦ lev k x.1 / 2)
    (rangeOne_decimC hN0 t) hFobs d hFd 1 j hdlev hΓw
    (fun x : KeptLink N ↦
      linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨ linkTime x.1 = 1)
    hΓfree hreads
  rw [← hD1, ← hD2, ← hD3] at hcov
  have hα0 : (0 : ℝ) ≤ 9973 / 10000 := by norm_num
  have h1α : (0 : ℝ) < 1 - 9973 / 10000 := by norm_num
  have hsr : (∑ x : KeptLink N,
      if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) then (1 : ℝ) else 0) ≤ (Fintype.card (KeptLink N) : ℝ) := by
    have hle : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (1 : ℝ) else 0) ≤ ∑ _x : KeptLink N, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ by split_ifs <;> norm_num
    have heq : (∑ _x : KeptLink N, (1 : ℝ)) = (Fintype.card (KeptLink N) : ℝ) := by simp
    linarith
  have hd0 : 0 ≤ ∑ x : KeptLink N, d x :=
    Finset.sum_nonneg fun x _ ↦ Measure.oscBound_nonneg hFd x
  have hB : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (1 : ℝ) else 0) * (∑ x : KeptLink N, d x) *
        (9973 / 10000) ^ j / (1 - 9973 / 10000) ≤
      (Fintype.card (KeptLink N) : ℝ) * (4 * (Fintype.card (KeptLink N) : ℝ)) *
        (9973 / 10000) ^ j / (1 - 9973 / 10000) := by
    rw [div_le_div_iff_of_pos_right h1α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hsr hdsum hd0 (Nat.cast_nonneg _))
      (pow_nonneg hα0 _)
  have hgpos : 0 ≤ Measure.gibbs (probHaar SU2Group) W g :=
    le_trans hg.mpos.le (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  subst hfdef
  exact le_trans hcov (mul_le_mul_of_nonneg_left hB hgpos)

end Covariance

/-! ## Part E. GATE: the local shift, the slope and the bound, on a box of time extent
`4 j + 8` -/

section Gateway

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- Real arithmetic: from the unwrapping identity and a covariance bound to a bound of the
difference of two means. -/
private lemma abs_le_of_mul_cov_dec {x y z B B' S : ℝ} (hS : 0 < S)
    (hUW : (x - y) * S = x * S - z) (hcov : |z - x * S| ≤ S * B') (hB : B' ≤ B) :
    |x - y| ≤ B := by
  have e1 : |x - y| * S = |(x - y) * S| := by rw [abs_mul, abs_of_pos hS]
  have h2 : |x - y| * S ≤ B * S := by
    rw [e1, hUW, abs_sub_comm]
    refine le_trans hcov ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB hS.le
  exact le_of_mul_le_mul_right h2 hS

/-- **GATE 1, THE LOCAL SHIFT FROM THE DECIMATED ROW.** SU(2) at a coupling `0 ≤ t ≤ 241/2000`,
on the torus of time extent `4 j + 8` and on the torus of twice that time extent, with every
side of space even and at least three: the means of a plaquette at a site of time `2 j + 3`
differ by at most four times the square of the number of links times
`(9973/10000)^j / (1 - 9973/10000)`. -/
theorem abs_plaquette_shift_le_decimated (hMs : ∀ a, 3 ≤ Ms a) (hMsE : ∀ a, Even (Ms a))
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 241 / 2000)
    (p : Plaquette4D (cons4 (4 * j + 7 + 1) Ms)) (hp : (p.1 0).val = 2 * j + 3) :
    |ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U p)) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
          (fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V) p))| ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        (9973 / 10000) ^ j / (1 - 9973 / 10000) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  have hN0 : cons4 (4 * j + 7 + 1) Ms 0 = 2 * (2 * j + 3) + 2 := by
    rw [cons4_zero]
    omega
  have h3 : ∀ μ : Fin 4, 3 ≤ cons4 (4 * j + 7 + 1) Ms μ := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · rw [cons4_zero]
      omega
    · rw [cons4_succ]
      exact hMs a
  have hE : ∀ μ : Fin 4, Even (cons4 (4 * j + 7 + 1) Ms μ) := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · rw [cons4_zero]
      exact ⟨2 * j + 4, by omega⟩
    · rw [cons4_succ]
      exact hMsE a
  obtain ⟨mg, Mg, hg⟩ := swapInner_weight (Ms := Ms) (m := 4 * j + 7) hχ t
  have hgfree : ∀ e : Link4D (cons4 (4 * j + 7 + 1) Ms), linkTime e ≠ 0 →
      linkTime e ≠ 2 * (2 * j + 3) + 1 →
      Measure.Free (swapInner χ t Ms (4 * j + 7)) e := fun e h0 hm ω x ↦
    swapInner_update_of_inner χ t ω h0 (fun h ↦ hm (by omega)) x
  have hcov := decimated_cov_le h3 hE hN0 rfl ht ht1 p hp hg hgfree
  have hcov' : |ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
        (fun U ↦ χ (plaquetteHolonomy4D U p) * swapInner χ t Ms (4 * j + 7) U) -
      ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U p)) *
        swapMean χ t Ms (4 * j + 7)| ≤
      swapMean χ t Ms (4 * j + 7) *
        ((Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
          (4 * (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
          (9973 / 10000) ^ j / (1 - 9973 / 10000)) := hcov
  have hUW := unwrap_covariance hχ t Ms (4 * j + 7)
    (φ := fun U ↦ χ (plaquetteHolonomy4D U p))
    (hχ.comp (continuous_plaquetteHolonomy4D SU2Group p))
  have hpos := swapMean_pos hχ t Ms (4 * j + 7)
  have hcard : (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le _
  have hc0 : (0 : ℝ) ≤ (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) :=
    Nat.cast_nonneg _
  have h1α : (0 : ℝ) < 1 - 9973 / 10000 := by norm_num
  have hB : (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        (9973 / 10000) ^ j / (1 - 9973 / 10000) ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        (9973 / 10000) ^ j / (1 - 9973 / 10000) := by
    rw [div_le_div_iff_of_pos_right h1α]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)
    exact mul_le_mul hcard (by linarith) (by linarith) (Nat.cast_nonneg _)
  exact abs_le_of_mul_cov_dec hpos hUW hcov' hB

/-- **GATE 2, THE SLOPE FROM THE DECIMATED ROW.** The derivative of the defect of the two tori
of time extents `4 j + 8` and `2 (4 j + 8)`. -/
theorem abs_defectSlope_cons_le_decimated (hMs : ∀ a, 3 ≤ Ms a) (hMsE : ∀ a, Even (Ms a))
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 241 / 2000) :
    |2 * ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms) (plaqSum χ) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms) (plaqSum χ)| ≤
      2 * (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) * 6 *
        ((Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
          (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
          (9973 / 10000) ^ j / (1 - 9973 / 10000)) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  obtain ⟨jj, hjj⟩ : ∃ jj : Fin (4 * j + 7), jj.val = 2 * j + 3 :=
    ⟨⟨2 * j + 3, by omega⟩, rfl⟩
  have h1 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
    (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
  have h2 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
    (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
  have hcardN : Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) =
      2 * Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) := by
    rw [card_site4D_cons4, card_site4D_cons4]
    ring
  have hcard : (Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) : ℝ) =
      2 * (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) := by
    exact_mod_cast hcardN
  have hterm : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      |ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U
            (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
          (fun V ↦ χ (plaquetteHolonomy4D V
            (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)))| ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        (9973 / 10000) ^ j / (1 - 9973 / 10000) := by
    intro pq
    have hfb : (fun V : Link4D (cons4 (2 * (4 * j + 7 + 1)) Ms) → SU2Group ↦
        χ (plaquetteHolonomy4D V
          (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) =
        fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V)
          (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)) :=
      funext fun V ↦ by rw [plaquetteHolonomy4D_firstBlock]
    rw [hfb]
    refine abs_plaquette_shift_le_decimated hMs hMsE j ht ht1 _ ?_
    change (timeOf (4 * j + 7) jj.castSucc).val = 2 * j + 3
    rw [timeOf_val, Fin.val_castSucc, hjj]
  rw [h1, h2, hcard]
  have hsum : |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      (ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U
            (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
          (fun V ↦ χ (plaquetteHolonomy4D V
            (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))))| ≤
      6 * ((Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        (9973 / 10000) ^ j / (1 - 9973 / 10000)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun pq _ ↦ hterm pq) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_orientedPlanes4D]
    norm_num
  rw [Finset.sum_sub_distrib] at hsum
  have heq : ∀ a A B : ℝ, 2 * (a * A) - 2 * a * B = 2 * a * (A - B) := fun a A B ↦ by ring
  have h2c : (0 : ℝ) ≤ 2 * (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) := by
    positivity
  rw [heq, abs_mul, abs_of_nonneg h2c]
  nlinarith [mul_le_mul_of_nonneg_left hsum h2c]

end Gateway

section Defect

/-- **GATE 3, THE BOUND FROM THE DECIMATED ROW.** SU(2) with its fundamental character, at every
coupling `0 ≤ β ≤ 241/2000`: the swap defect of the side `4 j + 8` is at most
`β * (393216 (4 j + 8)^12 ((9973/10000)^j / (1 - 9973/10000)))`. -/
theorem swapDefect4D_le_decimated (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 241 / 2000) :
    swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤
      β * (393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        ((9973 / 10000) ^ j / (1 - 9973 / 10000))) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  have hcSN : Fintype.card (Site4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) =
      8 * (4 * j + 8) ^ 4 := by
    rw [card_site4D_cons4]
    simp only [spaceSides, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hcLN : Fintype.card (Link4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) =
      32 * (4 * j + 8) ^ 4 := by
    rw [card_link4D, ← card_site4D, hcSN]
    ring
  have hcS : (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) : ℝ) =
      8 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcSN]
    push_cast
    ring
  have hcL : (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) : ℝ) =
      32 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcLN]
    push_cast
    ring
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))
            (plaqSum χ) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) (spaceSides (4 * j + 7)))
          (plaqSum χ)| ≤
      393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 * ((9973 / 10000) ^ j / (1 - 9973 / 10000)) := by
    intro t ht
    have hMs : ∀ a : Fin 3, 3 ≤ spaceSides (4 * j + 7) a := fun a ↦ by
      change 3 ≤ 2 * (4 * j + 7 + 1)
      omega
    have hMsE : ∀ a : Fin 3, Even (spaceSides (4 * j + 7) a) := fun a ↦ by
      change Even (2 * (4 * j + 7 + 1))
      exact even_two_mul _
    refine le_trans (abs_defectSlope_cons_le_decimated hMs hMsE j ht.1 (le_trans ht.2 hβ1)) ?_
    rw [hcS, hcL]
    refine le_of_eq ?_
    ring
  exact swapDefect4D_le_of_slope_bound hχ hβ (4 * j + 7) hslope

end Defect

/-- **GATE 4.** For `A ≥ 0` and `0 ≤ α < 1`: the bound `A (4 j + 8)^12 α^j / (1 - α)` is at most
`1/80` at some `j`. -/
theorem exists_decBound_le {A α : ℝ} (hA : 0 ≤ A) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ j : ℕ, A * ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α)) ≤ 1 / 80 := by
  have h1 : 0 < 1 - α := by linarith
  have ha : |α| < 1 := by
    rw [abs_of_nonneg hα0]
    exact hα1
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 12 ha
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A * 8916100448256 / (1 - α) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (by positivity) h1.le
  have hK1 : 0 < K + 1 := by linarith
  have hε : (0 : ℝ) < 1 / (80 * (K + 1)) := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 12 * α ^ n ≤ 1 / (80 * (K + 1)) :=
    ht.eventually (eventually_le_nhds hε)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn, hn1⟩ : ∃ n : ℕ, n₀ ≤ n ∧ 1 ≤ n := ⟨max n₀ 1, le_max_left _ _, le_max_right _ _⟩
  have hx := hn₀ n hn
  refine ⟨n, ?_⟩
  have hLN : (4 * n + 8 : ℕ) ≤ 12 * n := by omega
  have hL : ((4 * n + 8 : ℕ) : ℝ) ≤ 12 * (n : ℝ) := by exact_mod_cast hLN
  have hL12 : ((4 * n + 8 : ℕ) : ℝ) ^ 12 ≤ 8916100448256 * (n : ℝ) ^ 12 := by
    calc ((4 * n + 8 : ℕ) : ℝ) ^ 12 ≤ (12 * (n : ℝ)) ^ 12 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hL 12
      _ = 8916100448256 * (n : ℝ) ^ 12 := by ring
  have han : 0 ≤ α ^ n := pow_nonneg hα0 _
  have hKeq : A * 8916100448256 = K * (1 - α) := by
    rw [hK, div_mul_cancel₀ _ h1.ne']
  have hstep1 : A * ((4 * n + 8 : ℕ) : ℝ) ^ 12 * α ^ n ≤
      A * 8916100448256 * ((n : ℝ) ^ 12 * α ^ n) := by
    have k3 := mul_le_mul_of_nonneg_right hL12 han
    have k4 := mul_le_mul_of_nonneg_left k3 hA
    nlinarith [k4]
  have hstep2 : A * 8916100448256 * ((n : ℝ) ^ 12 * α ^ n) ≤
      K * (1 - α) * (1 / (80 * (K + 1))) := by
    rw [hKeq]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg hK0 h1.le)
  have hstep3 : K * (1 - α) * (1 / (80 * (K + 1))) ≤ 1 / 80 * (1 - α) := by
    have h80 : (0 : ℝ) < 80 * (K + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ h80]
    nlinarith [mul_nonneg hK0 h1.le, h1.le]
  rw [← mul_div_assoc, div_le_iff₀ h1]
  linarith

/-- **CLOSING, THE COLD WINDOW OF SU(2) TO `241/2000`.** SU(2) with its fundamental character:
there is a side from which every coupling `0 ≤ β ≤ 241/2000` is cold. Where the plaquette term
is normalised to `[-1, 1]` the window ends at `0.241`; the window of the one-link row ends at
`π/24 = 0.1309`. A bounded window is not (UNB). -/
theorem su2_cold_window_le_241 :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ 241 / 2000 →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  obtain ⟨j, hj⟩ := exists_decBound_le (A := 241 / 2000 * 393216) (α := 9973 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨32 * (4 * j + 7 + 1), fun N hN β hβ hβ' ↦ ?_⟩
  have hside : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (4 * j + 7 + 1) ≤
      1 / 80 := by
    have h := swapDefect4D_le_decimated j hβ hβ'
    have hC : (0 : ℝ) ≤ 393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        ((9973 / 10000) ^ j / (1 - 9973 / 10000)) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 12))
        (div_nonneg (pow_nonneg (by norm_num) j) (by norm_num))
    have k2 := mul_le_mul_of_nonneg_right hβ' hC
    linarith
  have hfar := carrier_far su2GaugeCarrier β (N := 4 * j + 7 + 1) (by omega) hside (M := N) hN
  exact hfar.1.trans hside

#print axioms Aperanton.Measure.gibbs_mul_sweep
#print axioms Aperanton.Measure.eq_of_free_of_agree
#print axioms gibbs_wilson_eq_gibbs_decimated
#print axioms rangeOne_decimC
#print axioms decimated_cov_le
#print axioms abs_plaquette_shift_le_decimated
#print axioms abs_defectSlope_cons_le_decimated
#print axioms swapDefect4D_le_decimated
#print axioms exists_decBound_le
#print axioms su2_cold_window_le_241

end Aperanton.PerfectCoverDecimation4D
