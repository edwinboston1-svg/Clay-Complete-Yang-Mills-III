/-
  Aperanton/OneStepSlab4D.lean -- THE PLAQUETTES WITH A TIME SIDE, SLAB BY SLAB: WHICH PLAQUETTES
  CONTAIN A GIVEN LINK, AND THE INTEGRALS THAT A LINK READ BY ONE FACTOR KILLS.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), items 4 and 5 of its route; part of prediction S4.

  Part 1.  Which plaquettes contain a link.
    `linkIn_timeLink`: a plaquette containing a time link `(z, 0)` has a time side and the time
       of `z`.  `linkIn_spaceLink`: a plaquette containing a link of space `(z, ρ)` is a plaquette
       of space of the same time, or `(z, (0, ρ))`, or `(z - e₀, (0, ρ))`.
    `topLink`, `topLink_owner`: the top link of a plaquette with a time side lies in no other
       plaquette with a time side except the one directly above.
  Part 2.  `wX ρ X U = ∏_{Q ∈ X} ρ(U_Q)` and the kills.
    `integral_kill`: one plaquette of `X` has a link that no other plaquette of `X` contains and
       that `A` does not feel: `∫ A wX = 0` (for a symmetric central `ρ` of mean `0`).
    `integral_kill_top`, `integral_kill_above`, `integral_wX_eq_zero_of_two_slabs`.
    `integral_kill_cap`: the same with the private link in a cap `s(U_P)`.
  Part 3.  The leaf.  On a torus with even sides at least `4`, a nonempty set of at most three
    plaquettes of one slab has a plaquette with a time link in no other
    (`exists_private_timeLink`; the combinatorial core is `exists_leaf`, with no geometry).
    `integral_kill_leaf`.
  Part 4.  Only the tube survives over a cap.
    `integral_cap_eq_zero_of_lower_missing`, `integral_cap_eq_zero_of_upper_missing`.

  What is NOT in this module.  No coupling, no expansion, no bound.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepTube4D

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

/-! ## Part 1. Which plaquettes contain a link -/

section Classification

variable {N : Fin 4 → ℕ}

lemma unshift_shift (x : Site4D N) (μ : Fin 4) : unshiftSite4D (shiftSite4D x μ) μ = x :=
  (eq_unshiftSite4D_of_shiftSite4D_eq rfl).symm

lemma unshift_apply_ne (x : Site4D N) {μ ν : Fin 4} (h : ν ≠ μ) :
    unshiftSite4D x μ ν = x ν := by
  unfold unshiftSite4D
  exact Function.update_of_ne h _ _

lemma unshift_apply_same (x : Site4D N) (μ : Fin 4) : unshiftSite4D x μ μ = x μ - 1 := by
  unfold unshiftSite4D
  exact Function.update_self _ _ _

lemma zmod_sub_one_ne {n : ℕ} (hn : 2 ≤ n) (a : ZMod n) : a - 1 ≠ a := by
  intro h
  have h2 := zmod_add_one_ne hn (a - 1)
  apply h2
  rw [sub_add_cancel, h]

lemma zmod_sub_one_ne_add_one {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) : a - 1 ≠ a + 1 := by
  intro h
  have h2 := zmod_add_two_ne hn (a - 1)
  apply h2
  rw [sub_add_cancel, h]

/-- Two shifts never return (sides at least three). -/
lemma shift_shift_ne (hN : ∀ μ : Fin 4, 3 ≤ N μ) (x : Site4D N) (μ ν : Fin 4) :
    shiftSite4D (shiftSite4D x μ) ν ≠ x := by
  intro h
  have h1 := congrFun h ν
  rw [shift_apply_same] at h1
  by_cases hμν : ν = μ
  · subst hμν
    rw [shift_apply_same] at h1
    exact zmod_add_two_ne (hN ν) _ h1
  · rw [shift_apply_ne x hμν] at h1
    exact zmod_add_one_ne (by have := hN ν; omega) _ h1

lemma plaq_ext' {Q Q' : Plaquette4D N} (h1 : Q.1 = Q'.1) (ha : Q.2.1.1 = Q'.2.1.1)
    (hb : Q.2.1.2 = Q'.2.1.2) : Q = Q' :=
  Prod.ext h1 (Subtype.ext (Prod.ext ha hb))

lemma dir_ne_zero_of_tl {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) : Q.2.1.2 ≠ 0 := by
  have h := Q.2.2
  rw [hQ] at h
  exact ne_of_gt h

/-- A plaquette containing a time link has a time side and the time of the link. -/
lemma linkIn_timeLink {z : Site4D N} {Q : Plaquette4D N} (h : LinkIn (z, (0 : Fin 4)) Q) :
    Q.2.1.1 = 0 ∧ Q.1 0 = z 0 := by
  obtain ⟨σ, hσ, hp, hs⟩ := linkIn_cases h
  have hσ0 : (0 : Fin 4) < σ := Fin.pos_of_ne_zero hσ
  have hp2 : Q.2 = ⟨(0, σ), hσ0⟩ := by
    rw [hp]
    exact planeOf_of_lt hσ0
  refine ⟨by rw [hp2], ?_⟩
  rcases hs with h1 | h1
  · rw [h1]
  · rw [h1]
    exact unshift_apply_ne z (Ne.symm hσ)

/-- A plaquette containing a link of space `(z, ρ)` is a plaquette of space of the same time, or
has a time side, the direction `ρ`, and the base `z` or `z - e₀`. -/
lemma linkIn_spaceLink {z : Site4D N} {ρ : Fin 4} (hρ : ρ ≠ 0) {Q : Plaquette4D N}
    (h : LinkIn (z, ρ) Q) :
    (Q.2.1.1 ≠ 0 ∧ Q.1 0 = z 0) ∨
      (Q.2.1.1 = 0 ∧ Q.2.1.2 = ρ ∧ (Q.1 = z ∨ Q.1 = unshiftSite4D z 0)) := by
  obtain ⟨σ, hσ, hp, hs⟩ := linkIn_cases h
  by_cases hσ0 : σ = 0
  · subst hσ0
    right
    have hlt : (0 : Fin 4) < ρ := Fin.pos_of_ne_zero hρ
    have hp2 : Q.2 = ⟨(0, ρ), hlt⟩ := by
      rw [hp]
      exact planeOf_of_gt hlt
    exact ⟨by rw [hp2], by rw [hp2], hs⟩
  · left
    have h0 : Q.1 0 = z 0 := by
      rcases hs with h1 | h1
      · rw [h1]
      · rw [h1]
        exact unshift_apply_ne z (Ne.symm hσ0)
    refine ⟨?_, h0⟩
    rw [hp]
    unfold planeOf
    split_ifs with hlt
    · exact hρ
    · exact hσ0

/-- The two time links of a plaquette with a time side are at its two ends. -/
lemma ends_of_linkIn_timeLink {z : Site4D N} {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0)
    (h : LinkIn (z, (0 : Fin 4)) Q) : z = Q.1 ∨ z = shiftSite4D Q.1 Q.2.1.2 := by
  have hν := dir_ne_zero_of_tl hQ
  unfold LinkIn at h
  rcases h with h | h | h | h
  · left
    exact (congrArg Prod.fst h).symm
  · exact absurd (congrArg Prod.snd h) hν
  · right
    exact (congrArg Prod.fst h).symm
  · exact absurd (congrArg Prod.snd h) hν

/-- The top link of a plaquette with a time side. -/
def topLink (Q : Plaquette4D N) : Link4D N := (shiftSite4D Q.1 0, Q.2.1.2)

lemma linkIn_topLink {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) : LinkIn (topLink Q) Q := by
  unfold topLink LinkIn
  right
  left
  rw [hQ]

/-- The top link of a plaquette with a time side lies in no other plaquette with a time side
except the one directly above. -/
lemma topLink_owner {Q Q' : Plaquette4D N} (hQ : Q.2.1.1 = 0) (hQ' : Q'.2.1.1 = 0)
    (h : LinkIn (topLink Q) Q') :
    Q' = Q ∨ (Q'.1 = shiftSite4D Q.1 0 ∧ Q'.2.1.2 = Q.2.1.2) := by
  have hν : Q.2.1.2 ≠ 0 := dir_ne_zero_of_tl hQ
  rcases linkIn_spaceLink hν h with ⟨hsp, _⟩ | ⟨_, hdir, hsite⟩
  · exact absurd hQ' hsp
  · rcases hsite with h1 | h1
    · right
      exact ⟨h1, hdir⟩
    · left
      refine plaq_ext' ?_ (hQ'.trans hQ.symm) hdir
      rw [h1]
      exact unshift_shift Q.1 0

/-- A link of space `(z, ν)` lies in no plaquette of a set of plaquettes with a time side at the
times of `z` and one above, unless the set contains the side `(z, (0, ν))`. -/
lemma not_linkIn_spaceLink_of_side (hN0 : 3 ≤ N 0) {z : Site4D N} {ν : Fin 4}
    (hν : (0 : Fin 4) < ν) {X : Finset (Plaquette4D N)} (hX : ∀ Q ∈ X, Q.2.1.1 = 0)
    (htime : ∀ Q ∈ X, Q.1 0 = z 0 ∨ Q.1 0 = z 0 + 1)
    (hS : ((z, ⟨(0, ν), hν⟩) : Plaquette4D N) ∉ X) : ∀ Q' ∈ X, ¬ LinkIn (z, ν) Q' := by
  intro Q' hQ' hin
  rcases linkIn_spaceLink (ne_of_gt hν) hin with ⟨hsp, _⟩ | ⟨htl, hdir, hsite⟩
  · exact hsp (hX Q' hQ')
  · rcases hsite with h1 | h1
    · apply hS
      have e : Q' = (z, ⟨(0, ν), hν⟩) := plaq_ext' h1 htl hdir
      rw [← e]
      exact hQ'
    · have ht : Q'.1 0 = z 0 - 1 := by
        rw [h1]
        exact unshift_apply_same z 0
      rcases htime Q' hQ' with h2 | h2
      · exact zmod_sub_one_ne (by omega) (z 0) (ht.symm.trans h2)
      · exact zmod_sub_one_ne_add_one hN0 (z 0) (ht.symm.trans h2)

end Classification

/-! ## Part 2. The product over a set of plaquettes and the kills -/

section Kill

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The product of a function of the holonomies over a finite set of plaquettes. -/
def wX (ρ : G → ℝ) (X : Finset (Plaquette4D N)) (U : Link4D N → G) : ℝ :=
  ∏ Q ∈ X, ρ (plaquetteHolonomy4D U Q)

lemma continuous_wX {ρ : G → ℝ} (hρ : Continuous ρ) (X : Finset (Plaquette4D N)) :
    Continuous (wX ρ X) := by
  show Continuous (fun U : Link4D N → G ↦ ∏ Q ∈ X, ρ (plaquetteHolonomy4D U Q))
  exact continuous_finsetProd _ fun Q _ ↦ hρ.comp (continuous_plaquetteHolonomy4D G Q)

lemma noFeel_wX {ℓ : Link4D N} (ρ : G → ℝ) {X : Finset (Plaquette4D N)}
    (h : ∀ Q ∈ X, ¬ LinkIn ℓ Q) : NoFeel ℓ (wX ρ X) := by
  show NoFeel ℓ (fun U : Link4D N → G ↦ ∏ Q ∈ X, ρ (plaquetteHolonomy4D U Q))
  exact noFeel_prod X (fun Q U ↦ ρ (plaquetteHolonomy4D U Q))
    fun Q hQ ↦ noFeel_hol (h Q hQ) ρ

/-- **THE KILL.**  One plaquette of `X` has a link that no other plaquette of `X` contains and
that `A` does not feel: `∫ A ∏_{Q ∈ X} ρ(U_Q) = 0` for a symmetric central `ρ` of mean `0`. -/
theorem integral_kill (hN : ∀ μ : Fin 4, 2 ≤ N μ) {ρ : G → ℝ} (hρ : IsCentralSym ρ)
    (hρ0 : ∫ g : G, ρ g ∂(probHaar G) = 0) {X : Finset (Plaquette4D N)} {Q : Plaquette4D N}
    (hQ : Q ∈ X) {ℓ : Link4D N} (hℓ : LinkIn ℓ Q)
    (hpriv : ∀ Q' ∈ X, Q' ≠ Q → ¬ LinkIn ℓ Q')
    {A : (Link4D N → G) → ℝ} (hA : Continuous A) (hAn : NoFeel ℓ A) :
    ∫ U : Link4D N → G, A U * wX ρ X U ∂(linkHaar4D G N) = 0 := by
  classical
  have hW : Continuous (fun U : Link4D N → G ↦ A U * wX ρ (X.erase Q) U) :=
    hA.mul (continuous_wX hρ.cont _)
  have hWn : NoFeel ℓ (fun U : Link4D N → G ↦ A U * wX ρ (X.erase Q) U) :=
    hAn.mul (noFeel_wX ρ fun Q' hQ' ↦
      hpriv Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ'))
  have h0 := integral_eq_zero_of_private hN hρ hρ0 hℓ hW hWn
  refine (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)).trans h0
  show A U * wX ρ X U = ρ (plaquetteHolonomy4D U Q) * (A U * wX ρ (X.erase Q) U)
  unfold wX
  rw [← Finset.mul_prod_erase X (fun Q' ↦ ρ (plaquetteHolonomy4D U Q')) hQ]
  ring

/-- The kill by a top link. -/
theorem integral_kill_top (hN : ∀ μ : Fin 4, 2 ≤ N μ) {ρ : G → ℝ} (hρ : IsCentralSym ρ)
    (hρ0 : ∫ g : G, ρ g ∂(probHaar G) = 0) {X : Finset (Plaquette4D N)}
    (hX : ∀ Q ∈ X, Q.2.1.1 = 0) {Q : Plaquette4D N} (hQ : Q ∈ X)
    (hup : ∀ Q' ∈ X, Q'.1 0 ≠ Q.1 0 + 1)
    {A : (Link4D N → G) → ℝ} (hA : Continuous A) (hAn : NoFeel (topLink Q) A) :
    ∫ U : Link4D N → G, A U * wX ρ X U ∂(linkHaar4D G N) = 0 :=
  integral_kill hN hρ hρ0 hQ (linkIn_topLink (hX Q hQ)) (fun Q' hQ' hne hin ↦ by
    rcases topLink_owner (hX Q hQ) (hX Q' hQ') hin with h | ⟨h, _⟩
    · exact hne h
    · exact hup Q' hQ' (by rw [h]; exact shift_apply_same Q.1 0)) hA hAn

/-- The kill by the top link of a plaquette whose plaquette above is not in the set. -/
theorem integral_kill_above (hN : ∀ μ : Fin 4, 2 ≤ N μ) {ρ : G → ℝ} (hρ : IsCentralSym ρ)
    (hρ0 : ∫ g : G, ρ g ∂(probHaar G) = 0) {X : Finset (Plaquette4D N)}
    (hX : ∀ Q ∈ X, Q.2.1.1 = 0) {S : Plaquette4D N} (hS : S ∈ X)
    (habove : ((shiftSite4D S.1 0, S.2) : Plaquette4D N) ∉ X)
    {A : (Link4D N → G) → ℝ} (hA : Continuous A) (hAn : NoFeel (topLink S) A) :
    ∫ U : Link4D N → G, A U * wX ρ X U ∂(linkHaar4D G N) = 0 :=
  integral_kill hN hρ hρ0 hS (linkIn_topLink (hX S hS)) (fun Q' hQ' hne hin ↦ by
    rcases topLink_owner (hX S hS) (hX Q' hQ') hin with h | ⟨h, hd⟩
    · exact hne h
    · apply habove
      have e : Q' = (shiftSite4D S.1 0, S.2) :=
        plaq_ext' h ((hX Q' hQ').trans (hX S hS).symm) hd
      rw [← e]
      exact hQ') hA hAn

/-- A nonempty set of plaquettes with a time side in two neighbouring slabs, against a function
that does not feel the links of space of the two times above: the integral is `0`. -/
theorem integral_wX_eq_zero_of_two_slabs (hN : ∀ μ : Fin 4, 2 ≤ N μ) (hN0 : 3 ≤ N 0)
    {ρ : G → ℝ} (hρ : IsCentralSym ρ) (hρ0 : ∫ g : G, ρ g ∂(probHaar G) = 0)
    {X : Finset (Plaquette4D N)} (hX : ∀ Q ∈ X, Q.2.1.1 = 0) (t : ZMod (N 0))
    (htime : ∀ Q ∈ X, Q.1 0 = t ∨ Q.1 0 = t + 1) (hne : X.Nonempty)
    {A : (Link4D N → G) → ℝ} (hA : Continuous A)
    (hAn : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → (ℓ.1 0 = t + 1 ∨ ℓ.1 0 = t + 1 + 1) → NoFeel ℓ A) :
    ∫ U : Link4D N → G, A U * wX ρ X U ∂(linkHaar4D G N) = 0 := by
  by_cases h1 : ∃ Q ∈ X, Q.1 0 = t + 1
  · obtain ⟨Q, hQ, hQt⟩ := h1
    refine integral_kill_top hN hρ hρ0 hX hQ (fun Q' hQ' ↦ ?_) hA
      (hAn (topLink Q) (dir_ne_zero_of_tl (hX Q hQ)) (Or.inr ?_))
    · rw [hQt]
      rcases htime Q' hQ' with h | h
      · rw [h]
        exact (zmod_add_two_ne hN0 t).symm
      · rw [h]
        exact (zmod_add_one_ne (by omega) (t + 1)).symm
    · show shiftSite4D Q.1 0 0 = t + 1 + 1
      rw [shift_apply_same, hQt]
  · obtain ⟨Q, hQ⟩ := hne
    have hall : ∀ Q' ∈ X, Q'.1 0 = t := fun Q' hQ' ↦
      (htime Q' hQ').resolve_right fun h ↦ h1 ⟨Q', hQ', h⟩
    refine integral_kill_top hN hρ hρ0 hX hQ (fun Q' hQ' ↦ ?_) hA
      (hAn (topLink Q) (dir_ne_zero_of_tl (hX Q hQ)) (Or.inl ?_))
    · rw [hall Q' hQ', hall Q hQ]
      exact (zmod_add_one_ne (by omega) t).symm
    · show shiftSite4D Q.1 0 0 = t + 1
      rw [shift_apply_same, hall Q hQ]

/-- The kill with the private link in a cap. -/
theorem integral_kill_cap (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) {ρ : G → ℝ} (hρc : Continuous ρ)
    {P : Plaquette4D N} {ℓ : Link4D N} (hℓ : LinkIn ℓ P) {X : Finset (Plaquette4D N)}
    (hX : ∀ Q' ∈ X, ¬ LinkIn ℓ Q') {B : (Link4D N → G) → ℝ} (hB : Continuous B)
    (hBn : NoFeel ℓ B) :
    ∫ U : Link4D N → G, s (plaquetteHolonomy4D U P) * B U * wX ρ X U ∂(linkHaar4D G N) = 0 := by
  have hW : Continuous (fun U : Link4D N → G ↦ B U * wX ρ X U) := hB.mul (continuous_wX hρc X)
  have hWn : NoFeel ℓ (fun U : Link4D N → G ↦ B U * wX ρ X U) := hBn.mul (noFeel_wX ρ hX)
  have h0 := integral_eq_zero_of_private hN hs hs0 hℓ hW hWn
  refine (integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)).trans h0
  show s (plaquetteHolonomy4D U P) * B U * wX ρ X U =
    s (plaquetteHolonomy4D U P) * (B U * wX ρ X U)
  ring

end Kill

/-! ## Part 3. The leaf -/

section Leaf

/-- **THE COMBINATORIAL CORE.**  Two labels that together determine the element: a nonempty set of
at most three elements has an element one of whose labels is shared with no other. -/
lemma exists_leaf {α β : Type*} (a b : α → β) (Y : Finset α)
    (hinj : ∀ x ∈ Y, ∀ y ∈ Y, a x = a y → b x = b y → x = y) (hne : Y.Nonempty)
    (hcard : Y.card ≤ 3) :
    ∃ x ∈ Y, (∀ y ∈ Y, y ≠ x → a y ≠ a x) ∨ (∀ y ∈ Y, y ≠ x → b y ≠ b x) := by
  classical
  by_contra hcon
  have key : ∀ x ∈ Y, (∃ y ∈ Y, y ≠ x ∧ a y = a x) ∧ (∃ y ∈ Y, y ≠ x ∧ b y = b x) := by
    intro x hx
    constructor
    · by_contra h
      exact hcon ⟨x, hx, Or.inl fun y hy hne hay ↦ h ⟨y, hy, hne, hay⟩⟩
    · by_contra h
      exact hcon ⟨x, hx, Or.inr fun y hy hne hby ↦ h ⟨y, hy, hne, hby⟩⟩
  obtain ⟨q1, h1⟩ := hne
  obtain ⟨⟨q3, h3, n31, a31⟩, ⟨q2, h2, n21, b21⟩⟩ := key q1 h1
  have n23 : q2 ≠ q3 := fun e ↦ n21 (hinj q2 h2 q1 h1 (by rw [e]; exact a31) b21)
  have hsub : ({q1, q2, q3} : Finset α) ⊆ Y := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hc3 : ({q1, q2, q3} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [n21.symm, n31.symm]),
      Finset.card_insert_of_notMem (by simp [n23]), Finset.card_singleton]
  have hY : ({q1, q2, q3} : Finset α) = Y :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; exact hcard)
  obtain ⟨⟨q, hq, nq2, aq2⟩, _⟩ := key q2 h2
  rw [← hY] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact n21 (hinj q2 h2 q h1 aq2.symm b21)
  · exact nq2 rfl
  · exact n21 (hinj q2 h2 q1 h1 (aq2.symm.trans a31) b21)

variable {N : Fin 4 → ℕ}

/-- The parity of a site of a torus with even sides. -/
def par (hev : ∀ μ : Fin 4, 2 ∣ N μ) (x : Site4D N) : ZMod 2 :=
  ∑ μ : Fin 4, ZMod.castHom (hev μ) (ZMod 2) (x μ)

lemma par_shift (hev : ∀ μ : Fin 4, 2 ∣ N μ) (x : Site4D N) (μ : Fin 4) :
    par hev (shiftSite4D x μ) = par hev x + 1 := by
  classical
  unfold par
  have h1 : ∀ ν : Fin 4, ZMod.castHom (hev ν) (ZMod 2) (shiftSite4D x μ ν) =
      ZMod.castHom (hev ν) (ZMod 2) (x ν) + (if ν = μ then 1 else 0) := by
    intro ν
    by_cases h : ν = μ
    · subst h
      rw [shift_apply_same, map_add, map_one]
      simp only [↓reduceIte]
    · rw [shift_apply_ne x h]
      simp only [h, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl fun ν _ ↦ h1 ν, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ μ]
  simp

lemma zmod2_eq_one_of_ne_zero {p : ZMod 2} (h : p ≠ 0) : p = 1 := by
  revert p
  decide

/-- The end of even parity of a plaquette with a time side. -/
def evS (hev : ∀ μ : Fin 4, 2 ∣ N μ) (Q : Plaquette4D N) : Site4D N :=
  if par hev Q.1 = 0 then Q.1 else shiftSite4D Q.1 Q.2.1.2

/-- The end of odd parity. -/
def odS (hev : ∀ μ : Fin 4, 2 ∣ N μ) (Q : Plaquette4D N) : Site4D N :=
  if par hev Q.1 = 0 then shiftSite4D Q.1 Q.2.1.2 else Q.1

lemma par_evS (hev : ∀ μ : Fin 4, 2 ∣ N μ) (Q : Plaquette4D N) : par hev (evS hev Q) = 0 := by
  unfold evS
  split_ifs with h
  · exact h
  · rw [par_shift, zmod2_eq_one_of_ne_zero h]
    decide

lemma par_odS (hev : ∀ μ : Fin 4, 2 ∣ N μ) (Q : Plaquette4D N) : par hev (odS hev Q) = 1 := by
  unfold odS
  split_ifs with h
  · rw [par_shift, h, zero_add]
  · exact zmod2_eq_one_of_ne_zero h

lemma evS_time (hev : ∀ μ : Fin 4, 2 ∣ N μ) {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) :
    evS hev Q 0 = Q.1 0 := by
  unfold evS
  split_ifs
  · rfl
  · exact shift_apply_ne Q.1 (Ne.symm (dir_ne_zero_of_tl hQ))

lemma odS_time (hev : ∀ μ : Fin 4, 2 ∣ N μ) {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) :
    odS hev Q 0 = Q.1 0 := by
  unfold odS
  split_ifs
  · exact shift_apply_ne Q.1 (Ne.symm (dir_ne_zero_of_tl hQ))
  · rfl

lemma linkIn_base {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) : LinkIn (Q.1, (0 : Fin 4)) Q := by
  unfold LinkIn
  left
  rw [hQ]

lemma linkIn_far {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) :
    LinkIn (shiftSite4D Q.1 Q.2.1.2, (0 : Fin 4)) Q := by
  unfold LinkIn
  right
  right
  left
  rw [hQ]

lemma linkIn_evS (hev : ∀ μ : Fin 4, 2 ∣ N μ) {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) :
    LinkIn (evS hev Q, (0 : Fin 4)) Q := by
  unfold evS
  split_ifs
  · exact linkIn_base hQ
  · exact linkIn_far hQ

lemma linkIn_odS (hev : ∀ μ : Fin 4, 2 ∣ N μ) {Q : Plaquette4D N} (hQ : Q.2.1.1 = 0) :
    LinkIn (odS hev Q, (0 : Fin 4)) Q := by
  unfold odS
  split_ifs
  · exact linkIn_far hQ
  · exact linkIn_base hQ

/-- A site with a time link in a plaquette with a time side is its even end or its odd end,
according to its parity. -/
lemma eq_evS_or_odS (hev : ∀ μ : Fin 4, 2 ∣ N μ) {z : Site4D N} {Q : Plaquette4D N}
    (hQ : Q.2.1.1 = 0) (h : LinkIn (z, (0 : Fin 4)) Q) :
    (par hev z = 0 → z = evS hev Q) ∧ (par hev z = 1 → z = odS hev Q) := by
  have hne10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases ends_of_linkIn_timeLink hQ h with h1 | h1
  · subst h1
    constructor
    · intro hp
      unfold evS
      simp only [hp, ↓reduceIte]
    · intro hp
      unfold odS
      simp only [hp, hne10, ↓reduceIte]
  · subst h1
    constructor
    · intro hp
      unfold evS
      rw [par_shift] at hp
      have hq : par hev Q.1 ≠ 0 := by
        intro h0
        rw [h0, zero_add] at hp
        exact hne10 hp
      simp only [hq, ↓reduceIte]
    · intro hp
      unfold odS
      rw [par_shift] at hp
      have hq : par hev Q.1 = 0 := by
        have h2 : par hev Q.1 + 1 = 0 + 1 := by rw [zero_add]; exact hp
        exact add_right_cancel h2
      simp only [hq, ↓reduceIte]

/-- The two ends determine a plaquette with a time side (sides at least three). -/
lemma eq_of_evS_odS (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {Q Q' : Plaquette4D N} (hQ : Q.2.1.1 = 0) (hQ' : Q'.2.1.1 = 0)
    (he : evS hev Q = evS hev Q') (ho : odS hev Q = odS hev Q') : Q = Q' := by
  have hne10 : (1 : ZMod 2) ≠ 0 := by decide
  have key : Q.1 = Q'.1 ∧ shiftSite4D Q.1 Q.2.1.2 = shiftSite4D Q'.1 Q'.2.1.2 := by
    unfold evS at he
    unfold odS at ho
    by_cases h : par hev Q.1 = 0
    · by_cases h' : par hev Q'.1 = 0
      · simp only [h, h', ↓reduceIte] at he ho
        exact ⟨he, ho⟩
      · simp only [h, h', ↓reduceIte] at he ho
        exfalso
        rw [← ho] at he
        exact shift_shift_ne hN Q.1 Q.2.1.2 Q'.2.1.2 he.symm
    · by_cases h' : par hev Q'.1 = 0
      · simp only [h, h', ↓reduceIte] at he ho
        exfalso
        rw [← he] at ho
        exact shift_shift_ne hN Q.1 Q.2.1.2 Q'.2.1.2 ho.symm
      · simp only [h, h', ↓reduceIte] at he ho
        exact ⟨ho, he⟩
  obtain ⟨hb, hsh⟩ := key
  refine plaq_ext' hb (hQ.trans hQ'.symm) ?_
  by_contra hne
  rw [hb] at hsh
  have h1 := congrFun hsh Q.2.1.2
  rw [shift_apply_same, shift_apply_ne Q'.1 hne] at h1
  exact zmod_add_one_ne (by have := hN Q.2.1.2; omega) _ h1

variable [∀ μ, NeZero (N μ)]

/-- **THE LEAF.**  On a torus with even sides at least four, a nonempty set of at most three
plaquettes with a time side has a plaquette one of whose time links lies in no other. -/
lemma exists_private_timeLink (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {Y : Finset (Plaquette4D N)} (hY : ∀ Q ∈ Y, Q.2.1.1 = 0) (hne : Y.Nonempty)
    (hcard : Y.card ≤ 3) :
    ∃ Q ∈ Y, ∃ z : Site4D N, z 0 = Q.1 0 ∧ LinkIn (z, (0 : Fin 4)) Q ∧
      ∀ Q' ∈ Y, Q' ≠ Q → ¬ LinkIn (z, (0 : Fin 4)) Q' := by
  classical
  have hne10 : (1 : ZMod 2) ≠ 0 := by decide
  obtain ⟨Q, hQ, hleaf⟩ := exists_leaf (evS hev) (odS hev) Y
    (fun x hx y hy he ho ↦ eq_of_evS_odS hN hev (hY x hx) (hY y hy) he ho) hne hcard
  rcases hleaf with h | h
  · refine ⟨Q, hQ, evS hev Q, evS_time hev (hY Q hQ), linkIn_evS hev (hY Q hQ), ?_⟩
    intro Q' hQ' hne' hin
    exact h Q' hQ' hne' ((eq_evS_or_odS hev (hY Q' hQ') hin).1 (par_evS hev Q)).symm
  · refine ⟨Q, hQ, odS hev Q, odS_time hev (hY Q hQ), linkIn_odS hev (hY Q hQ), ?_⟩
    intro Q' hQ' hne' hin
    exact h Q' hQ' hne' ((eq_evS_or_odS hev (hY Q' hQ') hin).2 (par_odS hev Q)).symm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE KILL BY A LEAF.**  If the plaquettes of `X` in one slab are at least one and at most
three, and `A` does not feel the time links of that slab, then `∫ A ∏_{Q ∈ X} ρ(U_Q) = 0`. -/
theorem integral_kill_leaf (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {ρ : G → ℝ} (hρ : IsCentralSym ρ) (hρ0 : ∫ g : G, ρ g ∂(probHaar G) = 0)
    {X : Finset (Plaquette4D N)} (hX : ∀ Q ∈ X, Q.2.1.1 = 0) (t : ZMod (N 0))
    (hne : (X.filter fun Q ↦ Q.1 0 = t).Nonempty)
    (hcard : (X.filter fun Q ↦ Q.1 0 = t).card ≤ 3)
    {A : (Link4D N → G) → ℝ} (hA : Continuous A)
    (hAn : ∀ z : Site4D N, z 0 = t → NoFeel (z, (0 : Fin 4)) A) :
    ∫ U : Link4D N → G, A U * wX ρ X U ∂(linkHaar4D G N) = 0 := by
  classical
  obtain ⟨Q, hQY, z, hz, hin, hpriv⟩ := exists_private_timeLink hN hev
    (Y := X.filter fun Q ↦ Q.1 0 = t)
    (fun Q hQ ↦ hX Q (Finset.mem_of_mem_filter Q hQ)) hne hcard
  have hQX : Q ∈ X := Finset.mem_of_mem_filter Q hQY
  have hQt : Q.1 0 = t := (Finset.mem_filter.mp hQY).2
  refine integral_kill (fun μ ↦ by have := hN μ; omega) hρ hρ0 hQX hin
    (fun Q' hQ' hne' hin' ↦ ?_) hA (hAn z (hz.trans hQt))
  by_cases ht : Q'.1 0 = t
  · exact hpriv Q' (Finset.mem_filter.mpr ⟨hQ', ht⟩) hne' hin'
  · exact ht ((linkIn_timeLink hin').2.trans (hz.trans hQt))

end Leaf

/-! ## Part 4. Only the tube survives over a cap -/

section TubeOnly

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **A SIDE OF THE LOWER LAYER IS MISSING: THE INTEGRAL IS ZERO.**  The link of the cap under the
missing side is read by the cap only. -/
theorem integral_cap_eq_zero_of_lower_missing (hN : ∀ μ : Fin 4, 3 ≤ N μ) {s ρ : G → ℝ}
    (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (hρc : Continuous ρ)
    (x : Site4D N) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    {X : Finset (Plaquette4D N)} (hX : ∀ Q ∈ X, Q.2.1.1 = 0)
    (htime : ∀ Q ∈ X, Q.1 0 = x 0 ∨ Q.1 0 = x 0 + 1)
    {S : Plaquette4D N} (hS : S ∈ tubeSides x i j hi hij) (hSX : S ∉ X)
    {B : (Link4D N → G) → ℝ} (hB : Continuous B)
    (hBn : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → ℓ.1 0 = x 0 → NoFeel ℓ B) :
    ∫ U : Link4D N → G,
      s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) * B U * wX ρ X U ∂(linkHaar4D G N) = 0 := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  have hi0 : i ≠ 0 := ne_of_gt hi
  have hj0 : j ≠ 0 := ne_of_gt (hi.trans hij)
  have txi : shiftSite4D x i 0 = x 0 := shift_apply_ne x (Ne.symm hi0)
  have txj : shiftSite4D x j 0 = x 0 := shift_apply_ne x (Ne.symm hj0)
  unfold tubeSides at hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · exact integral_kill_cap hN2 hs hs0 hρc (linkIn_first (x, ⟨(i, j), hij⟩))
      (not_linkIn_spaceLink_of_side (hN 0) hi hX htime hSX) hB (hBn (x, i) hi0 rfl)
  · exact integral_kill_cap hN2 hs hs0 hρc (linkIn_second (x, ⟨(i, j), hij⟩))
      (not_linkIn_spaceLink_of_side (hN 0) (hi.trans hij) hX
        (fun Q hQ ↦ by rw [txi]; exact htime Q hQ) hSX) hB (hBn (shiftSite4D x i, j) hj0 txi)
  · exact integral_kill_cap hN2 hs hs0 hρc (linkIn_third (x, ⟨(i, j), hij⟩))
      (not_linkIn_spaceLink_of_side (hN 0) hi hX
        (fun Q hQ ↦ by rw [txj]; exact htime Q hQ) hSX) hB (hBn (shiftSite4D x j, i) hi0 txj)
  · exact integral_kill_cap hN2 hs hs0 hρc (linkIn_fourth (x, ⟨(i, j), hij⟩))
      (not_linkIn_spaceLink_of_side (hN 0) (hi.trans hij) hX htime hSX) hB
      (hBn (x, j) hj0 rfl)

/-- **THE LOWER LAYER IS THERE AND A SIDE OF THE UPPER LAYER IS MISSING: THE INTEGRAL IS ZERO.**
The top link of the lower side under the missing one is read by that lower side only. -/
theorem integral_cap_eq_zero_of_upper_missing (hN : ∀ μ : Fin 4, 3 ≤ N μ) {s ρ : G → ℝ}
    (hsc : Continuous s) (hρ : IsCentralSym ρ) (hρ0 : ∫ g : G, ρ g ∂(probHaar G) = 0)
    (x : Site4D N) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j)
    {X : Finset (Plaquette4D N)} (hX : ∀ Q ∈ X, Q.2.1.1 = 0)
    (hlow : tubeSides x i j hi hij ⊆ X)
    {S' : Plaquette4D N} (hS' : S' ∈ tubeSides (shiftSite4D x 0) i j hi hij) (hS'X : S' ∉ X)
    {B : (Link4D N → G) → ℝ} (hB : Continuous B)
    (hBn : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → ℓ.1 0 = x 0 + 1 → NoFeel ℓ B) :
    ∫ U : Link4D N → G,
      s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) * B U * wX ρ X U ∂(linkHaar4D G N) = 0 := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN μ; omega
  have hi0 : i ≠ 0 := ne_of_gt hi
  have hj0 : j ≠ 0 := ne_of_gt (hi.trans hij)
  have tx0 : shiftSite4D x 0 0 = x 0 + 1 := shift_apply_same x 0
  -- the cap times `B` does not feel a link of space one step up
  have hA : Continuous (fun U : Link4D N → G ↦
      s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) * B U) :=
    (hsc.comp (continuous_plaquetteHolonomy4D G _)).mul hB
  have hAn : ∀ ℓ : Link4D N, ℓ.2 ≠ 0 → ℓ.1 0 = x 0 + 1 → NoFeel ℓ (fun U : Link4D N → G ↦
      s (plaquetteHolonomy4D U (x, ⟨(i, j), hij⟩)) * B U) := by
    intro ℓ hd ht
    refine (noFeel_hol (fun hin ↦ ?_) s).mul (hBn ℓ hd ht)
    obtain ⟨z, ρ'⟩ := ℓ
    rcases linkIn_spaceLink hd hin with ⟨_, h0⟩ | ⟨htl, _, _⟩
    · have h1 : x 0 = x 0 + 1 := h0.trans ht
      exact zmod_add_one_ne (hN2 0) (x 0) h1.symm
    · exact hi0 htl
  have hmem1 : ((x, ⟨(0, i), hi⟩) : Plaquette4D N) ∈ X := hlow (by simp [tubeSides])
  have hmem2 : ((shiftSite4D x i, ⟨(0, j), hi.trans hij⟩) : Plaquette4D N) ∈ X :=
    hlow (by simp [tubeSides])
  have hmem3 : ((shiftSite4D x j, ⟨(0, i), hi⟩) : Plaquette4D N) ∈ X :=
    hlow (by simp [tubeSides])
  have hmem4 : ((x, ⟨(0, j), hi.trans hij⟩) : Plaquette4D N) ∈ X := hlow (by simp [tubeSides])
  unfold tubeSides at hS'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS'
  rcases hS' with rfl | rfl | rfl | rfl
  · exact integral_kill_above hN2 hρ hρ0 hX hmem1 hS'X hA
      (hAn (topLink (x, ⟨(0, i), hi⟩)) hi0 tx0)
  · refine integral_kill_above hN2 hρ hρ0 hX hmem2 ?_ hA
      (hAn (topLink (shiftSite4D x i, ⟨(0, j), hi.trans hij⟩)) hj0 ?_)
    · show ((shiftSite4D (shiftSite4D x i) 0, ⟨(0, j), hi.trans hij⟩) : Plaquette4D N) ∉ X
      rw [shiftSite4D_comm x hi0]
      exact hS'X
    · show shiftSite4D (shiftSite4D x i) 0 0 = x 0 + 1
      rw [shift_apply_same, shift_apply_ne x (Ne.symm hi0)]
  · refine integral_kill_above hN2 hρ hρ0 hX hmem3 ?_ hA
      (hAn (topLink (shiftSite4D x j, ⟨(0, i), hi⟩)) hi0 ?_)
    · show ((shiftSite4D (shiftSite4D x j) 0, ⟨(0, i), hi⟩) : Plaquette4D N) ∉ X
      rw [shiftSite4D_comm x hj0]
      exact hS'X
    · show shiftSite4D (shiftSite4D x j) 0 0 = x 0 + 1
      rw [shift_apply_same, shift_apply_ne x (Ne.symm hj0)]
  · exact integral_kill_above hN2 hρ hρ0 hX hmem4 hS'X hA
      (hAn (topLink (x, ⟨(0, j), hi.trans hij⟩)) hj0 tx0)

end TubeOnly

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.integral_kill
#print axioms Aperanton.OneStep4D.exists_leaf
#print axioms Aperanton.OneStep4D.integral_kill_leaf
#print axioms Aperanton.OneStep4D.integral_wX_eq_zero_of_two_slabs
#print axioms Aperanton.OneStep4D.integral_cap_eq_zero_of_lower_missing
#print axioms Aperanton.OneStep4D.integral_cap_eq_zero_of_upper_missing
