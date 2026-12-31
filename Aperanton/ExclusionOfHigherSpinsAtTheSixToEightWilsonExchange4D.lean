import Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

/-!
# Binary spin support at a distance-four Wilson exchange

At either degree six or eight use the actual positive links including
wraps. A lost edge and a doubled edge require four distinct exits.
Each far endpoint of an exit needs another link, and the far endpoints
are distinct. The argument works whenever the two degrees total at
most sixteen and the binary slot loses at least one unit.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero spinChar_conj spinChar_inv)
open private oneSpin spin_symm one_join physical_invariant side_no_loop touches
  separates_bonds scalar_eigen from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private atSite continuous_leaf_kernel leaf_swap Dir inc bond nextSite opp face_out at_bond
  bond_ne two_steps three_steps different_bonds forward has_next active active_mem shift_plus from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "Γ" => (Site3D Λ → SU2Group)
local notation "ν₃" => siteHaar3D SU2Group Λ
local notation "μH" => probHaar SU2Group
local notation "E" => Link3D Λ
local notation "V₃" => Site3D Λ

private lemma rotate (k : ℕ) (a b : SU2Group) : spinChar k (a*b) = spinChar k (b*a) := by
  simpa only [← mul_assoc, mul_inv_cancel_right] using spinChar_conj k a (b*a)

private lemma one_slot (k : ℕ) (z : V₃) (e : E) (h : touches z e) (X Y : Ω) (τ : Γ) :
    ∃ A, ∀ u, oneSpin k (gauge3D τ (gauge3D (atSite z u) X) e) (Y e) =
      oneSpin k u A := by
  let j := shiftSite3D e.1 e.2
  have hj : e.1 ≠ j := side_no_loop e.1 e.2
  rcases h with rfl | hz
  · refine ⟨(X e * (τ j)⁻¹ * (Y e)⁻¹ * τ e.1)⁻¹, fun u ↦ ?_⟩
    have hj' : e.1 ≠ shiftSite3D e.1 e.2 := hj
    simp only [gauge3D, atSite, ite_true, ite_eq_right hj', inv_one, mul_one, oneSpin,
      inv_inv, mul_assoc]
    rw [rotate k (τ e.1)]
    simp only [j, mul_assoc]
  · refine ⟨(τ j)⁻¹ * (Y e)⁻¹ * (τ e.1 * X e), fun u ↦ ?_⟩
    have hj' : shiftSite3D e.1 e.2 ≠ e.1 := hj.symm
    subst z
    simp only [gauge3D, atSite, ite_true, ite_eq_right hj', one_mul, oneSpin]
    rw [show τ e.1 * (X e * u⁻¹) * (τ (shiftSite3D e.1 e.2))⁻¹ * (Y e)⁻¹ =
      (τ e.1 * X e) * (u⁻¹ * ((τ j)⁻¹ * (Y e)⁻¹)) by simp [j,mul_assoc]]
    rw [rotate k (τ e.1 * X e), mul_assoc, ← spinChar_inv k (u⁻¹ * _)]
    simp only [mul_inv_rev, inv_inv]
    rw [rotate k _ u]

set_option maxHeartbeats 2400000 in
-- Integrate the two incident matrix factors in both endpoint orientations.
/-- Bivalent fusion on either orientation of each bond. The two gauge
integrals use the same field before conditioning on any measured link. -/
theorem physicalBlock_unequal (m : Pattern) (z : V₃) (a b : E)
    (hab : a ≠ b) (ha : touches z a) (hb : touches z b)
    (hk : (m a : ℕ) ≠ (m b : ℕ))
    (hn : ∀ c, c ≠ a → c ≠ b → touches z c → (m c : ℕ) = 0)
    (X Y : Ω) : physicalBlock m X Y = 0 := by
  let G := fun (u : SU2Group) (τ : Γ) ↦ gauge3D τ (gauge3D (atSite z u) X)
  have hz (τ : Γ) : (∫ u, blockKernel m (G u τ) Y ∂μH) = 0 := by
    obtain ⟨A,hA⟩ := one_slot (m a) z a ha X Y τ
    obtain ⟨B,hB⟩ := one_slot (m b) z b hb X Y τ
    let C := ∏ c ∈ (Finset.univ.erase a).erase b, oneSpin (m c) (gauge3D τ X c) (Y c)
    have fac (u : SU2Group) : blockKernel m (G u τ) Y =
        oneSpin (m a) A u * oneSpin (m b) u B * C := by
      unfold blockKernel
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        ← mul_assoc, show oneSpin (m a) (G u τ a) (Y a) = _ from hA u,
        show oneSpin (m b) (G u τ b) (Y b) = _ from hB u, spin_symm _ u A]
      refine congrArg (fun x : ℝ ↦ oneSpin (m a) A u * oneSpin (m b) u B * x) ?_
      refine Finset.prod_congr rfl fun c hc' ↦ ?_
      obtain ⟨hcb,hc'⟩ := Finset.mem_erase.mp hc'
      by_cases h : touches z c
      · rw [hn c (Finset.mem_erase.mp hc').1 hcb h]
        simp [oneSpin,spinChar_zero]
      · have h₁ : z ≠ c.1 := fun ht ↦ h (Or.inl ht)
        have h₂ : z ≠ shiftSite3D c.1 c.2 := fun ht ↦ h (Or.inr ht)
        simp [G,gauge3D,atSite,h₁,h₂]
    have eq : (∫ u, blockKernel m (G u τ) Y ∂μH) =
        ∫ u, oneSpin (m a) A u * oneSpin (m b) u B * C ∂μH :=
      integral_congr_ae (Filter.Eventually.of_forall fac)
    refine eq.trans ?_
    rw [integral_mul_const,one_join,ite_eq_right hk,zero_mul]
  refine leaf_swap (fun u τ ↦ blockKernel m (G u τ) Y) (physicalBlock m X Y)
    (continuous_leaf_kernel m z X Y) ?_ hz
  intro u
  change physicalBlock m (gauge3D (atSite z u) X) Y = physicalBlock m X Y
  exact physical_invariant m (atSite z u) X Y

private lemma other_two {m n : Pattern} (h : actualCell m n ≠ 0)
    {z : V₃} {e : E} (ht : touches z e) (he : 2 ≤ (m e : ℕ)) :
    2 ≤ ∑ a ∈ Finset.univ.erase e, if touches z a then (m a : ℕ) else 0 := by
  have hz : (m e : ℕ) ≠ 0 := by omega
  obtain ⟨b,hb,hne,hbt⟩ := has_next h z e (active_mem.mpr hz) ht
  have hm := active_mem.mp hb
  let f (a : E) := if touches z a then (m a : ℕ) else 0
  have hb' : b ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  change 2 ≤ ∑ a ∈ Finset.univ.erase e, f a
  rw [← Finset.add_sum_erase _ _ hb']
  by_contra! hs
  have hv : f b = (m b : ℕ) := ite_eq_left hbt
  have hk : (m e : ℕ) ≠ (m b : ℕ) := by omega
  have hu (c : E) (hc : c ≠ e) (hd : c ≠ b) (ht' : touches z c) : (m c : ℕ) = 0 := by
    have hl : c ∈ (Finset.univ.erase e).erase b :=
      Finset.mem_erase.mpr ⟨hd, Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩⟩
    have hu := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hl
    rw [show f c = (m c : ℕ) from ite_eq_left ht'] at hu
    omega
  exact h (by simp [actualCell,source,physicalBlock_unequal m z e b hne.symm ht hbt hk hu])

private lemma away {m n : Pattern} (h : actualCell m n ≠ 0) (e : E)
    (he : (m e : ℕ) ≠ 0) :
    ∃ c, (m c : ℕ) ≠ 0 ∧ ¬ touches e.1 c ∧ ¬ touches (shiftSite3D e.1 e.2) c := by
  obtain ⟨x,i⟩ := e
  let a : Dir := (i,true)
  let y := nextSite x a
  have ha : bond x a ∈ active m := active_mem.mpr he
  obtain ⟨b,hba,hb⟩ := forward h x a ha
  obtain ⟨c,hcb,hc⟩ := forward h y b hb
  refine ⟨_,active_mem.mp hc,?_,?_⟩
  · rw [at_bond]
    exact not_or_intro (two_steps x a b hba) (three_steps x a b c)
  · change ¬ touches (shiftSite3D x i) _
    rw [shift_plus]
    change ¬ touches y _
    rw [at_bond]
    exact not_or_intro (bond_ne y b) (two_steps y b c hcb)

set_option maxHeartbeats 1600000 in
-- Count the labels adjacent to both ends of a repeated bond.
/-- The full label sum is six. A repeated edge would require two
other units at each end and a further active edge at neither end. -/
theorem six_binary {m n : Pattern} (h : actualCell m n ≠ 0) (hd : labelDegree m = 6)
    (e : E) : (m e : ℕ) ≤ 1 := by
  by_contra! he
  obtain ⟨c,hc,hx,hy⟩ := away h e (by omega)
  let x := e.1
  let y := shiftSite3D e.1 e.2
  let f (z : V₃) (a : E) := if touches z a then (m a : ℕ) else 0
  let d (a : E) := if a = c then (m a : ℕ) else 0
  have ha : 2 ≤ ∑ a ∈ Finset.univ.erase e, f x a := other_two h (Or.inl rfl) he
  have hb : 2 ≤ ∑ a ∈ Finset.univ.erase e, f y a := other_two h (Or.inr rfl) he
  have hce : c ≠ e := fun hh ↦ hx (hh.symm ▸ (show touches e.1 e from Or.inl rfl))
  have hi : (∑ a ∈ Finset.univ.erase e, d a) = (m c : ℕ) := by simp [d,hce]
  have hs : (∑ a ∈ Finset.univ.erase e, (f x a + f y a + d a)) ≤
      ∑ a ∈ Finset.univ.erase e, (m a : ℕ) := by
    refine Finset.sum_le_sum fun a hm ↦ ?_
    by_cases hac : a = c
    · subst a
      simp [f,d,x,y,hx,hy]
    have hxy : ¬ (touches x a ∧ touches y a) := by
      obtain ⟨z,hz,hn⟩ := separates_bonds e a (Finset.mem_erase.mp hm).1.symm
      rintro ⟨h₁,h₂⟩
      exact hn (hz.elim (fun he' ↦ he'.symm ▸ h₁) (fun he' ↦ he'.symm ▸ h₂))
    simp only [f,d,ite_eq_right hac,add_zero]
    split_ifs <;> first | omega | exact (hxy (by constructor <;> assumption)).elim
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hi] at hs
  unfold labelDegree at hd
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)] at hd
  omega

/-- Incidence counts are on distinct positive links. An edge crossing
the periodic boundary contributes once at each of its two endpoints. -/
def balanced (S : Finset E) : Prop :=
  ∀ z : V₃, Even (∑ e ∈ S, if touches z e then 1 else (0:ℕ))

private def noLeaf (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ z, touches z e → ∃ f ∈ S, f ≠ e ∧ touches z f

private lemma can_step {S : Finset E} (x : V₃) (d : Dir)
    (h : ∀ e ∈ S, touches (nextSite x d) e → ∃ f ∈ S, f ≠ e ∧ touches (nextSite x d) f)
    (ha : bond x d ∈ S) :
    ∃ b : Dir, b ≠ opp d ∧ bond (nextSite x d) b ∈ S := by
  obtain ⟨e,he,hne,ht⟩ := h _ ha ((at_bond _ _ _).mpr (Or.inr rfl))
  obtain ⟨b,rfl⟩ := face_out _ _ ht
  refine ⟨b,?_,he⟩
  intro hbd
  apply hne
  subst b
  obtain ⟨i,p⟩ := d
  cases p <;> simp [opp,bond,nextSite,inc]

private lemma four_after {S : Finset E} (x : V₃) (a : Dir) (ha : bond x a ∈ S)
    (h : ∀ w, x ≠ w → ∀ e ∈ S, touches w e → ∃ f ∈ S, f ≠ e ∧ touches w f) :
    4 ≤ S.card := by
  let y := nextSite x a
  obtain ⟨b,hba,hb⟩ := can_step x a (h y (bond_ne x a)) ha
  let z := nextSite y b
  obtain ⟨c,hcb,hc⟩ := can_step y b (h z (two_steps x a b hba)) hb
  let u := nextSite z c
  obtain ⟨d,hdc,hd⟩ := can_step z c (h u (three_steps x a b c)) hc
  have hxy : x ≠ y := bond_ne x a
  have hxz : x ≠ z := two_steps x a b hba
  have hxu : x ≠ u := three_steps x a b c
  have hyz : y ≠ z := bond_ne y b
  have hyu : y ≠ u := two_steps y b c hcb
  have hzu : z ≠ u := bond_ne z c
  have hsub : ({bond x a,bond y b,bond z c,bond u d} : Finset E) ⊆ S := by
    exact Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)))
  have h₁ := different_bonds x y a b hxy hxz
  have h₂ := different_bonds x z a c hxz hxu
  have h₃ := (different_bonds u x d a hxu.symm hyu.symm).symm
  have h₄ := different_bonds y z b c hyz hyu
  have h₅ := (different_bonds u y d b hyu.symm hzu.symm).symm
  have h₆ := different_bonds z u c d hzu (two_steps z c d hdc)
  simpa [h₁,h₂,h₃,h₄,h₅,h₆] using Finset.card_le_card hsub

private lemma minimum_noLeaf {S : Finset E} (h : noLeaf S) (hp : S.Nonempty) : 4 ≤ S.card := by
  obtain ⟨⟨x,i⟩,ha⟩ := hp
  exact four_after x (i,true) ha (fun w _ e he ↦ h e he w)

private lemma leaf_away (r : V₃) {S : Finset E} (hp : S.Nonempty) (hs : S.card ≤ 3) :
    ∃ e ∈ S, ∃ z, z ≠ r ∧ touches z e ∧ ∀ f ∈ S, f ≠ e → ¬ touches z f := by
  by_contra hn
  have step (z : V₃) (hz : r ≠ z) (e : E) (he : e ∈ S) (ht : touches z e) :
      ∃ f ∈ S, f ≠ e ∧ touches z f := by
    by_contra h
    exact hn ⟨e,he,z,hz.symm,ht,fun f hf hfe hfz ↦ h ⟨f,hf,hfe,hfz⟩⟩
  apply (not_lt_of_ge hs)
  by_cases hr : ∃ e ∈ S, touches r e
  · obtain ⟨e,he,ht⟩ := hr
    obtain ⟨a,rfl⟩ := face_out _ _ ht
    exact four_after r a he step
  · refine minimum_noLeaf ?_ hp
    intro e he z ht
    exact step z (fun heq ↦ hr ⟨e,he,heq.symm ▸ ht⟩) e he ht

private lemma minimum {S : Finset E} (h : balanced S) (hp : S.Nonempty) : 4 ≤ S.card := by
  refine minimum_noLeaf ?_ hp
  intro a ha z ht
  by_contra hn
  have h₁ := h z
  rw [Finset.sum_eq_single_of_mem _ ha] at h₁
  · rw [ite_eq_left ht] at h₁
    exact (by decide : ¬ Even (1:ℕ)) h₁
  · intro e he hne
    exact ite_eq_right (fun hz ↦ hn ⟨e,he,hne,hz⟩)

/-- A binary circuit in the edge cycle space, characterized by
inclusion minimality. No restriction on its homology class. -/
def circuit (S : Finset E) : Prop :=
  S.Nonempty ∧ balanced S ∧ ∀ R ⊆ S, R.Nonempty → balanced R → R = S

theorem minimal_six (S : Finset E) (hc : S.card = 6) (h : balanced S) : circuit S := by
  refine ⟨Finset.card_pos.mp (by omega),h,?_⟩
  intro R hr hne hb
  have h₁ := minimum hb hne
  apply Finset.eq_of_subset_of_card_le hr
  by_contra! ht
  have hd : balanced (S \ R) := by
    intro z
    let f (e : E) := if touches z e then 1 else (0:ℕ)
    have he : (∑ e ∈ S \ R, f e) + (∑ e ∈ R, f e) = ∑ e ∈ S, f e :=
      Finset.sum_sdiff hr
    obtain ⟨i,hi⟩ := h z
    obtain ⟨j,hj⟩ := hb z
    refine ⟨i-j,?_⟩
    unfold f at he
    omega
  have h₂ := minimum hd (Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hr]; omega))
  rw [Finset.card_sdiff_of_subset hr] at h₂
  omega

def support (m : Pattern) : Finset E := Finset.univ.filter fun e ↦ (m e : ℕ) ≠ 0

set_option maxHeartbeats 1800000 in
-- The next two edges of a continued path avoid the starting site.
private lemma at_most_two {m n : Pattern} (h : actualCell m n ≠ 0)
    (hc : (support m).card ≤ 4) {z : V₃} {e f : E}
    (he : e ∈ support m) (hf : f ∈ support m) (hef : e ≠ f)
    (hte : touches z e) (htf : touches z f)
    (g : E) (hge : g ≠ e) (hgf : g ≠ f) (htg : touches z g) : (m g : ℕ) = 0 := by
  by_contra hg
  have h₁ : 3 ≤ ((support m).filter (touches z)).card := by
    have hi (i : E) (hj : i ∈ support m) (hk : touches z i) :
        i ∈ (support m).filter (touches z) := Finset.mem_filter.mpr ⟨hj,hk⟩
    have hs : ({g,e,f} : Finset E) ⊆ (support m).filter (touches z) :=
      Finset.insert_subset (hi _ (active_mem.mpr hg) htg)
        (Finset.insert_subset (hi _ he hte) (Finset.singleton_subset_iff.mpr (hi _ hf htf)))
    simpa [hge,hgf,hef] using Finset.card_le_card hs
  obtain ⟨a,ha⟩ := face_out z e hte
  let y := nextSite z a
  obtain ⟨b,hba,hb⟩ := forward h z a (ha.symm ▸ he)
  let u := nextSite y b
  obtain ⟨c,hcb,hc'⟩ := forward h y b hb
  have h₂ : 2 ≤ ((support m).filter fun e ↦ ¬ touches z e).card := by
    have hy : ¬ touches z (bond y b) :=
      (at_bond _ _ _).not.mpr (not_or_intro (bond_ne z a) (two_steps z a b hba))
    have hu : ¬ touches z (bond u c) :=
      (at_bond _ _ _).not.mpr (not_or_intro (two_steps z a b hba) (three_steps z a b c))
    have hs : ({bond y b,bond u c} : Finset E) ⊆
        (support m).filter (fun e ↦ ¬ touches z e) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hb,hy⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hc',hu⟩))
    have hne := different_bonds y u b c (bond_ne y b) (two_steps y b c hcb)
    simpa [hne] using Finset.card_le_card hs
  have hx := Finset.card_filter_add_card_filter_not (s := support m) (p := touches z)
  omega

set_option maxHeartbeats 1800000 in
-- Apply the four-edge lower bound to one spin level of this assignment.
/-- Only a constant positive spin can survive on at most four bonds.
The other slot is unrestricted and may use the same bonds. -/
theorem uniform_four {m n : Pattern} (h : actualCell m n ≠ 0)
    (hc : (support m).card ≤ 4) (hp : 0 < labelDegree m) :
    ∃ k : Fin 13, k ≠ 0 ∧ (support m).card = 4 ∧
      (∀ e, m e = if e ∈ support m then k else 0) ∧
      labelDegree m = 4 * (k : ℕ) ∧ assignmentWeight m = eigen k ^ 4 := by
  classical
  have ha : (support m).Nonempty := by
    by_contra hn
    have hz (e : E) : (m e : ℕ) = 0 :=
      Classical.byContradiction fun h' ↦ hn ⟨e,active_mem.mpr h'⟩
    simp [labelDegree,hz] at hp
  obtain ⟨a,ha⟩ := ha
  let S := (support m).filter fun e ↦ m e = m a
  have hn : noLeaf S := by
    intro e he z ht
    obtain ⟨hem,heq⟩ := Finset.mem_filter.mp he
    obtain ⟨f,hf,hne,hft⟩ := has_next h z e hem ht
    have hval : (m e : ℕ) = (m f : ℕ) := by
      by_contra hne'
      have hv := physicalBlock_unequal m z e f hne.symm ht hft hne'
        (at_most_two h hc hem hf hne.symm ht hft)
      exact h (by simp [actualCell,source,hv])
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,(Fin.ext hval).symm.trans heq⟩,hne,hft⟩
  have hl : 4 ≤ S.card := minimum_noLeaf hn ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have hs : S = support m :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hc.trans hl)
  rw [hs] at hl
  have ht := Nat.le_antisymm hc hl
  have hv (e : E) : m e = if e ∈ support m then m a else 0 := by
    by_cases he : e ∈ support m
    · rw [ite_eq_left he]
      exact (Finset.mem_filter.mp (show e ∈ S from hs.symm ▸ he)).2
    rw [ite_eq_right he]
    exact Fin.ext (Classical.byContradiction fun h' ↦ he (active_mem.mpr h'))
  refine ⟨m a, fun h' ↦ (active_mem.mp ha) (congrArg Fin.val h'),ht,hv,?_,?_⟩
  · have hd (e : E) : (m e : ℕ) = if e ∈ support m then (m a : ℕ) else 0 := by
      rw [hv e]
      split <;> rfl
    unfold labelDegree
    refine Eq.trans (b := ∑ e, if e ∈ support m then (m a : ℕ) else 0)
      (Finset.sum_congr rfl fun e _ ↦ hd e) ?_
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,ht,smul_eq_mul]
  · have hw (e : E) : eigen (m e) = if e ∈ support m then eigen (m a) else 1 := by
      rw [hv e]
      split
      · rfl
      · exact scalar_eigen
    unfold assignmentWeight
    refine Eq.trans (b := ∏ e, if e ∈ support m then eigen (m a) else 1)
      (Finset.prod_congr rfl fun e _ ↦ hw e) ?_
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,ht]

/-- The exact projected labels on a surviving six-edge row. -/
theorem sixth {m n : Pattern} (h : actualCell m n ≠ 0) (hd : labelDegree m = 6) :
    (support m).card = 6 ∧ circuit (support m) ∧
    (∀ e, (m e : ℕ) = if e ∈ support m then 1 else 0) ∧
      assignmentWeight m = fundamental ^ 6 := by
  have hval (e : E) : (m e : ℕ) = if e ∈ support m then 1 else 0 := by
    have hl := six_binary h hd e
    by_cases hz : (m e : ℕ) = 0
    · rw [ite_eq_right (show e ∉ support m from fun he ↦ (Finset.mem_filter.mp he).2 hz),hz]
    · rw [ite_eq_left (show e ∈ support m from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)]
      omega
  have hc : (support m).card = 6 := by
    unfold labelDegree at hd
    simp only [hval,← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hd
    simpa using hd
  have he : balanced (support m) := by
    intro z
    have ha := even_stars h z
    have hh (a : E) : (if touches z a then (m a : ℕ) else 0) =
        if a ∈ support m then (if touches z a then 1 else 0) else 0 := by
      rw [hval]
      split_ifs <;> rfl
    unfold starCount at ha
    simp_rw [hh] at ha
    rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at ha
  refine ⟨hc,minimal_six _ hc he,hval,?_⟩
  have hh (a : E) : eigen (m a) = if a ∈ support m then fundamental else 1 := by
    have ha := hval a
    split_ifs at ha ⊢
    · rw [show m a = 1 from Fin.ext ha,eigen_one_poly]
    · rw [show m a = 0 from Fin.ext ha,scalar_eigen]
  simp only [assignmentWeight,hh,← Finset.prod_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.prod_const,hc]

def binary (S : Finset E) : Pattern := fun e ↦ if e ∈ S then 1 else 0

theorem binary_support (S : Finset E) : support (binary S) = S := by
  ext a
  by_cases ha : a ∈ S <;> simp [support,binary,ha]

theorem binary_degree (S : Finset E) : labelDegree (binary S) = S.card := by
  have hx (e : E) : (binary S e : ℕ) = if e ∈ S then 1 else 0 := by
    unfold binary
    split <;> rfl
  simp only [labelDegree,hx,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp

end
end Aperanton.WilsonHaarContraction4D.SixRows


namespace Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks sq_links_ne)
open private read_physical from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private touches one_incident from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private forced_loop active active_card from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks lnLinks ln_links_ne)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (lineSite)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

private lemma basic_card (p : Plaquette3D Λ) : (sqLinks p).card = 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := sq_links_ne p
  simp [sqLinks,a,b,c,d,e,f]

private lemma four_walk_size (w) : (walkLinks w).card = 4 := by
  cases w with
  | inl p => exact basic_card p
  | inr l =>
    obtain ⟨a,b,c,d,e,f⟩ := ln_links_ne (lineSite l.1 l.2.1 l.2.2) l.1
    simp [walkLinks,lnLinks,a,b,c,d,e,f]

set_option maxHeartbeats 2100000 in
-- Keep the full finite periodic link index in the sums.
private lemma odd_cut_filter (m n : Pattern) (i : Fin 3) :
    (cutCount i m + cutCount i n) % 2 =
      (∑ e ∈ oddEdges m n, if e.2 = i ∧ (e.1 i).val = 3 then (1:ℕ) else 0) % 2 := by
  unfold cutCount oddEdges
  rw [← Finset.sum_add_distrib, Finset.sum_filter]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  refine congrArg (fun x : ℕ ↦ x % 2) ?_
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> omega

private lemma winding_replacement (m n : Pattern)
    (l : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2))
    (he : oddEdges m n = lnLinks l) : actualCell m n = 0 := by
  have h₁ := odd_cut_filter m n l.1
  rw [he] at h₁
  have h₂ :
      (∑ e ∈ lnLinks l, if e.2 = l.1 ∧ (e.1 l.1).val = 3 then (1:ℕ) else 0) = 1 := by
    obtain ⟨a,b,c,d,e,f⟩ := ln_links_ne (lineSite l.1 l.2.1 l.2.2) l.1
    simp only [lnLinks,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
      Finset.mem_singleton,a,b,c,d,e,f,or_false,not_false_eq_true]
    simp only [shiftSite3D,Function.update_self,lineSite,ite_true,eq_self,true_and]
    change (if (0 : ZMod 4).val = 3 then 1 else 0) +
      ((if (0+1 : ZMod 4).val = 3 then 1 else 0) +
      ((if (0+1+1 : ZMod 4).val = 3 then 1 else 0) +
      (if (0+1+1+1 : ZMod 4).val = 3 then 1 else 0))) = (1 : ℕ)
    decide
  rw [h₂] at h₁
  have ho : Odd (cutCount l.1 m + cutCount l.1 n) := Nat.odd_iff.mpr (by omega)
  have hz (Z T : Ω) : (∫ X, source (physicalBlock m Z) X * physicalBlock n T X ∂μ₃) = 0 := by
    simpa only [read_physical] using
      unequal_cut_centered l.1 m n (physicalBlock m Z) (physicalBlock n T) ho
  unfold actualCell
  simp_rw [hz]
  simp

/-- Four parity changes with any common repeated labels. A nonzero
centered cell forces a face, even for walks that can wrap the side. -/
theorem four_odd_face {m n : Pattern} (hne : actualCell m n ≠ 0)
    (h : (oddEdges m n).card = 4) : ∃ p : Plaquette3D Λ, oddEdges m n = sqLinks p := by
  have hrev : actualCell n m ≠ 0 := by rwa [actualCell_comm]
  have hs : active (binary (oddEdges m n)) = oddEdges m n := binary_support _
  have hn : (active (binary (oddEdges m n))).Nonempty := by
    rw [hs,← Finset.card_pos,h]
    decide
  obtain ⟨w,hw⟩ := forced_loop (m := binary (oddEdges m n))
    (fun z e he hz ↦ by
      rw [hs] at he ⊢
      by_contra hx
      have ho := one_incident z m n e he hz fun b hb hbz ↦
        Classical.byContradiction fun hbe ↦ hx ⟨b,hb,hbe,hbz⟩
      exact (Nat.not_odd_iff_even.mpr ((even_stars hne z).add (even_stars hrev z))) ho)
    hn (by rw [binary_degree,h])
  rw [hs] at hw
  have he := Finset.eq_of_subset_of_card_le hw (by rw [h,four_walk_size])
  cases w with
  | inl p => exact ⟨p,he.symm⟩
  | inr l => exact (hne (winding_replacement m n l he.symm)).elim

def rising (m n : Pattern) :=
  actualCell m n ≠ 0 ∧ labelDegree m = 6 ∧ labelDegree n = 8 ∧ labelDistance m n = 4

end
end Aperanton.WilsonHaarContraction4D.EndpointCycles

namespace Aperanton.WilsonHaarContraction4D.SixEightExchange
open MeasureTheory Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks mem_sqLinks)
open private one_incident touches side_no_loop from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private Dir inc axisVec bond nextSite at_bond bond_ne face_out shift_plus
  active_mem has_next from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D


open Aperanton.ClayYangMillsDefs Aperanton.SpinsOfSU2OnTheLattice4D
open private oneSpin from Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private mean_oneSpin from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

noncomputable section

/-- The site average takes out a single nontrivial representation,
including label two. The dimension is removed only after integration. -/
theorem isolated_character (j : ℕ) (hj : j ≠ 0) (Y : SU2Group) :
    ∫ U, spinChar j (U * Y⁻¹) ∂probHaar SU2Group = 0 := by
  have h := mean_oneSpin j hj Y
  unfold oneSpin at h
  rw [MeasureTheory.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "V" => Site3D Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
local notation "Plane" => Aperanton.BondMoveDecimation4D.Plane3

private def corner (a : Plane) : Fin 4 → V :=
  ![0,axisVec a.1.1,axisVec a.1.2,axisVec a.1.1 + axisVec a.1.2]

private def node (p : P) (i : Fin 4) : V := p.1 + corner p.2 i

private def exitCode (a : Plane) (i : Fin 4) (d : Dir) : Prop :=
  bond (corner a i) d ∉ sqLinks (0,a)

private instance (a : Plane) (i : Fin 4) (d : Dir) : Decidable (exitCode a i d) := by
  unfold exitCode
  infer_instance

set_option maxHeartbeats 10000000 in
-- Check unique exterior incidence under every periodic direction by kernel reduction.
private lemma outside_table :
    ∀ (a : Plane) (i : Fin 4) (d : Dir), exitCode a i d →
      (∀ j, nextSite (corner a i) d ≠ corner a j) ∧
      (∀ j b, nextSite (corner a i) d = nextSite (corner a j) b → i = j ∧ d = b) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
-- Check the two internal bonds at each of the four corners by kernel reduction.
private lemma inside_table :
    ∀ (a : Plane) (i : Fin 4) (d b c : Dir),
    ¬ exitCode a i d → ¬ exitCode a i b → ¬ exitCode a i c →
      b ≠ d → c ≠ d → b = c := by
  decide +kernel

private lemma corners {p : P} {e : E} (he : e ∈ sqLinks p) {z : V} (hz : touches z e) :
    ∃ i, z = node p i := by
  rcases mem_sqLinks.mp he with rfl|rfl|rfl|rfl <;> rcases hz with rfl|rfl
  · exact ⟨0,by simp [node,corner]⟩
  · exact ⟨1,by simp [node,corner,shift_plus]⟩
  · exact ⟨1,by simp [node,corner,shift_plus]⟩
  · exact ⟨3,by simp [node,corner,shift_plus,add_assoc]⟩
  · exact ⟨2,by simp [node,corner,shift_plus]⟩
  · exact ⟨3,by simp [node,corner,shift_plus]; abel⟩
  · exact ⟨0,by simp [node,corner]⟩
  · exact ⟨2,by simp [node,corner,shift_plus]⟩

private lemma exits (p : P) (i : Fin 4) (d : Dir) :
    bond (node p i) d ∉ sqLinks p ↔ exitCode p.2 i d := by
  obtain ⟨j,b⟩ := d
  cases b <;> simp [exitCode,mem_sqLinks,bond,node,shift_plus,nextSite,add_assoc,inc]

private lemma second {p : P} {z : V} {a b c : E} (ha : a ∈ sqLinks p)
    (hb : b ∈ sqLinks p) (hc : c ∈ sqLinks p)
    (hta : touches z a) (htb : touches z b) (htc : touches z c)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  obtain ⟨i,rfl⟩ := corners ha hta
  obtain ⟨u,rfl⟩ := face_out _ _ hta
  obtain ⟨v,rfl⟩ := face_out _ _ htb
  obtain ⟨w,rfl⟩ := face_out _ _ htc
  exact congrArg (bond (node p i)) (inside_table p.2 i u v w
    (fun h ↦ (exits _ _ _).mpr h ha) (fun h ↦ (exits _ _ _).mpr h hb)
    (fun h ↦ (exits _ _ _).mpr h hc) (fun h ↦ hba (congrArg _ h)) (fun h ↦ hca (congrArg _ h)))

private def meets (p : P) (e : E) : Prop := ∃ i, touches (node p i) e

private lemma inside_meets {e : E} {p : P} (he : e ∈ sqLinks p) : meets p e := by
  obtain ⟨i,h⟩ := corners he (show touches e.1 e from Or.inl rfl)
  exact ⟨i,Or.inl h.symm⟩

private lemma exit_unique {a : E} {p : P} (ha : a ∉ sqLinks p)
    {z : V} (hta : touches z a) (hz : ∃ i, z = node p i) :
    ∃ x, touches x a ∧ x ≠ z ∧ (∀ i, x ≠ node p i) ∧
      ∀ b, touches x b → meets p b → b = a := by
  obtain ⟨i,rfl⟩ := hz
  obtain ⟨d,rfl⟩ := face_out _ _ hta
  obtain ⟨hn,hu⟩ := outside_table _ _ _ ((exits _ _ _).mp ha)
  refine ⟨nextSite (node p i) d,(at_bond _ _ _).mpr (Or.inr rfl),
    (bond_ne _ _).symm,?_,?_⟩
  · intro j
    simpa only [node,nextSite,add_assoc,ne_eq,add_right_inj] using hn j
  · rintro b htb ⟨j,hj⟩
    obtain ⟨c,rfl⟩ := face_out _ _ hj
    rcases (at_bond _ _ _).mp htb with h|h
    · apply False.elim
      exact hn j (add_left_cancel (by simpa only [node,nextSite,add_assoc] using h :
        p.1 + nextSite (corner p.2 i) d = p.1 + corner p.2 j))
    · have he : nextSite (corner p.2 i) d = nextSite (corner p.2 j) c := by
        simpa only [node,nextSite,add_assoc,add_right_inj] using h
      obtain ⟨rfl,rfl⟩ := hu j c he
      rfl

private def rim (p : P) (S : Finset E) : Finset E := by
  classical
  exact (S \ sqLinks p).filter (meets p)

private lemma mem_rim {p : P} {S : Finset E} {a : E} :
    a ∈ rim p S ↔ (a ∈ S ∧ a ∉ sqLinks p) ∧ meets p a := by
  classical
  simp only [rim,Finset.mem_filter,Finset.mem_sdiff]

private def ends (e : E) : Finset V := {e.1,shiftSite3D e.1 e.2}

private lemma ends_mem {x : V} {e : E} : x ∈ ends e ↔ touches x e := by
  simp only [ends,Finset.mem_insert,Finset.mem_singleton,touches]

private lemma out_count {m n : Pattern} (h : actualCell m n ≠ 0) (p : P) :
    3 * (rim p (support m)).card ≤ 2 * (support m \ sqLinks p).card := by
  classical
  let A := rim p (support m)
  let B := (support m \ sqLinks p) \ A
  have ex (a) (ha : a ∈ A) : ∃ x ∈ B.biUnion ends, touches x a ∧
      ∀ b ∈ A, touches x b → b = a := by
    obtain ⟨⟨ham,haq⟩,i,hi⟩ := mem_rim.mp ha
    obtain ⟨x,hx,_,_,hu⟩ := exit_unique haq hi ⟨i,rfl⟩
    obtain ⟨b,hb,hne,ht⟩ := has_next h x a ham hx
    have hout : ¬ meets p b := fun hb' ↦ hne (hu b ht hb')
    have h₁ : b ∉ sqLinks p := fun he ↦ hout (inside_meets he)
    have h₂ : b ∉ A := fun he ↦ hout (mem_rim.mp he).2
    have hm : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb,h₁⟩,h₂⟩
    exact ⟨x,Finset.mem_biUnion.mpr ⟨b,hm,ends_mem.mpr ht⟩,hx,
      fun c hc ht' ↦ hu c ht' (mem_rim.mp hc).2⟩
  choose! f hf he hu using ex
  have h₁ : A.card ≤ (B.biUnion ends).card := by
    apply Finset.card_le_card_of_injOn f (fun a ha ↦ hf a ha)
    intro a ha b hb heq
    apply hu b hb a ha
    rw [← heq]
    exact he a ha
  have h₂ : (B.biUnion ends).card ≤ B.card * 2 := by
    refine Finset.card_biUnion_le.trans (le_trans (Finset.sum_le_sum
      (g := fun _ ↦ 2) (fun e _ ↦ ?_)) ?_)
    · simp [ends,side_no_loop]
    · simp
  have ha : A ⊆ support m \ sqLinks p := fun _ hx ↦
    Finset.mem_sdiff.mpr (mem_rim.mp hx).1
  have h₃ : B.card = (support m \ sqLinks p).card - A.card := Finset.card_sdiff_of_subset ha
  change 3 * A.card ≤ 2 * (support m \ sqLinks p).card
  omega

set_option maxHeartbeats 2100000 in
-- Keep the full finite periodic link index in the sums.
private lemma small_move {m n : Pattern} (hc : actualCell m n ≠ 0)
    (hb : ∀ e, (m e : ℕ) ≤ 1) (hs : labelDegree n < labelDegree m + 4)
    (hd : labelDistance m n = 4) :
    (∃ a, (n a : ℕ) = 0 ∧ (m a : ℕ) = 1) ∧
    (∀ e, Nat.dist (m e) (n e) ≤ 1) ∧ ∃ p : P, oddEdges m n = sqLinks p := by
  have hl : 0 < ∑ e, ((m e : ℕ) - n e) := by
    have eq : labelDistance m n + labelDegree m =
        labelDegree n + 2 * ∑ e, ((m e : ℕ) - n e) := by
      unfold labelDistance labelDegree
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by unfold Nat.dist; omega
    omega
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl.ne'
  have hz := hb a
  have ha' : a ∈ oddEdges m n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hlo : 4 ≤ (oddEdges m n).card := by
    refine minimum_noLeaf ?_ ⟨a,ha'⟩
    intro b hb z hz
    by_contra hx
    have ho := one_incident z m n b hb hz fun c hc' ht ↦
      Classical.byContradiction fun hcb ↦ hx ⟨c,hc',hcb,ht⟩
    have hrev : actualCell n m ≠ 0 := by rwa [actualCell_comm]
    exact Nat.not_odd_iff_even.mpr ((even_stars hc z).add (even_stars hrev z)) ho
  have de := distance_decomposition m n
  have hf : ∀ e, Nat.dist (m e) (n e) ≤ 1 := by
    intro e
    have hh : Nat.dist (m e) (n e) / 2 ≤ ∑ i, Nat.dist (m i) (n i) / 2 :=
      Finset.single_le_sum (f := fun i : E ↦ Nat.dist (m i) (n i) / 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
    omega
  exact ⟨⟨a, by omega, by omega⟩, hf, four_odd_face hc (by omega)⟩

private def fringe (S : Finset E) (z : V) : Prop :=
  ∃ e ∈ S, touches z e ∧ ∀ f ∈ S, f ≠ e → ¬ touches z f

private lemma two_fringe {S : Finset E} (hn : S.Nonempty) (hs : S.card ≤ 3) :
    ∃ a b, a ≠ b ∧ fringe S a ∧ fringe S b := by
  obtain ⟨e,he,x,_,hx,ux⟩ := leaf_away 0 hn hs
  obtain ⟨f,hf,y,hy,ht,uy⟩ := leaf_away x hn hs
  exact ⟨y,x,hy,⟨f,hf,ht,uy⟩,⟨e,he,hx,ux⟩⟩

private lemma only_corner {a : E} {p : P} (ha : a ∉ sqLinks p)
    {z w : V} (ht : touches z a) (hz : ∃ i, z = node p i)
    (ht' : touches w a) (hw : ∃ i, w = node p i) : z = w := by
  obtain ⟨x,hx,hne,hout,_⟩ := exit_unique ha ht hz
  obtain ⟨i,hi⟩ := hw
  have hne' : x ≠ w := fun h ↦ hout i (h.trans hi)
  unfold touches at ht ht' hx
  rcases ht with h|h <;> rcases ht' with k|k <;> rcases hx with l|l <;> grind

private def level (n : Pattern) (p : P) (k : ℕ) :=
  (sqLinks p).filter fun a ↦ (n a : ℕ) = k

private lemma rim_lost {m n : Pattern} (hc : actualCell m n ≠ 0)
    {p : P} (hp : ∀ e, e ∈ sqLinks p ↔ m e ≠ n e)
    {z : V} (hz : fringe (level n p 0) z) :
    ∃ f ∈ rim p (support m), touches z f := by
  obtain ⟨e,he,het,hu⟩ := hz
  obtain ⟨heq,he₀⟩ := Finset.mem_filter.mp he
  have he₁ : e ∈ support m := active_mem.mpr fun k ↦
    (hp e).mp heq (Fin.ext (k.trans he₀.symm))
  obtain ⟨i,hi⟩ := corners heq het
  obtain ⟨a,ha₁,hne,ht⟩ := has_next hc z e he₁ het
  have get (b) (hb : b ∈ support m) (hbp : b ∉ sqLinks p) (hbt : touches z b) :
      b ∈ rim p (support m) :=
    mem_rim.mpr ⟨⟨hb,hbp⟩,i,hi ▸ hbt⟩
  by_cases hq : a ∈ sqLinks p
  · have dan : a ∈ support n := active_mem.mpr fun k ↦
      hu a (Finset.mem_filter.mpr ⟨hq,k⟩) hne ht
    have hr : actualCell n m ≠ 0 := by rwa [actualCell_comm]
    obtain ⟨b,hbn,hba,hbt⟩ := has_next hr z a dan ht
    have hbe : b ≠ e := fun k ↦ active_mem.mp (k ▸ hbn : e ∈ support n) he₀
    have hbp : b ∉ sqLinks p := fun hh ↦ hba (second heq hh hq het hbt ht hbe hne)
    have he' : m b = n b := Classical.byContradiction (fun hw ↦ hbp ((hp b).mpr hw))
    exact ⟨b,get b (active_mem.mpr (by rw [he']; exact active_mem.mp hbn)) hbp hbt,hbt⟩
  · exact ⟨a,get a ha₁ hq ht,ht⟩

private lemma rim_double {m n : Pattern} (hc : actualCell m n ≠ 0)
    {p : P} (hp : ∀ e, e ∈ sqLinks p ↔ m e ≠ n e)
    (hs : ∀ a, (n a : ℕ) ≤ 2) (ho : ∀ a ∉ sqLinks p, (n a : ℕ) ≤ 1)
    {z : V} (hz : fringe (level n p 2) z) :
    ∃ f ∈ rim p (support m), touches z f ∧
      (fringe (level n p 0) z → ∃ g ∈ rim p (support m), touches z g ∧ f ≠ g) := by
  have hr : actualCell n m ≠ 0 := by rwa [actualCell_comm]
  obtain ⟨e,he,het,hu⟩ := hz
  obtain ⟨heq,he₂⟩ := Finset.mem_filter.mp he
  obtain ⟨i,hi⟩ := corners heq het
  have hin (a : E) (ha : a ≠ e) (ht : touches z a) : (n a : ℕ) ≤ 1 := by
    by_cases hq : a ∈ sqLinks p
    · have hne : (n a : ℕ) ≠ 2 := fun k ↦ hu a (Finset.mem_filter.mpr ⟨hq,k⟩) ha ht
      have := hs a
      omega
    exact ho a hq
  have get (a) (ha : a ∈ support n) (hq : a ∉ sqLinks p) (ht : touches z a) :
      a ∈ rim p (support m) := by
    have k : m a = n a := Classical.byContradiction fun h ↦ hq ((hp a).mpr h)
    exact mem_rim.mpr ⟨⟨active_mem.mpr (by rw [k]; exact active_mem.mp ha),hq⟩,i,hi ▸ ht⟩
  obtain ⟨a,ha,hne,ht⟩ := has_next hr z e (active_mem.mpr (by omega)) het
  have two := other_two hr het (show 2 ≤ (n e : ℕ) by omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ a⟩),
    ite_eq_left ht] at two
  have ha' := hin a hne ht
  have pos : (∑ b ∈ (Finset.univ.erase e).erase a,
      if touches z b then (n b : ℕ) else 0) ≠ 0 := by omega
  obtain ⟨b,hb,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos
  have hba := (Finset.mem_erase.mp hb).1
  have hbe := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
  have ht' : touches z b := by by_contra hn; exact hv (ite_eq_right hn)
  rw [ite_eq_left ht'] at hv
  have hbn : b ∈ support n := active_mem.mpr hv
  have free (hd : fringe (level n p 0) z) (c : E) (hc' : c ∈ support n)
      (hne' : c ≠ e) (htc : touches z c) : c ∉ sqLinks p := by
    obtain ⟨d,hd',htd,_⟩ := hd
    obtain ⟨hdq,hd₀⟩ := Finset.mem_filter.mp hd'
    have hde : d ≠ e := by rintro rfl; omega
    intro hq
    exact active_mem.mp hc' ((congrArg (fun l ↦ (n l : ℕ))
      (second heq hq hdq het htc htd hne' hde)).trans hd₀)
  by_cases hq : a ∈ sqLinks p
  · have hq' : b ∉ sqLinks p := fun h ↦ hba (second heq h hq het ht' ht hbe hne)
    exact ⟨b,get b hbn hq' ht',ht',fun hd ↦ (free hd a ha hne ht hq).elim⟩
  exact ⟨a,get a ha hq ht,ht,fun hd ↦ ⟨b,get b hbn (free hd b hbn hbe ht') ht',
    ht',hba.symm⟩⟩

private lemma four_ports {m n : Pattern} (hc : actualCell m n ≠ 0)
    {p : P} (hp : ∀ e, e ∈ sqLinks p ↔ m e ≠ n e)
    (hs : ∀ a, (n a : ℕ) ≤ 2) (ho : ∀ a ∉ sqLinks p, (n a : ℕ) ≤ 1)
    (hl : (level n p 0).Nonempty) (ht : (level n p 2).Nonempty) :
    4 ≤ (rim p (support m)).card := by
  have short (k j : ℕ) (h : k ≠ j) (hu : (level n p j).Nonempty) :
      (level n p k).card ≤ 3 := by
    obtain ⟨e,he⟩ := hu
    obtain ⟨heq,hev⟩ := Finset.mem_filter.mp he
    have hne : e ∉ level n p k := fun he' ↦
      h ((Finset.mem_filter.mp he').2.symm.trans hev)
    have hsub : level n p k ⊆ sqLinks p := Finset.filter_subset _ _
    have hlt := Finset.card_lt_card (show level n p k ⊂ sqLinks p from
      ⟨hsub,fun h' ↦ hne (h' heq)⟩)
    rw [EndpointCycles.basic_card] at hlt
    omega
  obtain ⟨a,b,hab,ha,hb⟩ := two_fringe hl (short 0 2 (by decide) ht)
  obtain ⟨c,d,hcd,hc',hd⟩ := two_fringe ht (short 2 0 (by decide) hl)
  let R := rim p (support m)
  have site {v : V} {k : ℕ} (hfr : fringe (level n p k) v) : ∃ j, v = node p j := by
    obtain ⟨u,hu,ht',_⟩ := hfr
    exact corners (Finset.mem_filter.mp hu).1 ht'
  have dif {z w : V} {f g : E} {i j : ℕ}
      (hz' : fringe (level n p i) z) (hw' : fringe (level n p j) w)
      (hf : f ∈ R) (hz : touches z f) (hw : touches w g) (he : f = g) : z = w := by
    subst g
    exact only_corner (mem_rim.mp hf).1.2 hz (site hz') hw (site hw')
  obtain ⟨u,hu,hu'⟩ := rim_lost hc hp ha
  obtain ⟨v,hv,hv'⟩ := rim_lost hc hp hb
  have huv : u ≠ v := fun k ↦ hab (dif ha hb hu hu' hv' k)
  have get (x : V) (hx : fringe (level n p 2) x) :
      ∃ f ∈ R, touches x f ∧ f ≠ u ∧ f ≠ v := by
    obtain ⟨f,hf,hfx,hnext⟩ := rim_double hc hp hs ho hx
    by_cases k : f = u
    · have hxa := dif hx ha hf hfx hu' k
      subst x
      obtain ⟨g,hg,hgt,hgf⟩ := hnext ha
      exact ⟨g,hg,hgt,fun h ↦ hgf (k.trans h.symm),
        fun h ↦ hab (dif ha hb hg hgt hv' h)⟩
    by_cases l : f = v
    · have hxb := dif hx hb hf hfx hv' l
      subst x
      obtain ⟨g,hg,hgt,hgf⟩ := hnext hb
      exact ⟨g,hg,hgt,fun h ↦ hab (dif hb ha hg hgt hu' h).symm,
        fun h ↦ hgf (l.trans h.symm)⟩
    exact ⟨f,hf,hfx,k,l⟩
  obtain ⟨w,hw,hw',hwu,hwv⟩ := get c hc'
  obtain ⟨t,ht',htt,htu,htv⟩ := get d hd
  have hwt : w ≠ t := fun k ↦ hcd (dif hc' hd hw hw' htt k)
  have hsub : ({w,t,u,v} : Finset E) ⊆ R := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hw,ht',hu,hv⟩
  simpa [hwt,hwu,hwv,htu,htv,huv] using Finset.card_le_card hsub

set_option maxHeartbeats 2100000 in
-- Keep the full finite periodic link index in the sums.
/-- In a surviving distance-four exchange with a loss, a repeated
upper label needs at least four distinct exits. Their far endpoints
are distinct and require at least two more edges. -/
theorem exchange_binary {m n : Pattern} (hc : actualCell m n ≠ 0)
    (hb : ∀ e, (m e : ℕ) ≤ 1) (hs : labelDegree n < labelDegree m + 4)
    (hd : labelDistance m n = 4) (ht : labelDegree m + labelDegree n ≤ 16)
    (a : E) : (n a : ℕ) ≤ 1 := by
  obtain ⟨⟨e,he,he'⟩,hdist,p,hp⟩ := small_move hc hb hs hd
  have step (i : E) : i ∈ sqLinks p ↔ m i ≠ n i := by
    rw [← hp,oddEdges,Finset.mem_filter]
    have h := hdist i
    unfold Nat.dist at h
    constructor
    · rintro ⟨_,ho⟩
      omega
    · intro hn
      exact ⟨Finset.mem_univ _,by omega⟩
  have step' (i : E) : (n i : ℕ) ≤ 2 := by
    have hi := hdist i
    have := hb i
    unfold Nat.dist at hi
    omega
  have outside (i : E) (hi : i ∉ sqLinks p) : n i = m i :=
    Eq.symm (Classical.byContradiction fun h ↦ hi ((step i).mpr h))
  by_contra! hv
  have han : (n a : ℕ) = 2 := by have := step' a; omega
  have haq := (step a).mpr (by have := hb a; omega)
  have heq := (step e).mpr (by omega)
  have hports := four_ports hc step step'
    (fun i hi ↦ by rw [outside i hi]; exact hb i)
    ⟨e,Finset.mem_filter.mpr ⟨heq,he⟩⟩ ⟨a,Finset.mem_filter.mpr ⟨haq,han⟩⟩
  have hbound := out_count hc p
  have hprice : 2 * (support m \ sqLinks p).card + (sqLinks p).card + 2 ≤
      labelDegree m + labelDegree n := by
    have hcost (i : E) :
        2 * (if i ∈ support m \ sqLinks p then 1 else 0) +
        (if i ∈ sqLinks p then 1 else 0) + (if i = a then 2 else 0) ≤
        (m i : ℕ) + n i := by
      by_cases ha : i = a
      · subst i
        have hm := hdist a
        unfold Nat.dist at hm
        simp only [Finset.mem_sdiff,haq,not_true_eq_false,and_false,ite_false,ite_true]
        omega
      by_cases hi : i ∈ sqLinks p
      · have := (step i).mp hi
        simp only [Finset.mem_sdiff,hi,not_true_eq_false,and_false,ite_false,
          ite_true,ite_eq_right ha]
        omega
      simp only [Finset.mem_sdiff,hi,not_false_eq_true,and_true,ite_false,
        ite_eq_right ha, outside i hi,support, Finset.mem_filter,Finset.mem_univ,true_and]
      split <;> omega
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcost i
    have count (S : Finset E) : (∑ i : E, if i ∈ S then 1 else (0:ℕ)) = S.card := by
      rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      count,count,Finset.sum_add_distrib,Finset.sum_ite_eq' _ a,
      ite_eq_left (Finset.mem_univ a)] at h
    unfold labelDegree
    exact h
  rw [basic_card] at hprice
  omega


/-- No assignment of degree eight with a repeated link can have a
nonzero cell at distance four from a degree-six row. -/
theorem upper_binary {m n : Pattern} (h : rising m n) (a : E) : (n a : ℕ) ≤ 1 := by
  exact exchange_binary h.1 (six_binary h.1 h.2.1)
    (by rw [h.2.1,h.2.2.1]; decide) h.2.2.2 (by rw [h.2.1,h.2.2.1]; decide) a

theorem repeated_both {m n : Pattern} (hm : labelDegree m = 6)
    (hn : labelDegree n = 8) (hd : labelDistance m n = 4)
    (a : E) (ha : 2 ≤ (n a : ℕ)) :
    actualCell m n = 0 ∧ actualCell n m = 0 := by
  have hz : actualCell m n = 0 := by
    by_contra hc
    have := upper_binary (m := m) (n := n) ⟨hc,hm,hn,hd⟩ a
    omega
  exact ⟨hz,(actualCell_comm _ _).trans hz⟩

theorem repeated_eight_both {m n : Pattern} (hm : labelDegree m = 8)
    (hn : labelDegree n = 8) (hd : labelDistance m n = 4)
    (hb : ∀ e, (m e : ℕ) ≤ 1) (a : E) (ha : 2 ≤ (n a : ℕ)) :
    actualCell m n = 0 ∧ actualCell n m = 0 := by
  have hz : actualCell m n = 0 := by
    by_contra hc
    have := exchange_binary hc hb (by omega) hd (by omega) a
    omega
  exact ⟨hz,(actualCell_comm _ _).trans hz⟩

private def allowed (m n : Pattern) : Prop :=
  (labelDegree m = 6 ∨ ∀ e, (m e : ℕ) ≤ 1) →
    labelDegree n < labelDegree m + 4 → labelDistance m n = 4 →
    labelDegree m + labelDegree n ≤ 16 → ∀ e, (n e : ℕ) ≤ 1

private lemma keep {m n : Pattern} (hc : actualCell m n ≠ 0) : allowed m n := by
  intro hb
  exact exchange_binary hc (hb.elim (six_binary hc) id)

/-- Delete both orders of the zero entries from the original sum. -/
def keepPair (p : Pattern × Pattern) : Prop := allowed p.1 p.2 ∧ allowed p.2 p.1

def reduced (S : Finset (Pattern × Pattern)) : Finset (Pattern × Pattern) := by
  classical
  exact S.filter keepPair

theorem retained_exact (S : Finset (Pattern × Pattern)) :
    (∑ p ∈ S, actualCell p.1 p.2) = ∑ p ∈ reduced S, actualCell p.1 p.2 := by
  classical
  symm
  refine Finset.sum_subset (show reduced S ⊆ S from Finset.filter_subset _ _) ?_
  rintro ⟨m,n⟩ hp hx
  by_contra hc
  have hr : actualCell n m ≠ 0 := by rwa [actualCell_comm]
  apply hx
  exact Finset.mem_filter.mpr ⟨hp,keep hc,keep hr⟩

open Aperanton.RaisedWilsonPairs4D (taylorTotal)

open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx walkFam sqChar lineChar)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks walkLinks_injective
  walkJ_val_of_mem walkJ_val_of_not_mem)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (charPlaq_one)

theorem walk_value_one (w : WalkIdx) : physicalBlock (walkPattern w) 1 1 = 4 := by
  have hi : walkFam w 1 = 2 := by
    cases w with
    | inl p =>
      change sqChar p 1 = 2
      simp [sqChar,plaquetteHolonomy3D,charPlaq_one]
    | inr l =>
      change lineChar l 1 = 2
      simp [lineChar,walkVal,lineWalk,dirVal,charPlaq_one]
  rw [physicalBlock_walk,hi]
  norm_num

private lemma walk_balanced (w : WalkIdx) : balanced (walkLinks w) := by
  intro z
  have hs : Even (starCount z (walkPattern w)) := by
    refine Nat.not_odd_iff_even.mp fun ho ↦ ?_
    have hx := odd_star_vanishes (walkPattern w) z 1 1 ho
    rw [walk_value_one] at hx
    norm_num at hx
  have h (e : E) : (if touches z e then (walkPattern w e : ℕ) else 0) =
      if e ∈ walkLinks w then (if touches z e then 1 else 0) else 0 := by
    unfold walkPattern
    by_cases he : e ∈ walkLinks w
    · rw [ite_eq_left he,walkJ_val_of_mem he]
    rw [ite_eq_right he,walkJ_val_of_not_mem he]
    simp
  unfold starCount at hs
  simp_rw [h] at hs
  rwa [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at hs

/-- A six-edge balanced support cannot contain even a winding four-walk. -/
theorem six_overlap {S : Finset E} (hs : S.card = 6) (hb : balanced S)
    (w : WalkIdx) : (S ∩ walkLinks w).card ≤ 3 := by
  have hw := four_walk_size w
  by_contra! hx
  have he : S ∩ walkLinks w = walkLinks w :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hsub : walkLinks w ⊆ S := by
    intro e he'
    have hm : e ∈ S ∩ walkLinks w := by rwa [he]
    exact (Finset.mem_inter.mp hm).1
  have ha := (minimal_six S hs hb).2.2 _ hsub (Finset.card_pos.mp (by omega)) (walk_balanced w)
  rw [ha,hs] at hw
  contradiction

/-- The two actual labels determine the walk and the complete set of
losses. This includes two losses on one face in the equal-degree case. -/
theorem move_identified {w : WalkIdx} {s t : Finset E} {m n : Pattern}
    (hm : m = binary s) (ht : t ⊆ s ∩ walkLinks w)
    (hn : ∀ e, (n e : ℕ) = if e ∈ t then 0 else
      if e ∈ walkLinks w then (m e : ℕ) + 1 else (m e : ℕ)) :
    support m = s ∧ oddEdges m n = walkLinks w ∧
      (Finset.univ.filter fun e ↦ n e < m e) = t := by
  have hk : support m = s := by rw [hm,binary_support]
  have h (e : E) (he : e ∈ t) : (m e : ℕ) = 1 ∧ e ∈ walkLinks w := by
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp (ht he)
    exact ⟨by simp [hm,binary,ha],hb⟩
  refine ⟨hk,?_,?_⟩
  · ext e
    simp only [oddEdges,Finset.mem_filter,Finset.mem_univ,true_and,hn]
    by_cases he : e ∈ t
    · obtain ⟨ha,hb⟩ := h e he
      rw [ite_eq_left he,ha]
      exact iff_of_true (by decide) hb
    rw [ite_eq_right he]
    by_cases hi : e ∈ walkLinks w
    · rw [ite_eq_left hi]
      exact iff_of_true (by omega) hi
    rw [ite_eq_right hi]
    exact iff_of_false (by omega) hi
  · ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases he : e ∈ t
    · have hv := hn e
      rw [ite_eq_left he] at hv
      have := (h e he).1
      exact iff_of_true (by omega) he
    have hv := hn e
    rw [ite_eq_right he] at hv
    exact iff_of_false (by split at hv <;> omega) he

theorem walk_code_unique {u v : WalkIdx} {m n : Pattern}
    (hu : oddEdges m n = walkLinks u) (hv : oddEdges m n = walkLinks v) : u = v :=
  walkLinks_injective fun e ↦ by rw [← hu,← hv]

/-- Both orders are in the original complement, and the same test
removes each of them without any numerical debit. -/
theorem both_removed {m n : Pattern}
    (hm : labelDegree m = 6 ∨ (labelDegree m = 8 ∧ ∀ e, (m e : ℕ) ≤ 1))
    (hn : labelDegree n = 8) (hd : labelDistance m n = 4)
    (a : E) (ha : 2 ≤ (n a : ℕ)) :
    (m,n) ∈ unpaidPairs ∧ (n,m) ∈ unpaidPairs ∧
    ¬ keepPair (m,n) ∧ ¬ keepPair (n,m) ∧ actualCell m n = 0 ∧ actualCell n m = 0 := by
  have h₁ : n ∉ fourList := fun hx ↦ by have := degree_walk_mem hx; omega
  have hz : ¬ allowed m n := by
    intro h
    rcases hm with h₆ | ⟨h₈,hb⟩
    · have := h (Or.inl h₆) (by omega) hd (by omega) a
      omega
    · have := h (Or.inr hb) (by omega) hd (by omega) a
      omega
  have he : actualCell m n = 0 := Classical.byContradiction fun h ↦ hz (keep h)
  simp only [mem_unpaidPairs]
  exact ⟨Or.inr h₁, Or.inl h₁, fun h ↦ hz h.1, fun h ↦ hz h.2, he, (actualCell_comm _ _).trans he⟩

open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_add_const_mul_self cenForm_self_nonneg)
open private cell_price sp_ct compare_sp physical_ct assignmentWeight_nn from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private sq_le_mul_of_forall_nonneg from
  Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

local notation "μ₃" => sliceHaar3D SU2Group Λ

/-- Double centering of the physical projector, without its temporal weight. -/
def shapeForm (m n : Pattern) : ℝ :=
  cenForm μ₃ spatial (physicalBlock m) (physicalBlock n) / sliceTotal ^ 4

theorem cell_shape (m n : Pattern) :
    actualCell m n = assignmentWeight m * assignmentWeight n * shapeForm m n := by
  rw [shapeForm, ← mul_div_assoc,cell_price]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 4
    (show sliceTotal ≠ 0 from common_probability.1.ne'))).symm

private lemma shape_pos (m n : Pattern) (t : ℝ) :
    0 ≤ shapeForm m m + 2 * t * shapeForm m n + t ^ 2 * shapeForm n n := by
  have h := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
    (fun X Y ↦ physicalBlock m X Y + t * physicalBlock n X Y)
    ((physical_ct m).add (continuous_const.mul (physical_ct n)))
    (fun X Y ↦ by rw [physical_symmetric m X Y,physical_symmetric n X Y])
  rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (physical_ct m) (physical_ct n)] at h
  unfold shapeForm
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  exact div_nonneg h (by positivity)

theorem gram_cell (m n : Pattern) :
    actualCell m n ^ 2 ≤ actualCell m m * actualCell n n := by
  rw [cell_shape m n,cell_shape m m,cell_shape n n,mul_pow]
  exact (mul_le_mul_of_nonneg_left (sq_le_mul_of_forall_nonneg (shape_pos m n))
    (sq_nonneg (assignmentWeight m * assignmentWeight n))).trans_eq (by ring)

/-- Keep the loss in diagonal pricing. This is half the squared distance
between the two centered kernels, times both temporal weights. -/
def separation (m n : Pattern) : ℝ :=
  assignmentWeight m * assignmentWeight n *
    ((shapeForm m m + shapeForm n n) / 2 - shapeForm m n)

theorem separation_nonneg (m n : Pattern) : 0 ≤ separation m n := by
  apply mul_nonneg (mul_nonneg (assignmentWeight_nn _) (assignmentWeight_nn _))
  linarith only [shape_pos m n (-1)]

/-- Sum neighbor weights over the actual ordered fiber, once per entry. -/
def neighborCost (R : Finset (Pattern × Pattern)) : ℝ := by
  classical
  exact ∑ m ∈ R.image Prod.fst, assignmentWeight m * shapeForm m m *
    ∑ p ∈ R.filter (fun p ↦ p.1 = m), assignmentWeight p.2

set_option maxHeartbeats 1500000 in
-- The transposed order occurs with the weight of the other endpoint.
theorem ordered_balance (R : Finset (Pattern × Pattern))
    (hs : ∀ p ∈ R, p.swap ∈ R) :
    (∑ p ∈ R, actualCell p.1 p.2) + (∑ p ∈ R, separation p.1 p.2) = neighborCost R := by
  classical
  let a (m n : Pattern) := assignmentWeight m * shapeForm m m * assignmentWeight n
  have hf : neighborCost R = ∑ p ∈ R, a p.1 p.2 := by
    unfold neighborCost
    rw [← Finset.sum_fiberwise_of_maps_to (s := R) (t := R.image Prod.fst)
      (g := Prod.fst) (fun _ h ↦ Finset.mem_image_of_mem Prod.fst h)
      (fun p ↦ a p.1 p.2)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    unfold a
    rw [(Finset.mem_filter.mp hp).2]
  have ht : (∑ p ∈ R, a p.2 p.1) = ∑ p ∈ R, a p.1 p.2 :=
    Finset.sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) hs hs
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have he : 2 * ((∑ p ∈ R, actualCell p.1 p.2) + ∑ p ∈ R, separation p.1 p.2) =
      (∑ p ∈ R, a p.1 p.2) + ∑ p ∈ R, a p.2 p.1 := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [cell_shape,separation]
    unfold a
    ring
  rw [ht,← hf] at he
  linarith only [he]

theorem ordered_price (R : Finset (Pattern × Pattern))
    (hs : ∀ p ∈ R, p.swap ∈ R) :
    (∑ p ∈ R, actualCell p.1 p.2) ≤ neighborCost R :=
  (le_add_of_nonneg_right (Finset.sum_nonneg
    (s := R) (fun p _ ↦ separation_nonneg p.1 p.2))).trans_eq (ordered_balance R hs)

/-- All other ordered entries retain their original assignment weights. -/
theorem retained_unpaid :
    unpaid = vacuum ^ 2 * sliceTotal ^ 4 *
      (∑ p ∈ reduced unpaidPairs, actualCell p.1 p.2) -
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2 := by
  rw [unpaid_exact,retained_exact]

theorem reduced_budget
    (h : vacuum ^ 2 * sliceTotal ^ 4 *
        (∑ p ∈ reduced unpaidPairs, actualCell p.1 p.2) -
        (secondForm * sliceTotal / firstForm - firstForm) ^ 2 ≤
          0.003237256129 * fullRoot * sliceTotal ^ 2) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  exact endpoint_sign.mpr (credit_with_square_floor (retained_unpaid.trans_le h))

end
end Aperanton.WilsonHaarContraction4D.SixEightExchange
