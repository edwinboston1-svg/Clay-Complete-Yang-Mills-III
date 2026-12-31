import Aperanton.TheSignedWilsonPredictionOnForestsAndTheClosuresOfAFullLayer4D

/-!
# Removing all other insertions on the actual held ball

The two prescribed exteriors stay fixed. One additive constant is
carried through every subrecord, density, first and second center.
This does not remove another insertion across an unheld exterior.
-/

namespace Aperanton.HeldOriginWilson4D
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D (coreBoxAt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
variable {n : ℕ}
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)

def shiftOn (h : L → Option G) (Y Z : Ω → ℝ) (A : ℝ) :=
  ∀ U, Y (fill h U) = Z (fill h U) + A

variable {Y Z : (Link4D (cube4 M) → SU2Group) → ℝ}
variable {h u v : Link4D (cube4 M) → Option SU2Group} {A : ℝ}

omit [NeZero M] in
theorem shiftOn.next (s : shiftOn h Y Z A) {e : L} (he : h e = none) (q : G) :
    shiftOn (joinPin h e q) Y Z A := by
  intro U
  have hf : fill (joinPin h e q) U = fill h (Function.update U e q) := by
    funext l
    by_cases hl : l = e
    · subst l; simp [fill,joinPin,he]
    simp [fill,joinPin,hl]
  rw [hf,s _]

theorem shiftOn.partition (s : shiftOn h Y Z A) (β t : ℝ) {f g : Ω → ℝ}
    (hf : ∀ U, f (fill h U) = g (fill h U)) :
    parent β h (fun V ↦ PinnedHeadTest4D.tilt Y t V * f V) =
      Real.exp (t * A) * parent β h (fun V ↦ PinnedHeadTest4D.tilt Z t V * g V) := by
  unfold parent
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D χ β (fill h U) * (PinnedHeadTest4D.tilt Y t (fill h U) * f (fill h U)) =
    Real.exp (t * A) *
      (wilsonBoltzmann4D χ β (fill h U) * (PinnedHeadTest4D.tilt Z t (fill h U) * g (fill h U)))
  simp only [PinnedHeadTest4D.tilt, s U, hf U, mul_add, Real.exp_add]
  ring

theorem shiftOn.total (s : shiftOn h Y Z A) (β t : ℝ) :
    parent β h (PinnedHeadTest4D.tilt Y t) =
      Real.exp (t * A) * parent β h (PinnedHeadTest4D.tilt Z t) := by
  simpa only [mul_one] using s.partition β t
    (f := fun _ ↦ 1) (g := fun _ ↦ 1) (fun _ ↦ rfl)

theorem shiftOn.test (s : shiftOn h Y Z A) (β t : ℝ) {f g : Ω → ℝ}
    (hf : ∀ U, f (fill h U) = g (fill h U)) :
    average β t Y h f = average β t Z h g := by
  rw [average,average,meanAt,meanAt,s.partition β t hf,s.total β t,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem shiftOn.center (s : shiftOn h Y Z A) (β t : ℝ) (hz : Continuous Z) :
    average β t Y h Y = average β t Z h Z + A := by
  rw [s.test β t (g := fun V ↦ Z V + A) s]
  let w := fun U ↦ wilsonBoltzmann4D χ β (fill h U) * PinnedHeadTest4D.tilt Z t (fill h U)
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hz)).comp (pin_field h)
  have hw₀ : 0 < ∫ U, w U ∂π₀ := denominator_pos β t hz h
  have he (f : Ω → ℝ) : average β t Z h f =
      (∫ U, w U * f (fill h U) ∂π₀) / ∫ U, w U ∂π₀ := by
    simp only [average, meanAt, parent, w, mul_assoc]
    rfl
  rw [he,he]
  simp only [mul_add]
  have hi : Integrable (fun U ↦ w U * Z (fill h U)) π₀ :=
    integrable_cont (hw.mul (hz.comp (pin_field h)))
  rw [integral_add hi ((integrable_cont hw).mul_const _), integral_mul_const,add_div,
    mul_div_cancel_left₀ _ hw₀.ne']

theorem shiftOn.observed (s : shiftOn h Y Z A) (β t : ℝ) {e : L} (he : h e = none)
    (q : G) : predictive β t Y h e q = predictive β t Z h e q := by
  change mass β h e (PinnedHeadTest4D.tilt Y t) q / parent β h (PinnedHeadTest4D.tilt Y t) =
    mass β h e (PinnedHeadTest4D.tilt Z t) q / parent β h (PinnedHeadTest4D.tilt Z t)
  rw [mass_append,mass_append,s.total β t]
  change parent β (joinPin h e q) (PinnedHeadTest4D.tilt Y t) / _ = _
  rw [(s.next he q).total β t, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem shiftOn.masked (s : shiftOn h Y Z A) (su : shiftOn u Y Z A)
    (β t : ℝ) (hz : Continuous Z) (B : Set Ω) :
    average β t Y h (B.indicator (fun U ↦ Y U - average β t Y u Y)) =
    average β t Z h (B.indicator (fun U ↦ Z U - average β t Z u Z)) := by
  apply s.test
  intro U
  by_cases hx : fill h U ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    simp only [s U,su.center β t hz,add_sub_add_right_eq_sub]
  rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

theorem shiftOn.both (s : shiftOn h Y Z A) (su : shiftOn u Y Z A)
    (β t : ℝ) (hz : Continuous Z) {e : L} (he : h e = none) (q : G) (d : ℝ) :
    retainedAt β t Y u h e q d = retainedAt β t Z u h e q d ∧
      omitted β t Y u h e q d = omitted β t Z u h e q d := by
  have hq := s.next he q
  have hi (B : Set Ω) := congrArg₂ (fun a b : ℝ ↦ a - b)
    (hq.masked su β t hz B) (s.masked su β t hz B)
  refine ⟨?_,hi _⟩
  have hh := hi (goodStar e d)
  rw [child_average,child_average] at hh
  exact hh

theorem shiftOn.run (s : shiftOn h Y Z A) (su : shiftOn u Y Z A)
    (β t : ℝ) (hz : Continuous Z) (d : ℝ) (clean : Bool) (es : List L)
    (hn : es.Nodup) (hh : ∀ l ∈ es, h l = none) :
    runCost β Y u d clean es h t = runCost β Z u d clean es h t := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hne,hn'⟩ := List.nodup_cons.mp hn
    have he := hh e List.mem_cons_self
    rw [runCost,runCost]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hf (l) (hl : l ∈ es) : joinPin h e q l = none := by
      rw [joinPin,Function.update_of_ne (show l ≠ e by rintro rfl; contradiction)]
      exact hh l (List.mem_cons_of_mem _ hl)
    obtain ⟨hc,hb⟩ := s.both su β t hz he q d
    dsimp only
    rw [s.observed β t he, hc, hb, ih (s.next he q) hn' hf]

theorem shiftOn.variance (s : shiftOn h Y Z A) (β t : ℝ)
    (hy : Continuous Y) (hz : Continuous Z) :
    remaining β t Y h = remaining β t Z h := by
  have ha (K : Ω → ℝ) (hc : Continuous K) :
      average β t K h (fun V ↦ (K V - average β t K h K)^2) = remaining β t K h := by
    rw [residual_square β t hc,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  rw [← ha Y hy,← ha Z hz]
  apply s.test
  intro U
  simp only [s U,s.center β t hz,add_sub_add_right_eq_sub]

theorem shiftOn.wall (s : shiftOn u Y Z A) (β t : ℝ) (hz : Continuous Z) (T : Finset L) :
    wallEnergy β t Y u T = wallEnergy β t Z u T := by
  apply s.test
  intro U
  let k := fasten T u (fill u U)
  have sk : shiftOn k Y Z A := by
    intro W
    have eq : fill u (fill k W) = fill k W := by
      funext l
      by_cases hl : l ∈ T <;> cases he : u l <;> simp [fill,k,fasten,he,hl]
    simpa only [eq] using s (fill k W)
  have hw := sk.masked s β t hz Set.univ
  simp only [Set.indicator_univ] at hw
  exact congrArg (fun a : ℝ ↦ a^2) hw

def origin (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool)
    (z : Λ) (u v : L → Option G) :=
  mixed β (source β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ z)) u v

theorem selected (β : ℝ) {R : ℕ} (hR : 4 ≤ R) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (x : Fin n → Λ) (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (j : Fin n) (hu : throughRadius (x j) (4 * R / 5) u) (v : L → Option G) :
    ∃ A, shiftOn u (mixed β (source β R c b σ x) u v)
      (origin β R c (b j) (σ j) (x j) u v) A := by
  let F := fun (i : Fin n) ↦ source β R c
    (fun _ : Fin 1 ↦ b i) (fun _ ↦ σ i) (fun _ ↦ x i)
  have hF (U : Ω) : source β R c b σ x U = ∑ i, F i U := by
    simp [F,source,amplitude]
  have frozen (i : Fin n) (hi : i ≠ j) (U : Ω) : F i (fill u U) = F i (fill u 1) := by
    apply outside_fixed (fun l ↦ u l = none)
    · intro l hl
      have hd := (distinct_inputs R x hs).2 j i hi.symm l.1
        (((hu l).mp hl).trans (by omega))
      exact (both_miss β R c (fun _ : Fin 1 ↦ b i)
        (fun _ ↦ σ i) (fun _ ↦ x i) l
        (fun _ ↦ show R / 2 + 2 < torusInfDist M (x i) l.1 by omega)).2
    intro l hl
    cases he : u l with
    | none => contradiction
    | some a => simp [fill,he]
  refine ⟨∑ i ∈ Finset.univ.erase j, F i (fill u 1),?_⟩
  intro U
  have he : ∑ i ∈ Finset.univ.erase j, F i (fill u U) =
      ∑ i ∈ Finset.univ.erase j, F i (fill u 1) :=
    Finset.sum_congr rfl (fun i hi ↦ frozen i (Finset.mem_erase.mp hi).1 U)
  unfold origin mixed
  rw [hF,← Finset.sum_erase_add _ _ (Finset.mem_univ j),he]
  unfold F
  ring

/-- With the actual outside fixed, the terminal bound costs epsilon
once per held center, even in the presence of an arbitrary separated
tuple. Every term on the right is still the original clean energy. -/
theorem uniform_singleton {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    q * R ≤ 1 ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (j : Fin n) (u v : Link4D (cube4 M₂) → Option G),
      throughRadius (x j) (4 * R / 5) u → throughRadius (x j) (4 * R / 5) v →
    ∀ (E : ℕ → List (Link4D (cube4 M₂))),
      (∀ i ≤ 5, (E i).Nodup ∧ ∀ l, l ∈ E i ↔ l ∈ nearPair (x j) R D i) →
    let Y := mixed β (source β R c b σ x) u v
    (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (nearPair (x j) R D 0)) ≤
      (∑ i ∈ Finset.range 5, q^i * (2 *
        (∫ s in (0:ℝ)..1, runCost β Y u (1 / 10) true (E i) u (1-s)))) + ε := by
  obtain ⟨D,P,hD,hP,h⟩ := five_pairs (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (160 * D + 6)] with m hm hg hm₀
  intro R β M₂ q
  have hR : 4 ≤ R ∧ 5 * D ≤ R / 32 := by
    have ht : m + R / 2 ≤ R + 2 := hg.2.1
    omega
  refine ⟨hm.1,?_⟩
  intro n b σ x hs j u v hu hv E he Y
  have hp (a b : Fin n) (h : a ≠ b) : 4 * R < torusInfDist M₂ (x a) (x b) :=
    hg.2.2.2 _ _ (hs a b h)
  let Z := origin β R c (b j) (σ j) (x j) u v
  have hz : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) u v
  obtain ⟨A,ha⟩ := selected β hR.1 c b σ x hp j hu v
  have hw (t : ℝ) : wallEnergy β t Y u (nearPair (x j) R D 0) =
      wallEnergy β t Z u (nearPair (x j) R D 0) := ha.wall β t hz _
  have hr (i) (hi : i ∈ Finset.range 5) (t : ℝ) :
      runCost β Y u (1 / 10) true (E i) u t = runCost β Z u (1 / 10) true (E i) u t := by
    have hi' := (Finset.mem_range.mp hi).le
    obtain ⟨hn,hh⟩ := he i hi'
    apply ha.run ha β t hz _ _ _ hn
    intro l hl
    apply (hu l).mpr
    have hd' := (Finset.mem_filter.mp ((hh l).mp hl)).2
    unfold radius Nat.dist at hd'
    have ht := (Nat.mul_le_mul_right D hi').trans hR.2
    omega
  have hsum :
      (∑ i ∈ Finset.range 5, q^i * (2 *
        (∫ s in (0:ℝ)..1, runCost β Y u (1 / 10) true (E i) u (1-s)))) =
      (∑ i ∈ Finset.range 5, q^i * (2 *
        (∫ s in (0:ℝ)..1, runCost β Z u (1 / 10) true (E i) u (1-s)))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hr i hi]
  have h₁ := hm.2 1 (fun _ ↦ b j) (fun _ ↦ σ j) (fun _ ↦ x j)
    (fun a b h ↦ False.elim (h (Subsingleton.elim a b))) 0 u v hu hv E he
  rw [hsum]
  simp only [hw]
  simp only [Nat.cast_one, mul_one] at h₁
  exact h₁

/-- Separate fillings, one common cutoff. This sums the held wall squares.
It makes no independence claim about the unheld exterior. -/
theorem all_centers {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    q * R ≤ 1 ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    (∀ j t, remaining β t (Y j) (u j) = remaining β t (Z j) (u j)) ∧
    (∀ j i, i ≤ 5 → ∀ clean t,
      runCost β (Y j) (u j) (1 / 10) clean (E j i) (u j) t =
      runCost β (Z j) (u j) (1 / 10) clean (E j i) (u j) t) ∧
    (∑ j, ∫ s in (0:ℝ)..1, wallEnergy β (1-s) (Y j) (u j) (nearPair (x j) R D 0)) ≤
      (∑ j, ∑ i ∈ Finset.range 5, q^i * (2 *
        (∫ s in (0:ℝ)..1, runCost β (Z j) (u j) (1 / 10) true (E j i) (u j) (1-s)))) +
        ε * n := by
  obtain ⟨D,P,hD,hP,h⟩ := uniform_singleton (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (160 * D + 6)] with m hm hg hm₀
  intro R β M₂ q
  have hR : 4 ≤ R ∧ 5 * D ≤ R / 32 := by
    have ht : m + R / 2 ≤ R + 2 := hg.2.1
    omega
  refine ⟨hm.1,?_⟩
  intro n b σ x hs u v hu hv E he Y Z
  have hp (a b : Fin n) (h : a ≠ b) : 4 * R < torusInfDist M₂ (x a) (x b) :=
    hg.2.2.2 _ _ (hs a b h)
  have hz (j) : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hr (j i) (hi : i ≤ 5) (clean : Bool) (t : ℝ) :
      runCost β (Y j) (u j) (1 / 10) clean (E j i) (u j) t =
      runCost β (Z j) (u j) (1 / 10) clean (E j i) (u j) t := by
    obtain ⟨A,ha⟩ := selected β hR.1 c b σ x hp j (hu j) (v j)
    obtain ⟨hn,hh⟩ := he j i hi
    apply ha.run ha β t (hz j) _ _ _ hn
    intro l hl
    apply (hu j l).mpr
    have hd' := (Finset.mem_filter.mp ((hh l).mp hl)).2
    unfold radius Nat.dist at hd'
    have ht := (Nat.mul_le_mul_right D hi).trans hR.2
    omega
  refine ⟨?_,hr,?_⟩
  · intro j t
    obtain ⟨A,ha⟩ := selected β hR.1 c b σ x hp j (hu j) (v j)
    exact ha.variance β t (mixed_cont β (source_cont _ _ _ _ _ _) _ _) (hz j)
  have ep : ε * (n : ℝ) = ∑ _j : Fin n, ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [ep, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine (hm.2 n b σ x hs j (u j) (v j) (hu j) (hv j) (E j) (he j)).trans_eq ?_
  apply congrArg (· + ε)
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  change q^i * (2 * (∫ s in (0:ℝ)..1,
    runCost β (Y j) (u j) (1 / 10) true (E j i) (u j) (1-s))) = _
  simp only [hr j i (Finset.mem_range.mp hi).le]

end
end Aperanton.HeldOriginWilson4D
