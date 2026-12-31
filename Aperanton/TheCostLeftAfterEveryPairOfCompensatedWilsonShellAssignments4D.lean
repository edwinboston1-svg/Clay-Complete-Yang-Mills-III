import Aperanton.ContractionOfTheCompensatedCostAcrossTwoWilsonShells4D

/-!
# The remainder after all the squared prediction discounts

Two disjoint incident stars give a quantitative limit on the explicit
comparison using the action range. The estimate is uniform even in
the assignments chosen to make the integrated differences largest.
A separate estimate charges changes of first-row pins after local
gauge rotations. Three free links on each of a family of faces force
a cubic cost for that rule. The two restrictions concern the estimates.
The signed wall response for arbitrary exteriors remains open.
-/

namespace Aperanton.WilsonTransportLoss4D
open Aperanton.WilsonPriceTransport4D
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonPeak4D
open Aperanton.WilsonInnerRecord4D (localHead shell outer inside_rim outer_screen
  edge edge_cont mix)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.WilsonNextWall4D
open Aperanton.WilsonWallCutoff4D
open Aperanton.WilsonReturnBand4D
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_add_right)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary su2_abs_charPlaq_le_two)
open Aperanton.WilsonPinnedFlux4D
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonTiltOriginCheck4D
open Aperanton.WilsonFifthLength4D
open Aperanton.WilsonLateTilt4D
open Aperanton.WilsonRingLoss4D
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn)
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
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integral_pos_cont integrable_cont)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1

local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

theorem stars {T : Finset L} (hM : 2 ≤ M) {e f : L}
    (he : e ∈ T) (hf : f ∈ T) (hd : 1 < torusInfDist M e.1 f.1) :
    12 ≤ (touches T).card := by
  have ha (l : L) : 6 ≤ (touches {l}).card := six_faces hM (Finset.singleton_nonempty l)
  have h₀ : Disjoint (touches {e}) (touches {f}) := by
    rw [Finset.disjoint_left]
    intro p h k
    obtain ⟨a,hl,hs⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨b,hr,ht⟩ := (Finset.mem_filter.mp k).2
    rw [Finset.mem_singleton.mp hs] at hl
    rw [Finset.mem_singleton.mp ht] at hr
    exact (not_le.mpr hd) (face_dist p hl hr)
  have inc {l : L} (h : l ∈ T) : touches {l} ⊆ touches T := by
    intro p hp
    obtain ⟨a,hl,hs⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hl,(Finset.mem_singleton.mp hs).symm ▸ h⟩
  have hc := Finset.card_le_card (Finset.union_subset (inc he) (inc hf))
  rw [Finset.card_union_of_disjoint h₀] at hc
  exact le_trans (Nat.add_le_add (ha e) (ha f)) hc

theorem twelve (x : Λ) {a : ℕ} (ha : 2 ≤ a) (hm : 2 * a ≤ M) :
    12 ≤ (touches (shell x a)).card := by
  let y : Λ := fun _ ↦ (a : ZMod M)
  let z : Λ := fun i ↦ if i = 0 then a else 0
  have hc : RescaledOffDiagShellBound4D.torusCoordDist M 0 (a : ZMod M) = a := by
    have hl : a < M := by omega
    have hn : (a:ZMod M) ≠ 0 := ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt hl];omega)
    unfold RescaledOffDiagShellBound4D.torusCoordDist
    rw [zero_sub,sub_zero,ZMod.neg_val,ite_eq_right hn,ZMod.val_natCast_of_lt hl]
    omega
  have h (w : Λ) (h₀ : w 0 = a) (h₁ : ∀ i, w i = a ∨ w i = 0) :
      (w + x,0) ∈ shell x a := by
    have hw : torusInfDist M 0 w = a := by
      unfold torusInfDist
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · rcases h₁ i with hi|hi
        · rw [hi]
          exact hc.le
        rw [hi]
        change RescaledOffDiagShellBound4D.torusCoordDist M 0 0 ≤ a
        simp [RescaledOffDiagShellBound4D.torusCoordDist]
      have h₂ := Finset.le_sup (s := Finset.univ)
        (f := fun d ↦ RescaledOffDiagShellBound4D.torusCoordDist M ((0:Λ) d) (w d))
        (Finset.mem_univ (0:Fin 4))
      rw [h₀] at h₂
      exact hc.ge.trans h₂
    have he : torusInfDist M x (w+x) = a := by
      simpa only [zero_add] using (torusInfDist_add_right M 0 w x).trans hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  refine stars (by omega) (h z (by simp [z]) (fun i ↦ by by_cases hi : i = 0 <;> simp [z,hi]))
    (h y rfl (fun _ ↦ Or.inl rfl)) ?_
  change 1 < torusInfDist M (z+x) (y+x)
  rw [torusInfDist_add_right]
  refine lt_of_lt_of_le (b := a) ha ?_
  unfold torusInfDist
  have h₂ := Finset.le_sup (s := Finset.univ)
    (f := fun d ↦ RescaledOffDiagShellBound4D.torusCoordDist M (z d) (y d))
    (Finset.mem_univ (1:Fin 4))
  have he : z 1 = 0 := by simp [z]
  rw [he] at h₂
  exact hc.ge.trans h₂

theorem pair_fraction {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 0 < R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    {T : Finset L} (ht : 12 ≤ (touches T).card) :
    fraction β T ≤ 1 / (P * (R:ℝ)^4)^4 := by
  have he : 2 * (β * (53899 / 2500)) ≤ 4 * |β| * (touches T).card := by
    have h : (12:ℝ) ≤ (touches T).card := by exact_mod_cast ht
    linarith only [le_abs_self β,mul_le_mul_of_nonneg_left h (abs_nonneg β),abs_nonneg β]
  have hu : P * (R:ℝ)^4 ≤ Real.exp (β * (53899 / 2500)) := by
    rw [Real.exp_neg] at hq
    rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv]
    linarith only [hq]
  have hz : (P * (R:ℝ)^4)^2 ≤ ratio β T := by
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
    rw [sq,← Real.exp_add,← two_mul]
    exact Real.exp_le_exp.mpr he
  rw [fraction,← one_div,show (P * (R:ℝ)^4)^4 = ((P * (R:ℝ)^4)^2)^2 from pow_mul _ 2 2]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hz 2)

theorem price_le (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : Finset L) {A : ℝ}
    (ha : ∀ U V : Ω, |H U - H V| ≤ A) :
    localPrice β H u T ≤ A ∧ ∀ V W : Ω, gain β H u T V W ≤ A^2 := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.continuousOn
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hi (t : ℝ) (U : Ω) : redraw β t H T u H U ≤ H y :=
    (ordered_mean β t hh (fasten T u U) hh (g := fun _ ↦ H y) continuous_const
      (fun _ ↦ hy (Set.mem_univ _))).trans_eq
        (mean_on_fiber β t hh _ _ _ (fun _ ↦ rfl))
  have lo (t : ℝ) (U : Ω) : H z ≤ redraw β t H T u H U :=
    (mean_on_fiber β t hh (fasten T u U) (fun _ ↦ H z) _ (fun _ ↦ rfl)).symm.trans_le
      (ordered_mean β t hh _ continuous_const hh (fun _ ↦ hz (Set.mem_univ _)))
  have hw : H y - H z ≤ A := (le_abs_self _).trans (ha y z)
  constructor
  · have he : upper β H u T ≤ H y := by
      apply csSup_le (Set.univ_nonempty.image _)
      rintro _ ⟨U,_,rfl⟩
      exact hi _ _
    have hl : H z ≤ lower β H u T := by
      apply le_csInf (Set.univ_nonempty.image _)
      rintro _ ⟨U,_,rfl⟩
      exact lo _ _
    have hf : 0 ≤ ∫ t in (0:ℝ)..1, floorV β H u T t := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro t _
      apply le_csInf (Set.univ_nonempty.image _)
      rintro _ ⟨U,_,rfl⟩
      exact remaining_nonneg β t hh _
    exact (sub_le_self _ hf).trans ((sub_le_sub he hl).trans hw)
  intro V W
  have hc (U : Ω) : Continuous (fun t ↦ redraw β t H T u H U) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β (fasten T u U) hh t).continuousAt
  have e : (∫ t in (0:ℝ)..1, A^2) = A^2 := by simp
  refine le_trans ?_ e.le
  apply intervalIntegral.integral_mono_on zero_le_one
    ((((hc V).sub (hc W)).pow 2).intervalIntegrable _ _) intervalIntegrable_const
  intro t _
  change (redraw β t H T u H V - redraw β t H T u H W)^2 ≤ A^2
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact abs_sub_le_iff.mpr ⟨(sub_le_sub (hi _ _) (lo _ _)).trans hw,
    (sub_le_sub (hi _ _) (lo _ _)).trans hw⟩

theorem allowance (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : ℕ → Finset L) (d a : ℕ) (V W : ℕ → Ω)
    {A : ℝ} (ha : ∀ U V : Ω, |H U - H V| ≤ A) {r : ℝ}
    (h : ∀ i < a, fraction β (T (d + i)) ≤ r) :
    0 ≤ localPrice β H u (T (d+a)) - balance β H u T d a V W ∧
    localPrice β H u (T (d+a)) - balance β H u T d a V W ≤
      (a:ℝ)*r*(A + A^2/4) := by
  have hc : credit β H u T d a V W ≤ (1 - keep β T d a) * (A^2/4) ∧
      1 - keep β T d a ≤ (a:ℝ)*r := by
    induction a with
    | zero => simp [keep, credit]
    | succ a ih =>
      obtain ⟨h₁,h₂⟩ := ih fun i hi ↦ h i (by omega)
      have he : keep β T d (a+1) = keep β T d a * (1 - fraction β (T (d+a))) :=
        Finset.prod_range_succ _ _
      have e := (price_le β hh u (T (d+a)) ha).2 (V a) (W a)
      have e' := mul_le_mul_of_nonneg_left e
        (mul_nonneg (keep_range β T d a).1 (range_fraction β (T (d+a))).1.le)
      rw [he,credit,Finset.sum_range_succ,Nat.cast_succ]
      unfold credit at h₁
      constructor
      · linarith only [h₁,e']
      linarith only [h₂,mul_le_mul (keep_range β T d a).2
        (h a (by omega)) (range_fraction _ _).1.le zero_le_one]
  have hn := sub_nonneg.mpr (keep_range β T d a).2
  unfold balance
  rw [show ∀ p q v : ℝ, p - (q * p - v) = (1-q)*p + v from by intros; ring]
  have h₀ : 0 ≤ A := (abs_nonneg _).trans (ha 1 1)
  refine ⟨add_nonneg (mul_nonneg hn (lower_cost β hh u _)) (credit_nonneg _ _ _ _ _ _ _ _),
    (add_le_add (mul_le_mul_of_nonneg_left (price_le β hh u _ ha).1 hn) hc.1).trans ?_⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right hc.2 (by positivity)

def coefficient (c : Bool → ℝ) (b₀ : ℝ) :=
  1024 * (|(c false)⁻¹| + |(c true)⁻¹|) + 20736 * |costSlope b₀|

def limitCost (P A : ℝ) (R : ℕ) :=
  (A + A^2/4) / (P^4 * (R:ℝ)^5)

theorem comparison_loss {P β : ℝ} (hp : 0 < P) {R d a : ℕ} (hr : 128 ≤ R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (ha : a ≤ R) {H : Ω → ℝ} (hh : Continuous H) (u : L → Option G)
    (T : ℕ → Finset L) (h : ∀ i < a, 12 ≤ (touches (T (d + i))).card)
    (V W : ℕ → Ω) {A : ℝ} (hn : 0 ≤ A) (hs : ∀ U V, |H U - H V| ≤ A * (R : ℝ) ^ 5) :
    let z := localPrice β H u (T (d+a)) - balance β H u T d a V W
    0 ≤ z ∧ z ≤ limitCost P A R := by
  intro z
  have hr' : 0 < R := by omega
  have he := allowance β hh u T d a V W hs
    (fun i hi ↦ pair_fraction hp hr' hq (h i hi))
  have e : A * (R:ℝ)^5 ≤ A * (R:ℝ)^10 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ R by omega)) (by decide : 5 ≤ 10)) hn
  refine ⟨he.1,he.2.trans ?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast ha : (a:ℝ) ≤ R)
    (by positivity)) (add_le_add e (le_refl _)) (by positivity) (by positivity)).trans_eq ?_
  unfold limitCost
  field_simp

theorem prices_left {P β b₀ : ℝ} (hp : 0 < P) {R d a : ℕ} (hr : 128 ≤ R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hb : |β| ≤ costSlope b₀ * R)
    (hM : 2 * R ≤ M) (hd : d + a ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) (V W : ℕ → Ω) :
    let L₀ := limitCost P (coefficient c b₀) R
    let G₁ := innerPrice β R (d+a) c b σ x - balance β (localHead β R c b σ x)
      blank (fun i ↦ inward R i x) d a V W
    (0 ≤ G₁ ∧ G₁ ≤ L₀) ∧
    ∀ {u v : L → Option G}, throughRadius x (4 * R / 5) u →
      throughRadius x (4 * R / 5) v →
      ∀ V' W' : ℕ → Ω,
      let G₂ := outerPrice β R (d+a) x u v - balance β (edge β u v) u
        (fun i ↦ outward R i x) d a V' W'
      0 ≤ G₂ ∧ G₂ ≤ L₀ := by
  intro L₀ G₁
  have hn : 0 ≤ coefficient c b₀ := by unfold coefficient; positivity
  have hl : R / 2 < M := by omega
  constructor
  · have hc : Continuous (localHead β R c b σ x) := source_cont _ _ _ _ _ _
    refine comparison_loss hp hr hq (by omega) hc blank (fun i ↦ inward R i x)
      (d := d) (a := a) ?_ V W hn ?_
    · intro i hi
      exact twelve x (a := 3*R/5-(d+i)) (by omega) (by omega)
    intro U Z
    refine (PinnedHeadTest4D.oscillation β hl c (fun _ : Fin 1 ↦ b)
      (fun _ ↦ σ) (fun _ ↦ x) U Z).trans ?_
    refine (tuple_price (by omega : 1 ≤ R) c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ)).trans ?_
    rw [Nat.cast_one,mul_one]
    unfold coefficient
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  intro u v hu hv V' W' G₂
  refine comparison_loss hp hr hq (by omega) (edge_cont β u v) u
    (fun i ↦ outward R i x) (d := d) (a := a) ?_ V' W' hn ?_
  · intro i hi
    exact twelve x (a := 3*R/5+(d+i)) (by omega) (by omega)
  intro U Z
  refine (WilsonInnerRecord4D.edge_range β hr hl hu hv U Z).trans ?_
  have he : |β| ≤ |costSlope b₀| * R :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hm : 20736 * |β| * (R:ℝ)^3 ≤ 20736 * |costSlope b₀| * (R:ℝ)^4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 20736)) (by positivity : 0 ≤ (R:ℝ)^3)).trans_eq ?_
    ring
  unfold coefficient
  exact hm.trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ R by omega))
      (by decide : 4 ≤ 5)) (by positivity) (by positivity))

theorem tiny {P ε : ℝ} (hp : 0 < P) (hε : 0 < ε) (A : ℝ) :
    ∃ r : ℕ, ∀ R : ℕ, r ≤ R → limitCost P A R ≤ ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt ((A + A^2/4)/(ε*P^4))
  refine ⟨r+1,?_⟩
  intro R hR
  have hr' : 0 < R := by omega
  have h : (r:ℝ) ≤ (R:ℝ)^5 := (by exact_mod_cast (show r ≤ R by omega) : (r:ℝ) ≤ R).trans
    (by
      simpa using (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ R by omega) : (1:ℝ) ≤ R)
        (by decide : 1 ≤ 5)))
  rw [limitCost,div_le_iff₀ (by positivity),← mul_assoc]
  exact (div_le_iff₀' (by positivity)).mp (hr.le.trans h)

set_option maxHeartbeats 1800000 in
-- Compare the terminal prices to both sums with independent assignments at each origin.
theorem physical_loss {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    (ht : Tendsto db atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    q * R ≤ 1 ∧ 0 < J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (V W : Fin n → ℕ → Link4D (cube4 M₂) → G),
    let T := fun j i ↦ inward R i (x j)
    let Z' := fun j i ↦ outward R i (x j)
    let B := ∑ j, balance β (localHead β R c (b j) (σ j) (x j)) blank
      (T j) (4*D) J (V j) (W j)
    let price := ∑ j, innerPrice β R (R/32) c (b j) (σ j) (x j)
    let loss := limitCost P (coefficient c b₀) R
    loss ≤ ε ∧ 0 ≤ price - B ∧ price - B ≤ loss*n ∧
    allEnds β q (source β R c b σ x) blank (fun i ↦ joined x R (i * D)) ≤ 2*B ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let B' := ∑ j, balance β (edge β (u j) (v j)) (u j) (Z' j) (4*D) J (V j) (W j)
    let price' := ∑ j, outerPrice β R (R/32) (x j) (u j) (v j)
    0 ≤ price' - B' ∧ price' - B' ≤ loss*n ∧
    A ≤ 2*(B + B') ∧ C ≤ 6*(B + B') + ε*n/4 := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_transport (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  obtain ⟨r,hr⟩ := tiny hP hε (coefficient c b₀)
  filter_upwards [h c ε hε,late_geometry (M₁ := M₁) hℓ hδ hK D hP,
    ht.eventually (gt_mem_nhds zero_lt_one),
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK, eventually_ge_atTop (r+2)]
    with m hm hg ht' hs h₀
  intro R β M₂ q J
  have hr' : 128 ≤ R := hg.1
  have hj : 32 ≤ J := hg.2.1
  have hM : 2*R ≤ M₂ := hg.2.2.1
  have hq : q*R ≤ 1 := hm.1
  have hx : m + R/2 ≤ R + 2 := hs.2.1
  have hb' : |β| ≤ costSlope b₀ * R := beta_band hb hd (by omega) (by omega) ht'.le
  have hj' : 4*D + J = R/32 := by unfold J at hj ⊢; omega
  refine ⟨hq,hm.2.1,?_⟩
  intro n b σ x sep V W T Z' B price loss
  have e (j : Fin n) := prices_left hP hr' hq hb' hM hj'.le c (b j) (σ j) (x j) (V j) (W j)
  have h₁ := hm.2.2 n b σ x sep V W
  have collect (p z : Fin n → ℝ) (he : ∀ j, 0 ≤ p j - z j ∧ p j - z j ≤ loss) :
      0 ≤ (∑ j, p j) - ∑ j, z j ∧ (∑ j, p j) - ∑ j, z j ≤ loss*n := by
    rw [← Finset.sum_sub_distrib]
    refine ⟨Finset.sum_nonneg (fun j _ ↦ (he j).1),?_⟩
    refine (Finset.sum_le_sum (fun j _ ↦ (he j).2)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  have h₂ : 0 ≤ price - B ∧ price - B ≤ loss*n := by
    unfold price B
    apply collect
    intro j
    rw [← hj']
    exact (e j).1
  refine ⟨hr R (by omega),h₂.1,h₂.2,h₁.2.1,?_⟩
  intro u v hu hv E he Y Z A C B' price'
  have h₃ : 0 ≤ price' - B' ∧ price' - B' ≤ loss*n := by
    unfold price' B'
    apply collect
    intro j
    rw [← hj']
    exact (e j).2 (hu j) (hv j) (V j) (W j)
  exact ⟨h₃.1,h₃.2,h₁.2.2 u v hu hv E he⟩


open scoped Quaternion
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
  (exists_quat_eq charPlaq_eq_two_sub)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat quat_mul quat_one norm_quat)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (charPlaq_sub_le)
local notation "Face" => Plaquette4D (cube4 M)

/-- Chordal distance in the unit quaternions. -/
def chord (a b : G) : ℝ := ‖quat a - quat b‖

theorem multiply (a b c d : G) : chord (a*b) (c*d) ≤ chord a c + chord b d := by
  unfold chord
  rw [quat_mul,quat_mul,show quat a * quat b - quat c * quat d =
      (quat a - quat c) * quat b + quat c * (quat b - quat d) from by
          rw [sub_mul,mul_sub,sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,norm_quat,norm_quat,mul_one,one_mul]

theorem reverse_chord (a b : G) : chord a⁻¹ b⁻¹ = chord a b := by
  have he : quat a⁻¹ - quat b⁻¹ = quat a⁻¹ * (quat b - quat a) * quat b⁻¹ := by
    rw [mul_sub,sub_mul,← quat_mul,← quat_mul,← quat_mul,← quat_mul]
    simp [mul_assoc]
  unfold chord
  rw [he,norm_mul,norm_mul,norm_quat,norm_quat,mul_one,one_mul,norm_sub_rev]

omit [NeZero M] in
theorem face_chord (hM : 2 ≤ M) (p : Face) (U V : Ω) (z : L → ℝ)
    (h : ∀ e ∈ plaqBoundary p, chord (U e) (V e) ≤ z e) :
    |χ (plaquetteHolonomy4D U p) - χ (plaquetteHolonomy4D V p)| ≤
      2 * ∑ e ∈ plaqBoundary p, z e := by
  have hc (v w : G) : |χ v - χ w| ≤ 2 * chord v w := by
    rw [abs_sub_le_iff]
    exact ⟨charPlaq_sub_le _ _,by unfold chord; rw [norm_sub_rev]; exact charPlaq_sub_le _ _⟩
  refine (hc _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  obtain ⟨x, ⟨⟨μ,ν⟩,hlt⟩⟩ := p
  let a : L := (x,μ)
  let b : L := (shiftSite4D x μ,ν)
  let c : L := (shiftSite4D x ν,μ)
  let d : L := (x,ν)
  change ∀ e ∈ ({a,b,c,d} : Finset L), _ at h
  have ha := h a (by simp)
  have hb := h b (by simp)
  have hc' := h c (by simp)
  have hd := h d (by simp)
  change chord (U a * U b * (U c)⁻¹ * (U d)⁻¹) (V a * V b * (V c)⁻¹ * (V d)⁻¹) ≤
    ∑ e ∈ ({a,b,c,d} : Finset L), z e
  have hm := Psychrotes.shiftSite4D_ne_self x μ hM
  have hn := Psychrotes.shiftSite4D_ne_self x ν hM
  have hj : μ ≠ ν := hlt.ne
  have h₁ : a ∉ ({b,c,d} : Finset L) := by simp [a,b,c,d,hj,hn.symm]
  have h₂ : b ∉ ({c,d} : Finset L) := by simp [b,c,d,hj.symm,hm]
  have h₃ : c ∉ ({d} : Finset L) := by simp [c,d,hj]
  rw [Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_insert h₃,Finset.sum_singleton,
    ← add_assoc,← add_assoc]
  exact (multiply _ _ _ _).trans (add_le_add ((multiply _ _ _ _).trans
    (add_le_add ((multiply _ _ _ _).trans (add_le_add ha hb))
      ((reverse_chord _ _).trans_le hc'))) ((reverse_chord _ _).trans_le hd))

/-- Gauges may be chosen separately on the crossing faces. Every free
input of that same face has to remain unchanged for every filling.
Only the pinned bases at distance r+1 occur in the second inequality. -/
def Matches (x : Λ) (r : ℕ) (u v : L → Option G) (z : L → ℝ) : Prop :=
  (∀ e, 0 ≤ z e) ∧ ∀ p : Face, (∃ e ∈ plaqBoundary p, torusInfDist M x e.1 ≤ r) →
    ∃ g : Λ → G, ∀ e ∈ plaqBoundary p,
      (torusInfDist M x e.1 ≤ r → ∀ q, acts g e q = q) ∧
      (torusInfDist M x e.1 = r + 1 →
        chord (acts g e ((v e).getD 1)) ((u e).getD 1) ≤ z e)

theorem face_change (hM : 2 ≤ M) {r : ℕ} {x : Λ} {u v : L → Option G}
    (hu : throughRadius x r u) (hv : throughRadius x r v)
    {z : L → ℝ} (hz : Matches x r u v z) (U V : Ω) (p : Face) :
    |edgeTerm u v U p - edgeTerm u v V p| ≤ 4 * ∑ e ∈ plaqBoundary p, z e := by
  by_cases h : ∃ e ∈ plaqBoundary p, torusInfDist M x e.1 ≤ r
  · obtain ⟨l,hl,h₀⟩ := h
    obtain ⟨g,hg⟩ := hz.2 p ⟨l,hl,h₀⟩
    have hw (W : Ω) : |edgeTerm u v W p| ≤ 2 * ∑ e ∈ plaqBoundary p, z e := by
      have he : edgeTerm u v W p =
          χ (plaquetteHolonomy4D (gaugeTransform4D g (fill v W)) p) -
          χ (plaquetteHolonomy4D (fill u W) p) := by
        rw [edgeTerm,plaquetteHolonomy4D_gaugeTransform,charPlaq_conj]
      rw [he]
      apply face_chord hM
      intro e hp
      change chord (acts g e (fill v W e)) (fill u W e) ≤ z e
      by_cases hd : torusInfDist M x e.1 ≤ r
      · simp [fill,(hv e).mpr hd,(hu e).mpr hd,(hg e hp).1 hd,chord,hz.1 e]
      have ha := face_dist p hl hp
      have hb := torusInfDist_triangle x l.1 e.1
      have hk : torusInfDist M x e.1 = r + 1 := by omega
      have eq (a : L → Option G) (h' : throughRadius x r a) : fill a W e = (a e).getD 1 := by
        unfold fill
        cases hc : a e with
        | none => exact (hd ((h' e).mp hc)).elim
        | some => rfl
      rw [eq v hv,eq u hu]
      exact (hg e hp).2 hk
    exact (abs_sub _ _).trans (by linarith only [hw U,hw V])
  have eq (w : L → Option G) (hw : throughRadius x r w) :
      plaquetteHolonomy4D (fill w U) p = plaquetteHolonomy4D (fill w V) p := by
    apply face_local
    intro l hl
    cases e : w l with
    | none => exact (h ⟨l,hl,(hw l).mp e⟩).elim
    | some => simp [fill,e]
  rw [edgeTerm,edgeTerm,eq u hu,eq v hv,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ ↦ hz.1 e)

theorem six_charges (hM : 2 ≤ M) (z : L → ℝ) :
    (∑ p : Face, ∑ e ∈ plaqBoundary p, z e) = 6 * ∑ e, z e := by
  calc
    _ = ∑ p : Face, ∑ e : L, if e ∈ plaqBoundary p then z e else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter,Finset.sum_const,
        SchurOneLinkRow4D.card_filter_plaqBoundary (N := cube4 M) (fun _ ↦ hM) e,
        nsmul_eq_mul]
      norm_num

theorem pin_chords (β : ℝ) (hM : 2 ≤ M) {R d : ℕ} {x : Λ} {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {z : L → ℝ} (hz : Matches x (4 * R / 5) u v z) :
    outerPrice β R d x u v ≤ 24 * |β| * ∑ e, z e := by
  have he (U V : Ω) : |edge β u v U - edge β u v V| ≤ 24 * |β| * ∑ e, z e := by
    unfold edge
    rw [face_sum,face_sum,zero_add,zero_add,← mul_sub,abs_mul,← Finset.sum_sub_distrib]
    have h : |∑ p, (edgeTerm u v U p - edgeTerm u v V p)| ≤
        ∑ p : Face, 4 * ∑ e ∈ plaqBoundary p, z e :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun p _ ↦ face_change hM hu hv hz U V p)
    rw [← Finset.mul_sum,six_charges hM] at h
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg β)).trans_eq (by ring)
  exact (price_le β (edge_cont β u v) u _ he).1

def pinsAt (x : Λ) (r : ℕ) (u v : L → Option G) (e : L) : ℝ :=
  if torusInfDist M x e.1 = r+1 then chord ((v e).getD 1) ((u e).getD 1) else 0

omit [NeZero M] in
theorem arbitrary_pins (x : Λ) (r : ℕ) (u v : L → Option G) :
    Matches x r u v (pinsAt x r u v) := by
  constructor
  · intro e
    unfold pinsAt chord
    split <;> positivity
  intro p _
  refine ⟨1,?_⟩
  intro e _
  exact ⟨fun _ q ↦ by simp [acts],fun h ↦ by simp [pinsAt,h,acts]⟩

theorem sum_pins (β : ℝ) (hM : 2 ≤ M) {R d n : ℕ} {x : Fin n → Λ}
    {u v : Fin n → L → Option G}
    (hu : ∀ j, throughRadius (x j) (4 * R / 5) (u j))
    (hv : ∀ j, throughRadius (x j) (4 * R / 5) (v j))
    {z : Fin n → L → ℝ} (hz : ∀ j, Matches (x j) (4 * R / 5) (u j) (v j) (z j)) :
    (∑ j, outerPrice β R d (x j) (u j) (v j)) ≤ 24 * |β| * ∑ j, ∑ e, z j e := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ pin_chords β hM (hu j) (hv j) (hz j)

set_option maxHeartbeats 1800000 in
-- Carry the common tilt and all five orders through the first-row estimate.
theorem physical_row {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    let J := R / 32 - 4 * D
    q * R ≤ 1 ∧ 0 < J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ d : ℕ, 4 * D ≤ d → d ≤ R / 32 →
    let B := ∑ j, innerPrice β R d c (b j) (σ j) (x j)
    allEnds β q (source β R c b σ x) blank (fun i ↦ joined x R (i * D)) ≤ 2*B ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    ∀ z : Fin n → Link4D (cube4 M₂) → ℝ,
      (∀ j, Matches (x j) (4 * R / 5) (u j) (v j) (z j)) →
    let K₀ := |β| * ∑ j, ∑ e, z j e
    let B' := ∑ j, outerPrice β R d (x j) (u j) (v j)
    B' ≤ 24 * K₀ ∧ A ≤ 2*(B + 24*K₀) ∧ C ≤ 6*(B + 24*K₀) + ε*n/4 := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_local (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,late_geometry (M₁ := M₁) hℓ hδ hK D hP] with m hm hg
  intro R β M₂ q J
  have hr : 128 ≤ R := hg.1
  have hM : 2*R ≤ M₂ := hg.2.2.1
  refine ⟨hm.1,hm.2.1,?_⟩
  intro n b σ x sep d hd hd' B
  have h₁ := hm.2.2 n b σ x sep d hd hd'
  refine ⟨h₁.1,?_⟩
  intro u v hu hv E he Y Z A C z hz K₀ B'
  have hb : B' ≤ 24 * K₀ := by
    unfold K₀
    rw [← mul_assoc]
    exact sum_pins β (by omega) hu hv hz
  have hh := h₁.2 u v hu hv E he
  exact ⟨hb,hh.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by norm_num)),
    hh.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb)
      (by norm_num)) _)⟩

/-- Test the linkwise rule against a whole planar part of the first
pinned row. The other three edges of each face are free. -/
def sheet (M : ℕ) (r : ℕ) (i : Fin r × Fin r × Fin r) : Site4D (cube4 M) :=
  ![(r : ZMod M),i.1.val,i.2.1.val,i.2.2.val]

def probe (r : ℕ) (i : Fin r × Fin r × Fin r) : L :=
  (shiftSite4D (sheet M r i) 0,1)

def fixedPins (r : ℕ) (q : G) (e : L) : Option G :=
  if torusInfDist M 0 e.1 ≤ r then none else some q

omit [NeZero M] in
theorem pins_free (r : ℕ) (q : G) :
    throughRadius (0 : Λ) r (fixedPins r q) := by
  intro e
  simp [fixedPins]

omit [NeZero M] in
theorem distinct (r : ℕ) (hr : r < M) :
    Function.Injective (probe (M := M) r) := by
  intro i j he
  have h (k : Fin 4) : ((probe (M := M) r i).1 k).val = ((probe (M := M) r j).1 k).val :=
    congrArg (fun l : L ↦ (l.1 k).val) he
  have h₁ : i.1 = j.1 := by
    apply Fin.ext
    have e : ((i.1.val : ZMod M)).val = ((j.1.val : ZMod M)).val := h 1
    simpa only [ZMod.val_natCast_of_lt (lt_trans i.1.isLt hr),
      ZMod.val_natCast_of_lt (lt_trans j.1.isLt hr)] using e
  have h₂ : i.2.1 = j.2.1 := by
    apply Fin.ext
    have e : ((i.2.1.val : ZMod M)).val = ((j.2.1.val : ZMod M)).val := h 2
    simpa only [ZMod.val_natCast_of_lt (lt_trans i.2.1.isLt hr),
      ZMod.val_natCast_of_lt (lt_trans j.2.1.isLt hr)] using e
  have h₃ : i.2.2 = j.2.2 := by
    apply Fin.ext
    have e : ((i.2.2.val : ZMod M)).val = ((j.2.2.val : ZMod M)).val := h 3
    simpa only [ZMod.val_natCast_of_lt (lt_trans i.2.2.isLt hr),
      ZMod.val_natCast_of_lt (lt_trans j.2.2.isLt hr)] using e
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem sheet_dist {r : ℕ} (hm : 2 * (r + 1) ≤ M) (i : Fin r × Fin r × Fin r) :
    let y := sheet (M := M) r i
    torusInfDist M 0 y ≤ r ∧ torusInfDist M 0 (shiftSite4D y 1) ≤ r ∧
    torusInfDist M 0 (shiftSite4D y 0) = r + 1 := by
  intro y
  have h (w : Λ) (s : ℕ) (hw : ∀ k, (w k).val ≤ s) : torusInfDist M 0 w ≤ s := by
    apply Finset.sup_le
    intro k _
    have e (b : ZMod M) : RescaledOffDiagShellBound4D.torusCoordDist M 0 b ≤ b.val := by
      unfold RescaledOffDiagShellBound4D.torusCoordDist
      rw [sub_zero]
      exact min_le_right _ _
    exact (e (w k)).trans (hw k)
  have h₀ (k : Fin 4) : (y k).val ≤ r := by
    have h' (a : Fin r) : (a.val : ZMod M).val ≤ r := by
      rw [ZMod.val_natCast_of_lt (by omega)]
      exact a.isLt.le
    fin_cases k
    · exact (ZMod.val_natCast_of_lt (show r < M by omega)).le
    · exact h' i.1
    · exact h' i.2.1
    · exact h' i.2.2
  have h₁ : shiftSite4D y 0 0 = ((r+1 : ℕ) : ZMod M) := by
    rw [shiftSite4D,Function.update_self]
    exact (Nat.cast_succ r : ((r+1 : ℕ) : ZMod M) = ↑r + 1).symm
  refine ⟨h y r h₀,h _ r ?_,le_antisymm (h _ _ ?_) ?_⟩
  · intro k
    by_cases hk : k = 1
    · subst k
      rw [shiftSite4D,Function.update_self]
      change ((i.1.val : ZMod M)+1).val ≤ r
      rw [← Nat.cast_succ,ZMod.val_natCast_of_lt (by omega)]
      exact i.1.isLt
    rw [shiftSite4D,Function.update_of_ne hk]
    exact h₀ k
  · intro k
    by_cases hk : k = 0
    · subst k
      rw [h₁]
      exact (ZMod.val_natCast_of_lt (show r+1 < M by omega)).le
    rw [shiftSite4D,Function.update_of_ne hk]
    exact (h₀ k).trans (Nat.le_succ _)
  apply le_trans _ (Finset.le_sup (s := Finset.univ)
    (f := fun d ↦ RescaledOffDiagShellBound4D.torusCoordDist M ((0:Λ) d)
      (shiftSite4D y 0 d)) (Finset.mem_univ (0:Fin 4)))
  rw [h₁]
  change r+1 ≤ RescaledOffDiagShellBound4D.torusCoordDist M 0 ((r+1 : ℕ) : ZMod M)
  have h₂ : r+1 < M := by omega
  have hn : ((r+1:ℕ) : ZMod M) ≠ 0 := ZMod.val_pos.mp
    (by rw [ZMod.val_natCast_of_lt h₂]; omega)
  unfold RescaledOffDiagShellBound4D.torusCoordDist
  rw [zero_sub,sub_zero,ZMod.neg_val,ite_eq_right hn,ZMod.val_natCast_of_lt h₂]
  omega

theorem forced_link {r : ℕ} (hm : 2 * (r + 1) ≤ M) (q : G) (hq : χ q = -2)
    {z : L → ℝ} (hz : Matches (0 : Λ) r (fixedPins r 1) (fixedPins r q) z)
    (i : Fin r × Fin r × Fin r) : 2 ≤ z (probe r i) := by
  let y := sheet M r i
  let p : Face := (y,⟨(0,1),by decide⟩)
  obtain ⟨h₁,h₂,h₃⟩ := sheet_dist hm i
  have he : (y,0) ∈ plaqBoundary p := by simp [p,plaqBoundary]
  obtain ⟨g,hg⟩ := hz.2 p ⟨(y,0),he,h₁⟩
  have fix {a : Λ} {b : Fin 4} (hf : (a,b) ∈ plaqBoundary p)
      (hd : torusInfDist M 0 a ≤ r) : g a = g (shiftSite4D a b) := by
    have h := (hg _ hf).1 hd 1
    simpa [acts,mul_inv_eq_one] using h
  have g₀ := fix he h₁
  have g₁ := fix (a := y) (b := 1) (by simp [p,plaqBoundary]) h₁
  have g₂ := fix (a := shiftSite4D y 1) (b := 0) (by simp [p,plaqBoundary]) h₂
  have e : g (shiftSite4D (shiftSite4D y 0) 1) = g (shiftSite4D y 0) := by
    rw [shiftSite4D_comm y (by decide : (0 : Fin 4) ≠ 1),← g₂,← g₁,g₀]
  have h := (hg (shiftSite4D y 0,1) (by simp [p,plaqBoundary])).2 h₃
  have nd : ¬ torusInfDist M 0 (shiftSite4D y 0) ≤ r := by
    change torusInfDist M 0 (shiftSite4D y 0) = r+1 at h₃
    omega
  let a := g (shiftSite4D y 0)
  have hl : chord (a * q * a⁻¹) 1 ≤ z (probe r i) := by
    change chord (a * q * a⁻¹) 1 ≤ z (shiftSite4D y 0,1)
    simpa [fixedPins,nd,acts,e,a] using h
  have hχ := charPlaq_sub_le 1 (a * q * a⁻¹)
  have hi : χ 1 = 2 := by simp [charPlaq_eq_two_sub,quat_one]
  rw [hi,charPlaq_conj,hq,norm_sub_rev] at hχ
  unfold chord at hl
  linarith only [hχ,hl]

theorem forcing {r : ℕ} (hm : 2 * (r + 1) ≤ M) :
    ∃ u v : L → Option G, throughRadius (0 : Λ) r u ∧ throughRadius (0 : Λ) r v ∧
      ∀ z : L → ℝ, Matches (0 : Λ) r u v z → 2 * (r:ℝ)^3 ≤ ∑ e, z e := by
  obtain ⟨q,hq⟩ := exists_quat_eq (q := (-1:ℍ)) (by simp)
  have hχ : χ q = -2 := by
    have h : χ q / 2 = (-1:ℍ).re := congrArg (fun w : ℍ ↦ w.re) hq
    norm_num at h
    linarith
  refine ⟨_,_,pins_free _ 1,pins_free _ q,?_⟩
  intro z hz
  have hl : (∑ _i : Fin r × Fin r × Fin r, (2:ℝ)) ≤ ∑ i, z (probe r i) :=
    Finset.sum_le_sum fun i _ ↦ forced_link hm q hχ hz i
  rw [← Finset.sum_image (f := z) (distinct r (by omega : r < M)).injOn] at hl
  refine le_trans ?_ (hl.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun l _ _ ↦ hz.1 l)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

/-- At a single allowed origin even the best charge in this class
can exceed every fixed budget. This says nothing about a lower bound
on the signed covariance. -/
theorem physical_forcing {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    ∃ u v : Link4D (cube4 M₂) → Option G,
      throughRadius 0 (4 * R / 5) u ∧ throughRadius 0 (4 * R / 5) v ∧
      ∀ z : Link4D (cube4 M₂) → ℝ, Matches 0 (4 * R / 5) u v z →
        C < |β| * ∑ e, z e := by
  have hs := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [late_geometry (M₁ := M₁) hℓ hδ hK 1 zero_lt_one,
    hs.eventually (eventually_gt_atTop C)] with m hm hx
  intro R β M₂
  have h₁ : 128 ≤ R := hm.1
  have h₂ : 2*R ≤ M₂ := hm.2.2.1
  obtain ⟨u,v,hu,hv,h⟩ := forcing (M := M₂) (r := 4*R/5) (by omega)
  refine ⟨u,v,hu,hv,?_⟩
  intro z hz
  have h₃ : (1 : ℝ) ≤ ∑ e, z e := by
    apply le_trans _ (h z hz)
    have e : 1 ≤ (((4*R/5 : ℕ):ℝ))^3 :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4*R/5 by omega))
    linarith only [e]
  exact lt_of_lt_of_le (show C < β from hx)
    ((le_abs_self β).trans (le_mul_of_one_le_right (abs_nonneg _) h₃))

end
end Aperanton.WilsonTransportLoss4D
