import Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
import Aperanton.SignedWilsonResponsesAfterParallelColumnCuts4D
import Aperanton.TheSignedWilsonWallAtEachHeldOriginOfASeparatedTuple4D
import Aperanton.OrdinaryWilsonHeadsWithTheEntireExteriorHeld4D

/-!
# Comparing the signed clean energies in every order of the same walls

The full score is centered at the initial record, before the star test.
The star is inside each prediction. Different walls start separate passes.
The comparison uses the true signed correction including the mixed term.
The terminal pressure occurs once. No bound on the size of the wall
projection is presumed.
-/

namespace Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin selected)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink)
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

def total (k : ℕ) (q : ℝ) (F : ℕ → ℝ) :=
  ∑ i ∈ Finset.range k, q^i * F i

/-- A comparison of the *whole* two ledgers. The sum uses the same
weight on the two sides, shifting by one only on the screened debit. -/
theorem step_sum {k : ℕ} {q r H : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (D W F : ℕ → ℝ) (h₀ : 0 ≤ W 0) (he : W k ≤ H)
    (hs : ∀ i < k, F i ≤ r * D i + r * q * W (i + 1)) :
    total k q F ≤ r * (total k q D + total k q W + q^k * H) := by
  have ht (j : ℕ) (hj : j ≤ k) :
      total j q F ≤
        r * (total j q D + total j q W + q^j * W j - W 0) := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      have hh (F : ℕ → ℝ) : total (j+1) q F = total j q F + q^j * F j :=
        Finset.sum_range_succ _ _
      rw [hh,hh,hh,pow_succ]
      refine (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left
        (hs j hj) (pow_nonneg hq j))).trans_eq ?_
      ring
  exact (ht k le_rfl).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ h₀).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left he (pow_nonneg hq k)))) hr)

def switchPrice (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (k : ℕ)
    (T : ℕ → Finset L) (E : ℕ → List L) :=
  total k q fun i ↦ ∫ s in (0:ℝ)..1, |wallEnergy β (1-s) Y u (T i) -
    runCost β Y u (1 / 10) true (E i) u (1-s)|

def cleanPrice (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (k : ℕ)
    (E : ℕ → List L) :=
  total k q fun i ↦ ∫ s in (0:ℝ)..1, runCost β Y u (1 / 10) true (E i) u (1-s)

def wallPrice (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (k : ℕ)
    (T : ℕ → Finset L) :=
  total k q fun i ↦ ∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (T i)

/-- Comparison at every time and after integration, before taking any limit.
The selection of the present star need not be visible in the record. -/
theorem paired_costs :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), R / 2 < m →
    ∀ (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)) (u v : Link4D (cube4 m) → Option G)
      (C : Finset (Plaquette4D (cube4 m))), wallCover u v C →
    ∀ (k : ℕ) (E : ℕ → List (Link4D (cube4 m))) (T J A : ℕ → Finset (Link4D (cube4 m)))
      (r q : ℝ), 0 < r → 0 ≤ q →
      (∀ i ≤ k, admissibleOrder (E i) u (T i) ∧ ∀ l ∈ T i, l ∈ E i) →
      (∀ i < k, screened (J i) (A i) ∧ T i ⊆ J i ∧ T (i + 1) = A i \ J i ∧
        buffered (· ∈ J i) u v ∧
        (∀ l ∈ J i, ∀ j, R / 2 + 2 < torusInfDist m (x j) l.1) ∧
        (∀ e ∈ T i, ∀ l, BallLink e.1 d l → l ∈ J i ∧ u l = none) ∧
        (1 + 1 / r) * ((T i).card * (K * Real.exp (-(β * (53899 / 2500))))) ≤ r * q) →
    let Y := mixed β (source β R c b σ x) u v
    let D := fun i s ↦ runCost β Y u (1 / 10) true (E i) u (1-s)
    let W := fun i s ↦ wallEnergy β (1-s) Y u (T i)
    (∀ i < k, ∀ s, |W i s - D i s| ≤ r * D i s + r * q * W (i+1) s) ∧
    switchPrice β q Y u k T E ≤
      r * (cleanPrice β q Y u k E + wallPrice β q Y u k T +
        q^k * (countPrice R c b σ + |β| * (C.card * 8))) := by
  -- First keep the mixed charge signed.
  obtain ⟨d,K,hK,hw⟩ := signed_wall_charge
  refine ⟨d,K,hK,?_⟩
  intro m _ hm hd β hβ R hR n c b σ x u v C hC k E T J A r q hr hq hv hx Y D W
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := mixed_range β hR c b σ x hC
  have exactPass (i) (hi : i ≤ k) (s) :
      D i s + runCost β Y u (1 / 10) false (E i) u (1-s) = W i s :=
    pass_energy β (1-s) hc u _ ho (hv i hi).1 (hv i hi).2
  have hop (i) (hi : i < k) (s) : |W i s - D i s| ≤ r * D i s + r * q * W (i+1) s := by
    obtain ⟨ha,hs,ht,hp,hl,he,hcost⟩ := hx i hi
    let t := 1-s
    have hy (U V) (h : ∀ l ∉ J i, U l = V l) : Y U = Y V :=
      buffered_miss β R c b σ x hp hl U V h
    have hthin : wallSignal β t Y u (T (i + 1)) = wallSignal β t Y u (A i) := by
      rw [ht]
      exact wall_thin β t hc (hc.sub continuous_const) ha u (fun X V h ↦
        ⟨hy X V h,congrArg (· - average β t Y u Y) (hy X V h)⟩)
    have act := (real_run β t hc u (1 / 10) ho (hv i hi.le).1).1
    have hh := (hw m hm hd β hβ R n c b σ x u v (T i) (J i) (A i)
      ha hs hp hl he s _ _ r hr act).2
    have hh' : |runCost β Y u (1 / 10) false (E i) u t| ≤ r * D i s +
        (1 + 1 / r) * ((T i).card * (K * Real.exp (-(β * (53899 / 2500))))) * W (i + 1) s := by
      change _ ≤ _ + _ * wallEnergy β t Y u (T (i + 1))
      unfold wallEnergy
      rw [hthin]
      exact hh
    have hk := hh'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcost
      (wall_nonneg β t hc u (T (i + 1)))))
    rw [← exactPass i hi.le s,add_sub_cancel_left]
    exact hk
  refine ⟨hop,?_⟩
  have hs (i) (hi : i ≤ k) (z) : IntervalIntegrable
      (fun s ↦ runCost β Y u (1 / 10) z (E i) u (1-s)) MeasureTheory.volume 0 1 :=
    by simpa only [sub_self,sub_zero] using
      ((time_integrable β hc u (1 / 10) ho (hv i hi).1 z).comp_sub_left 1).symm
  have hW (i) (hi : i ≤ k) : IntervalIntegrable (W i) MeasureTheory.volume 0 1 := by
    have he := funext (exactPass i hi)
    rw [← he]
    exact (hs i hi true).add (hs i hi false)
  have hu : IntervalIntegrable (fun s ↦ remaining β (1-s) Y u) MeasureTheory.volume 0 1 :=
    ((remaining_cont β hc u).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  let w (i : ℕ) := ∫ s in (0:ℝ)..1, W i s
  let f (i : ℕ) := ∫ s in (0:ℝ)..1, D i s
  let g (i : ℕ) := ∫ s in (0:ℝ)..1, |W i s - D i s|
  change total k q g ≤ r * (total k q f + total k q w + _)
  apply step_sum hq hr.le
  · exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ wall_nonneg β (1-s) hc u _
  · refine (intervalIntegral.integral_mono_on zero_le_one (hW k le_rfl) hu
      (fun s _ ↦ wall_le β (1-s) hc u (1 / 10) ho (hv k le_rfl).1 (hv k le_rfl).2)).trans ?_
    rw [intervalIntegral.integral_comp_sub_left (f := fun w ↦ remaining β w Y u),
      sub_self,sub_zero]
    exact held_pressure β hc u ho
  intro i hi
  have hd' : IntervalIntegrable (D i) MeasureTheory.volume 0 1 := hs i hi.le true
  have hw' := hW i hi.le
  have hn := hW (i+1) hi
  have h := intervalIntegral.integral_mono_on zero_le_one (hw'.sub hd').abs
    ((hd'.const_mul r).add (hn.const_mul (r*q))) (fun s _ ↦ hop i hi s)
  rw [intervalIntegral.integral_add (hd'.const_mul r) (hn.const_mul (r*q)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  exact h

theorem rectified (r : ℝ) (hr : 0 < r) :
    ∃ (D : ℕ) (K : ℝ), 0 < D ∧ 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * D < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), 128 ≤ R → R / 2 < m →
    ∀ (z : Site4D (cube4 m)) (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)) (u v : Link4D (cube4 m) → Option G),
    throughRadius z (4 * R / 5) u → throughRadius z (4 * R / 5) v →
    (∀ j, x j = z ∨ 4 * R < torusInfDist m (x j) z) →
    ∀ (k : ℕ), k * D ≤ R / 32 →
    ∀ (E : ℕ → List (Link4D (cube4 m))),
    (∀ i ≤ k, (E i).Nodup ∧ ∀ l, l ∈ E i ↔ l ∈ nearPair z R D i) →
    let Y := mixed β (source β R c b σ x) u v
    let q := K * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let P := skin z (4 * R / 5) ∪ skin z (4 * R / 5 + 1)
    switchPrice β q Y u k (nearPair z R D) E ≤
      r * (cleanPrice β q Y u k E + wallPrice β q Y u k (nearPair z R D) +
        q^k * (countPrice R c b σ + |β| * (P.card * 8))) := by
  obtain ⟨d,K,hK,ht⟩ := paired_costs
  let D := d + 1
  refine ⟨D, (1 + 1/r) * 10368 * K / r, Nat.succ_pos _, by positivity,?_⟩
  intro m _ hm hd β hβ R hR₀ hR z n c b σ x u v hu hv hx k hk E he Y q P
  have hmul (i) (hi : i ≤ k) := (Nat.mul_le_mul_right D hi).trans hk
  have hf (i) (hi : i ≤ k) :
      admissibleOrder (E i) u (nearPair z R D i) ∧
      ∀ l ∈ nearPair z R D i, l ∈ E i := by
    obtain ⟨hn,h⟩ := he i hi
    refine ⟨⟨hn,?_⟩, fun l ↦ (h l).mpr⟩
    intro l hl
    have he' := (h l).mp hl
    have hm' := (Finset.mem_filter.mp he').2
    unfold radius Nat.dist at hm'
    have := hmul i hi
    exact ⟨(hu l).mpr (by omega), he'⟩
  have hq : 0 ≤ q := by unfold q; positivity
  have hb := ht m hm (by unfold D at hd; omega) β hβ R hR n c b σ x u v P
    (outer_cover hu hv) k E (nearPair z R D) (insidePair z R D) (throughPair z R D)
    r q hr hq hf
  have hs (i) (hi : i < k) : (nearPair z R D i).card ≤ 10368 * R^3 := by
    refine (pair_count z R D i (hmul i hi.le)).trans ?_
    calc
      _ ≤ 384 * (3 * R)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have hj := fun i (hi : i < k) ↦ pair_buffer hR₀ (hmul (i + 1) hi) hu hv
  have hi (i) (hi : i < k) : nearPair z R D i ⊆ insidePair z R D i := by
    intro e he'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(Finset.mem_filter.mp he').2,Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hh (i) (hi : i < k) (e) (he' : e ∈ nearPair z R D i) (l)
      (hl : BallLink e.1 d l) : l ∈ insidePair z R D i ∧ u l = none := by
    have hm' := patch_in_pair (show d < D from Nat.lt_succ_self _) z he' hl
    exact ⟨hm',((hj i hi).2 l hm').1⟩
  have hprice (i) (hi : i < k) :
      (1 + 1 / r) * ((nearPair z R D i).card * (K * Real.exp (-(β * (53899 / 2500))))) ≤ r * q := by
    have hcast : ((nearPair z R D i).card : ℝ) ≤ 10368 * (R:ℝ)^3 := by exact_mod_cast hs i hi
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ K * Real.exp (-(β * (53899 / 2500)))))
      (by positivity : 0 ≤ 1 + 1 / r)).trans_eq ?_
    unfold q
    field_simp
  exact (hb fun i h ↦ ⟨(pair_screen z R D i).1, hi i h, (pair_screen z R D i).2,
    (hj i h).1, fun l hl j ↦ ((hj i h).2 l hl).2 _ (hx j), hh i h, hprice i h⟩).2

theorem majorizes {β q : ℝ} (hq : 0 ≤ q) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    (k : ℕ) (T : ℕ → Finset L) (E : ℕ → List L)
    (hv : ∀ i < k, admissibleOrder (E i) u (T i) ∧ ∀ l ∈ T i, l ∈ E i) :
    |wallPrice β q Y u k T - cleanPrice β q Y u k E| ≤ switchPrice β q Y u k T E := by
  unfold wallPrice cleanPrice switchPrice total
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hd := hv i (Finset.mem_range.mp hi)
  have hs (z) : IntervalIntegrable (fun s ↦ runCost β Y u (1 / 10) z (E i) u (1-s))
      MeasureTheory.volume 0 1 :=
    by simpa only [sub_self,sub_zero] using
      ((time_integrable β hc u (1 / 10) ho hd.1 z).comp_sub_left 1).symm
  have hw : IntervalIntegrable (fun s ↦ wallEnergy β (1-s) Y u (T i))
      MeasureTheory.volume 0 1 := by
    have he := funext (fun s : ℝ ↦ pass_energy β (1-s) hc u (1 / 10) ho hd.1 hd.2)
    rw [← he]
    exact (hs true).add (hs false)
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hq i),
    ← intervalIntegral.integral_sub hw (hs true)]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs zero_le_one)
    (pow_nonneg hq i)

/-- Absolute discrepancy is paid before integrating the tilt, summing
layers, or summing centers. The comparison is uniform in the chosen
orders and the exteriors, and has a single late onset. -/
theorem orders (r : ℝ) (hr : 0 < r) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    let clean := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let wall := ∑ j, wallPrice β q (Z j) (u j) 5 (nearPair (x j) R D)
    |wall - clean| ≤ (∑ j, switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (E j)) ∧
    (∑ j, switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (E j)) ≤
      r * (clean + wall + ε * n) := by
  obtain ⟨D,P,hD,hP,h⟩ := rectified r hr
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  have hp : 0 < endFactor c P := by unfold endFactor; positivity
  have hmin : 0 < min 1 (ε/endFactor c P) := lt_min zero_lt_one (div_pos hε hp)
  filter_upwards [physical_price (M₁ := M₁) hℓ hδ hb hd hP hmin,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 + 160 * D)] with m hm hz hl
  intro R β M₂ q
  obtain ⟨_,hr₀,hR,hx⟩ := hz
  change m + R / 2 ≤ R + 2 at hr₀
  change R / 2 < M₂ at hR
  have hq : q * R ≤ min 1 (ε/endFactor c P) := hm _ (by positivity) le_rfl
  have hq₁ := hq.trans (min_le_left _ _)
  refine ⟨hq₁,?_⟩
  intro n b σ x hs u v hu hv E he Y Z clean wall
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hsR : 128 ≤ R ∧ 5 * D ≤ R / 32 := by omega
  have hsep (a b : Fin n) (h : a ≠ b) : 4 * R < torusInfDist M₂ (x a) (x b) :=
    hx _ _ (hs a b h)
  constructor
  · unfold wall clean
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    obtain ⟨A,ha⟩ := selected β (by omega : 4 ≤ R) c b σ x hsep j (hu j) (v j)
    have hz : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    have hw (t : ℝ) (T) : wallEnergy β t (Y j) (u j) T =
        wallEnergy β t (Z j) (u j) T := ha.wall β t hz T
    have hw' : wallPrice β q (Y j) (u j) 5 (nearPair (x j) R D) =
        wallPrice β q (Z j) (u j) 5 (nearPair (x j) R D) := by
      simp only [wallPrice, hw]
    rw [← hw']
    refine majorizes (by unfold q; positivity : 0 ≤ q)
      (mixed_cont β (source_cont _ _ _ _ _ _) _ _)
      (mixed_range β hR c b σ x (outer_cover (hu j) (hv j))) _ _ _ ?_
    intro i hi
    obtain ⟨hn,hh⟩ := he j i hi.le
    refine ⟨⟨hn,?_⟩,fun l ↦ (hh l).mpr⟩
    intro l hl
    have hd' := (Finset.mem_filter.mp ((hh l).mp hl)).2
    unfold radius Nat.dist at hd'
    have ht := (Nat.mul_le_mul_right D hi.le).trans hsR.2
    exact ⟨(hu j l).mpr (by omega), (hh l).mp hl⟩
  have hj (j : Fin n) :
      switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (E j) ≤
      r * (cleanPrice β q (Y j) (u j) 5 (E j) +
        wallPrice β q (Z j) (u j) 5 (nearPair (x j) R D) + ε) := by
    obtain ⟨A,ha⟩ := selected β (by omega : 4 ≤ R) c b σ x hsep j (hu j) (v j)
    have hz : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    have hw (t : ℝ) (T) : wallEnergy β t (Y j) (u j) T =
        wallEnergy β t (Z j) (u j) T := ha.wall β t hz T
    have hcost (i) (hi : i ≤ 5) (t : ℝ) :
        runCost β (Y j) (u j) (1 / 10) true (E j i) (u j) t =
        runCost β (Z j) (u j) (1 / 10) true (E j i) (u j) t := by
      obtain ⟨hn,hh⟩ := he j i hi
      apply ha.run ha β t hz _ _ _ hn
      intro l h'
      apply (hu j l).mpr
      have hd' := (Finset.mem_filter.mp ((hh l).mp h')).2
      unfold radius Nat.dist at hd'
      have ht := (Nat.mul_le_mul_right D hi).trans hsR.2
      omega
    have h₁ : cleanPrice β q (Y j) (u j) 5 (E j) = cleanPrice β q (Z j) (u j) 5 (E j) := by
      unfold cleanPrice total
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [hcost i (Finset.mem_range.mp hi).le]
    have h₂ : switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (E j) =
        switchPrice β q (Z j) (u j) 5 (nearPair (x j) R D) (E j) := by
      unfold switchPrice total
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [hw, hcost i (Finset.mem_range.mp hi).le]
    rw [h₁,h₂]
    let b' := fun _ : Fin 1 ↦ b j
    let σ' := fun _ : Fin 1 ↦ σ j
    let x' := fun _ : Fin 1 ↦ x j
    have hcost' := h M₂ (by omega) (by omega) β hβ R hsR.1 hR (x j) 1 c b' σ' x'
      (u j) (v j) (hu j) (hv j) (fun _ ↦ .inl rfl) 5 hsR.2 (E j) (he j)
    have ht := terminal_price hsR.1 hP hβ (x j) le_rfl c b' σ' hq₁
    simp only [Nat.cast_one, mul_one] at ht
    refine hcost'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ht.trans ?_)) hr.le)
    exact (le_div_iff₀' hp).mp (hq.trans (min_le_right _ _))
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hj j).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)]

/-- Any two complete orders can be used. Here 9/4 multiplies a
full flagged cost, without resetting the first center on any row.
Changing the set of observed links is outside this statement. -/
theorem change_order {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    ∀ (F : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (F j i).Nodup ∧ ∀ l, l ∈ F j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let first := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let second := ∑ j, cleanPrice β q (Y j) (u j) 5 (F j)
    first ≤ 9/4 * second + ε * n ∧
    (∑ j, switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (E j)) +
      (∑ j, switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (F j)) ≤
        5/4 * second + ε * n := by
  obtain ⟨D,P,hD,hP,h⟩ := orders (1/5) (by norm_num) (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c (8/5 * ε) (by positivity)] with m hm
  intro R β M₂ q
  refine ⟨hm.1,?_⟩
  intro n b σ x hs u v hu hv E he F hf Y first second
  obtain ⟨h₁,h₂⟩ := hm.2 n b σ x hs u v hu hv E he
  obtain ⟨h₃,h₄⟩ := hm.2 n b σ x hs u v hu hv F hf
  let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
  let w := ∑ j, wallPrice β q (Z j) (u j) 5 (nearPair (x j) R D)
  let a := ∑ j, switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (E j)
  let d := ∑ j, switchPrice β q (Y j) (u j) 5 (nearPair (x j) R D) (F j)
  change |w - first| ≤ a at h₁
  change a ≤ 1/5 * (first+w+8/5*ε*n) at h₂
  change |w - second| ≤ d at h₃
  change d ≤ 1/5 * (second+w+8/5*ε*n) at h₄
  change first ≤ 9/4 * second + ε*n ∧ a + d ≤ 5/4 * second + ε*n
  constructor <;> linarith only [(abs_le.mp h₁).1,h₂,(abs_le.mp h₃).2,h₄]

/-! ## Signed changes of the normalized wall density

One change uses both conditional partitions and both initial partitions.
The base on the observed coordinates is the image of probability Haar.
The comparison is before any deletion in that observation. -/

def logRow (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  Real.log (parent β (fasten T u V) (PinnedHeadTest4D.tilt Y t)) -
    Real.log (parent β u (PinnedHeadTest4D.tilt Y t))

def wallSlope (β v w : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  (logRow β w Y u T V - logRow β v Y u T V) / (w-v)

def signedStep (β v w : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  average β w Y u (wallSlope β v w Y u T) - average β v Y u (wallSlope β v w Y u T)

theorem log_cont (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) : Continuous (logRow β t Y u T) := by
  have hj : Continuous (fun p : Ω × Ω ↦ fill (fasten T u p.1) p.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ T
    · simp only [fill, fasten, ite_eq_left hl, Option.getD_some]
      exact (continuous_apply l).comp continuous_fst
    simp only [fill, fasten, ite_eq_right hl]
    exact (continuous_apply l).comp ((pin_field u).comp continuous_snd)
  have ht : Continuous (fun V ↦ parent β (fasten T u V) (PinnedHeadTest4D.tilt Y t)) :=
    continuous_integral_compact π₀ _ (((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp hj)
  exact (ht.log (fun _ ↦ (denominator_pos β t hc _).ne')).sub continuous_const

theorem log_score (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) :
    HasDerivAt (fun r ↦ logRow β r Y u T V) (wallSignal β t Y u T V) t := by
  let h := fasten T u V
  have he : wallSignal β t Y u T V = average β t Y h Y - average β t Y u Y := by
    have hi := split_average β t hc h (average β t Y u Y) MeasurableSet.univ
    rw [Set.indicator_univ,Set.compl_univ] at hi
    have h₀ : average β t Y h ((∅ : Set Ω).indicator (fun W ↦ Y W - average β t Y u Y)) = 0 :=
      mean_on_fiber β t hc _ _ _ (by simp)
    rw [h₀,add_zero] at hi
    exact hi
  rw [he]
  exact ((partition_deriv β h hc t).log (denominator_pos β t hc h).ne').sub
    ((partition_deriv β u hc t).log (denominator_pos β t hc u).ne')

theorem score_change (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) :
    HasDerivAt (fun r ↦ wallSignal β r Y u T V)
      (remaining β t Y (fasten T u V) - remaining β t Y u) t := by
  have e : (fun r ↦ wallSignal β r Y u T V) =
      (fun r ↦ average β r Y (fasten T u V) Y - average β r Y u Y) := by
    funext r
    exact (log_score β r hc u T V).unique
      (((partition_deriv β _ hc r).log (denominator_pos β r hc _).ne').sub
       ((partition_deriv β u hc r).log (denominator_pos β r hc u).ne'))
  rw [e]
  exact (mean_deriv β _ hc t).sub (mean_deriv β _ hc t)

theorem remaining_le (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) :
    remaining β t Y u ≤ H^2 := by
  have he := residual_square β t hc u (average β t Y u Y)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  rw [← he]
  refine (le_abs_self _).trans (mean_bound β u (tilt_cont t hc) (fun _ ↦ Real.exp_pos _) ?_)
  intro U
  rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (held_center_cost β u (tilt_cont t hc)
    (fun _ ↦ Real.exp_pos _) hc ho U) 2

theorem step_error (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {v w : ℝ} (h : v < w) {t : ℝ} (ht : t ∈ Set.Icc v w) (V : Ω) :
    |wallSignal β t Y u T V - wallSlope β v w Y u T V| ≤ H^2 * (w-v) := by
  let Lg := fun r ↦ logRow β r Y u T V
  let S := fun r ↦ wallSignal β r Y u T V
  let R := fun r ↦ remaining β r Y (fasten T u V) - remaining β r Y u
  have hL : Continuous Lg := continuous_iff_continuousAt.mpr fun r ↦
    (log_score β r hc u T V).continuousAt
  have hS : Continuous S := continuous_iff_continuousAt.mpr fun r ↦
    (score_change β r hc u T V).continuousAt
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope Lg S h hL.continuousOn
    (fun z _ ↦ log_score β z hc u T V)
  have jump (x y : ℝ) (hl : v ≤ x) (hh : y ≤ w) (hy : x < y) :
      |S y - S x| ≤ H^2 * (w-v) := by
    obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope S R hy hS.continuousOn
      (fun z _ ↦ score_change β z hc u T V)
    have hb : |R z| ≤ H^2 := by
      unfold R
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (remaining_nonneg β z hc u)).trans
        (remaining_le β z hc _ ho),(sub_le_self _ (remaining_nonneg β z hc _)).trans
        (remaining_le β z hc _ ho)⟩
    rw [← (eq_div_iff (sub_pos.mpr hy).ne').mp hz,abs_mul,abs_of_pos (sub_pos.mpr hy)]
    exact mul_le_mul hb (sub_le_sub hh hl) (sub_pos.mpr hy).le (sq_nonneg _)
  change |S t - (Lg w - Lg v) / (w-v)| ≤ _
  rw [← he]
  rcases lt_trichotomy r t with h₁ | h₁ | h₁
  · exact jump r t hr.1.le ht.2 h₁
  · rw [h₁,sub_self,abs_zero]
    exact mul_nonneg (sq_nonneg _) (sub_pos.mpr h).le
  rw [abs_sub_comm]
  exact jump t r ht.1 hr.2.le h₁

theorem mean_linear (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    average β t Y u (fun U ↦ a * f U + b * g U) =
      a * average β t Y u f + b * average β t Y u g := by
  let p := fun V ↦ wilsonBoltzmann4D χ β (fill u V) * PinnedHeadTest4D.tilt Y t (fill u V)
  have cp : Continuous p := ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep)
    β).mul (tilt_cont t hc)).comp (pin_field u)
  have he (F : Ω → ℝ) :
      average β t Y u F = (∫ V, p V * F (fill u V) ∂π₀) / (∫ V, p V ∂π₀) := by
    simp only [p,average,meanAt,parent,mul_assoc]
    rfl
  erw [he,he,he,← mul_div_assoc,← mul_div_assoc,← add_div,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((integrable_cont (cp.mul (hf.comp (pin_field u)))).const_mul a)
      ((integrable_cont (cp.mul (hg.comp (pin_field u)))).const_mul b)]
  refine congrArg (· / (∫ V, p V ∂π₀)) (integral_congr_ae (.of_forall fun U ↦ ?_))
  simp only [Pi.mul_apply,Function.comp_apply]
  ring_nf
  rfl

theorem parent_form_step (β : ℝ) (h : L → Option G) (f : Ω → ℝ) :
    parent β h f = ∫ U, wilsonBoltzmann4D χ β (fill h U) * f (fill h U) ∂π₀ := rfl

/-- Testing against a wall function uses the original conditional
partition, with no extra centering at an interior prefix. -/
theorem wall_test (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (hf : Continuous f)
    (u : L → Option G) (T : Finset L)
    (fixed : ∀ V W, f (fill (fasten T u V) W) = f V) :
    covPath β Y u Set.univ f t =
      average β t Y u (fun V ↦ f V * wallSignal β t Y u T V) := by
  let s := average β t Y u Y
  let k := fun U ↦ f U * (Y U - s)
  have ck : Continuous k := hf.mul (hc.sub continuous_const)
  have he : covPath β Y u Set.univ f t = average β t Y u k := by
    have h := mean_linear β t hc u (f := fun U ↦ f U * Y U) (hf.mul hc) hf 1 (-s)
    unfold covPath
    simp only [Set.indicator_univ]
    rw [show k = fun U ↦ 1 * (f U * Y U) + -s * f U by funext; unfold k; ring,h]
    change _ - _ * s = _
    ring
  have hh := redraw_mask β t hc ck T u u (fun _ _ ↦ rfl)
    MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
  rw [Set.indicator_univ,Set.indicator_univ] at hh
  rw [he,hh]
  apply congrArg (average β t Y u)
  funext V
  unfold wallSignal redraw average meanAt
  rw [← mul_div_assoc]
  apply congrArg (· / parent β (fasten T u V) (PinnedHeadTest4D.tilt Y t))
  rw [parent_form_step,parent_form_step,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun W ↦ ?_)
  simp only [k,fixed,s,average,meanAt]
  ring

theorem slope_cont (β v w : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) : Continuous (wallSlope β v w Y u T) :=
  ((log_cont β w hc u T).sub (log_cont β v hc u T)).div_const _

theorem slope_fixed (β v w : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (V W : Ω) :
    wallSlope β v w Y u T (fill (fasten T u V) W) = wallSlope β v w Y u T V := by
  have he : fasten T u (fill (fasten T u V) W) = fasten T u V := by
    funext l
    by_cases hl : l ∈ T <;> simp [fasten,hl,fill]
  simp only [wallSlope,logRow,he]

/-- At every time the two errors use a single signed square. -/
theorem derivative_price (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {v w : ℝ} (h : v < w) {t : ℝ} (ht : t ∈ Set.Icc v w) :
    let I := wallEnergy β t Y u T
    let C := covPath β Y u Set.univ (wallSlope β v w Y u T) t
    I ≤ 2*C + (H^2*(w-v))^2 ∧ 2*C ≤ 3*I + (H^2*(w-v))^2 := by
  intro I C
  let S := wallSignal β t Y u T
  let F := wallSlope β v w Y u T
  have hS := wallSignal_cont β t hc u T
  have hF := slope_cont β v w hc u T
  have he : C = average β t Y u (fun U ↦ F U * S U) :=
    wall_test β t hc hF u T (slope_fixed β v w Y u T)
  have test (a b : ℝ) (hw : ∀ U, a * (S U)^2 + b * (F U * S U) ≤ (H^2*(w-v))^2) :
      a * I + b * C ≤ (H^2*(w-v))^2 := by
    rw [he]
    change a * average β t Y u (fun U ↦ S U ^ 2) + _ ≤ _
    rw [← mean_linear β t hc u (f := fun U ↦ S U ^ 2) (g := fun U ↦ F U * S U)
      (hS.pow 2) (hF.mul hS)]
    let k := fun U ↦ a * S U ^ 2 + b * (F U * S U)
    have hk : Continuous k := (continuous_const.mul (hS.pow 2)).add
      (continuous_const.mul (hF.mul hS))
    have hz := denominator_pos β t hc u
    let p := fun V ↦ wilsonBoltzmann4D χ β (fill u V) * PinnedHeadTest4D.tilt Y t (fill u V)
    have cp : Continuous p := ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep)
      β).mul (tilt_cont t hc)).comp (pin_field u)
    change average β t Y u k ≤ _
    unfold average meanAt
    rw [div_le_iff₀ hz,parent_form_step,parent_form_step,← integral_const_mul]
    refine integral_mono (integrable_cont (((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul ((tilt_cont t hc).mul hk)).comp (pin_field u)))
      ((integrable_cont cp).const_mul _) fun U ↦ ?_
    have hp : 0 < p U := mul_pos (wilsonBoltzmann4D_pos _ _ _) (Real.exp_pos _)
    change _ * (_ * k (fill u U)) ≤ _ * p U
    rw [← mul_assoc]
    change p U * k (fill u U) ≤ _ * p U
    rw [mul_comm _ (p U)]
    exact mul_le_mul_of_nonneg_left (hw (fill u U)) hp.le
  have hb (U) : (S U - F U)^2 ≤ (H^2*(w-v))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (step_error β hc u T ho h ht U) 2
  have h₁ : 1 * I + -2 * C ≤ (H^2*(w-v))^2 := test _ _ fun U ↦ by
    linarith only [hb U,sq_nonneg (F U)]
  have h₂ : -3 * I + 2 * C ≤ (H^2*(w-v))^2 := test _ _ fun U ↦ by
    linarith only [hb U,sq_nonneg (2*S U-F U)]
  constructor <;> linarith only [h₁,h₂]

/-- Symmetrized log-density change over one step, divided by
the step size. No intermediate prediction is needed to evaluate it. -/
theorem step_price (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {v w : ℝ} (h : v < w)
    (hi : IntervalIntegrable (fun t ↦ wallEnergy β t Y u T) MeasureTheory.volume v w) :
    let I := ∫ t in v..w, wallEnergy β t Y u T
    let C := signedStep β v w Y u T
    let B := (w-v) * (H^2*(w-v))^2
    I ≤ 2*C + B ∧ 2*C ≤ 3*I + B := by
  let F := wallSlope β v w Y u T
  let R := covPath β Y u Set.univ F
  have hf : Continuous F := slope_cont _ _ _ hc _ _
  have hR : Continuous R := cov_cont β u hc hf MeasurableSet.univ
  have hr := hR.intervalIntegrable (μ := MeasureTheory.volume) v w
  have he : (∫ t in v..w, R t) = signedStep β v w Y u T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ average_deriv β u hc hf MeasurableSet.univ t) hr]
    simp only [Set.indicator_univ,signedStep,F]
  let k := (H^2*(w-v))^2
  have hk : IntervalIntegrable (fun _ ↦ k) MeasureTheory.volume v w := intervalIntegrable_const
  have h₁ := intervalIntegral.integral_mono_on h.le hi ((hr.const_mul 2).add hk)
    (fun _ ht ↦ (derivative_price β hc u T ho h ht).1)
  have h₂ := intervalIntegral.integral_mono_on h.le (hr.const_mul 2) ((hi.const_mul 3).add hk)
    (fun _ ht ↦ (derivative_price β hc u T ho h ht).2)
  rw [intervalIntegral.integral_add (hr.const_mul _) hk,intervalIntegral.integral_const_mul,
    he,intervalIntegral.integral_const,smul_eq_mul] at h₁
  rw [intervalIntegral.integral_const_mul,he,intervalIntegral.integral_add (hi.const_mul _) hk,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at h₂
  exact ⟨h₁,h₂⟩

def samples (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (J : ℕ) :=
  ∑ i ∈ Finset.range J, signedStep β ((i:ℝ)/J) (((i+1:ℕ):ℝ)/J) Y u T

/-- Two-sided comparison on the whole tilt interval. -/
theorem sampled (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {es : List L} (hv : admissibleOrder es u T) (ht : ∀ l ∈ T, l ∈ es)
    {J : ℕ} (hJ : 0 < J) :
    let I := ∫ t in (0:ℝ)..1, wallEnergy β (1-t) Y u T
    let A := samples β Y u T J
    I ≤ 2*A + (H^2/J)^2 ∧ 2*A ≤ 3*I + (H^2/J)^2 := by
  let W := fun t ↦ wallEnergy β t Y u T
  let x := fun i : ℕ ↦ (i:ℝ)/J
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hz : x 0 = 0 := by simp [x]
  have he : x J = 1 := div_self hj.ne'
  have hg (i) : x (i+1) - x i = 1 / (J:ℝ) := by
    unfold x
    push_cast
    ring
  have hx (i) : x i < x (i+1) := sub_pos.mp ((hg i).symm ▸ (by positivity : 0 < 1 / (J:ℝ)))
  have hi : IntervalIntegrable W MeasureTheory.volume 0 1 := by
    have h₀ : W = fun t ↦ runCost β Y u (1/10) true es u t +
        runCost β Y u (1/10) false es u t :=
      funext fun t ↦ (pass_energy β t hc u (1/10) ho hv ht).symm
    rw [h₀]
    exact (time_integrable β hc u _ ho hv true).add (time_integrable β hc u _ ho hv false)
  have Hs (i) (h : i < J) : IntervalIntegrable W MeasureTheory.volume (x i) (x (i+1)) := by
    refine hi.mono_set ?_
    rw [Set.uIcc_of_le zero_le_one,Set.uIcc_of_le (hx i).le]
    refine Set.Icc_subset_Icc (by unfold x; positivity) ?_
    exact (div_le_one hj).mpr (by exact_mod_cast (show i+1 ≤ J from h))
  let p := fun i ↦ signedStep β (x i) (x (i+1)) Y u T
  let a := fun i ↦ ∫ t in x i..x (i+1), W t
  let b := (1/(J:ℝ)) * (H^2/J)^2
  have pair (i) (h : i ∈ Finset.range J) : a i ≤ 2*p i + b ∧ 2*p i ≤ 3*a i + b := by
    have h₁ := step_price β hc u T ho (hx i) (Hs i (Finset.mem_range.mp h))
    dsimp only at h₁
    rw [hg, show H^2 * (1 / (J:ℝ)) = H^2/J by ring] at h₁
    exact h₁
  have h₁ := Finset.sum_le_sum (s := Finset.range J) (fun i h ↦ (pair i h).1)
  have h₂ := Finset.sum_le_sum (s := Finset.range J) (fun i h ↦ (pair i h).2)
  have ha : (∑ i ∈ Finset.range J, a i) = ∫ t in (0:ℝ)..1, wallEnergy β (1-t) Y u T := by
    rw [intervalIntegral.integral_comp_sub_left (f := W),sub_self,sub_zero]
    exact (intervalIntegral.sum_integral_adjacent_intervals Hs).trans (by rw [hz,he])
  have hb : (∑ _i ∈ Finset.range J, b) = (H^2/J)^2 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    unfold b
    field_simp
  rw [Finset.sum_add_distrib,← Finset.mul_sum,ha,hb] at h₁
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ha,hb] at h₂
  exact ⟨h₁,h₂⟩

open Aperanton.CollarSurfaceDQDZZeroBlowup4D (plaqDistShell_surface_card_le_cubic)

def scalePrice (β : ℝ) (R : ℕ) (c : Bool → ℝ) :=
  (1024 * (|(c false)⁻¹| + |(c true)⁻¹|)) * (R:ℝ)^5 + 20736 * |β| * (R:ℝ)^3

def intervals (β : ℝ) (R : ℕ) (c : Bool → ℝ) (ε : ℝ) :=
  ⌈(scalePrice β R c)^2 / (min 1 (ε/10))⌉₊ + 1

theorem mesh_loss (β : ℝ) (R : ℕ) (c : Bool → ℝ) {ε : ℝ} (hε : 0 < ε)
    {J : ℕ} (hJ : intervals β R c ε ≤ J) :
    (scalePrice β R c)^2 / J ≤ ε/10 ∧ ((scalePrice β R c)^2 / J)^2 ≤ ε/10 := by
  let p := min 1 (ε/10)
  have hp : 0 < p := lt_min zero_lt_one (by positivity)
  have hm : (scalePrice β R c)^2 / p ≤ (J:ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈(scalePrice β R c)^2 / p⌉₊ ≤ J from (Nat.le_succ _).trans hJ)
  have hn : 0 < (J:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hJ)
  have hr := (div_le_iff₀' hn).mpr ((div_le_iff₀ hp).mp hm)
  refine ⟨hr.trans (min_le_right _ _),?_⟩
  refine (pow_le_pow_left₀ (by positivity) hr 2).trans (le_trans ?_ (min_le_right 1 (ε/10)))
  rw [sq]
  exact mul_le_of_le_one_right hp.le (min_le_left _ _)

theorem one_range (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (U V : Ω) :
    |origin β R c b σ x u v U - origin β R c b σ x u v V| ≤ scalePrice β R c := by
  unfold scalePrice
  refine (mixed_range β hR c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x)
    (outer_cover hu hv) U V).trans (add_le_add ?_ ?_)
  · simpa only [Nat.cast_one,mul_one] using
      tuple_price (by omega : 1 ≤ R) c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ)
  have hs (r : ℕ) (hl : 1 ≤ r) (hu' : r ≤ R) : (skin x r).card ≤ 1296 * R^3 := by
    refine (plaqDistShell_surface_card_le_cubic.2.2.1 (fun _ : Fin 1 ↦ x) hl).trans ?_
    rw [mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' _)
  have hp : (skin x (4*R/5) ∪ skin x (4*R/5+1)).card ≤ 2592 * R^3 := by
    refine (Finset.card_union_le _ _).trans ?_
    have := hs (4*R/5) (by omega) (by omega)
    have := hs (4*R/5+1) (by omega) (by omega)
    omega
  have hp' : ((skin x (4*R/5) ∪ skin x (4*R/5+1)).card : ℝ) ≤ 2592 * (R:ℝ)^3 :=
    by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp' (by norm_num : (0:ℝ) ≤ 8)) (abs_nonneg β)).trans_eq ?_
  ring

def meshPrice (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (J : ℕ) :=
  total 5 q fun i ↦ samples β Y u (T i) J

/-- Density on the observed coordinates, extended constantly in
the unused coordinates of the reference product Haar probability. -/
def density (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  Real.exp (logRow β t Y u T V)

theorem unweighted (h : L → Option G) (f : Ω → ℝ) :
    average 0 0 (fun _ ↦ 0) h f = ∫ U, f (fill h U) ∂π₀ := by
  simp [average,meanAt,parent_form_step,PinnedHeadTest4D.tilt,wilsonBoltzmann4D_beta_zero]

theorem density_test (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (hf : Continuous f)
    (u : L → Option G) (T : Finset L) (free : ∀ e ∈ T, u e = none)
    (fixed : ∀ V W, f (fill (fasten T u V) W) = f V) :
    average β t Y u f = ∫ V, density β t Y u T V * f V ∂π₀ := by
  let h : L → Option G := fun _ ↦ none
  let w := fun V ↦ PinnedHeadTest4D.tilt Y t V * f V
  let g := fun V ↦ wilsonBoltzmann4D χ β (fill u V) * w (fill u V)
  have cg : Continuous g := ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep)
    β).mul ((tilt_cont t hc).mul hf)).comp (pin_field u)
  have he := redraw_mask 0 0 (Y := fun _ ↦ 0) continuous_const cg T h h (fun _ _ ↦ rfl)
    MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
  have hi (U) : fill h U = U := by funext l; rfl
  simp only [Set.indicator_univ,redraw,unweighted,hi] at he
  have hv (V W) : fill u (fill (fasten T h V) W) = fill (fasten T u V) W := by
    funext l
    by_cases hl : l ∈ T
    · simp [fill,fasten,hl,free l hl]
    simp [fill,fasten,hl,h]
  change (∫ V, g V ∂π₀) / parent β u (PinnedHeadTest4D.tilt Y t) = _
  rw [he,← integral_div]
  refine integral_congr_ae (.of_forall fun V ↦ ?_)
  dsimp only [density,logRow]
  rw [Real.exp_sub, Real.exp_log (denominator_pos β t hc _),
    Real.exp_log (denominator_pos β t hc _), div_mul_eq_mul_div,
    parent_form_step β (fasten T u V),← integral_mul_const]
  refine congrArg (· / parent β u (PinnedHeadTest4D.tilt Y t))
    (integral_congr_ae (.of_forall fun W ↦ ?_))
  simp only [g,w,hv,fixed,mul_assoc]

theorem density_one (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (free : ∀ e ∈ T, u e = none) :
    (∫ V, density β t Y u T V ∂π₀) = 1 := by
  simpa only [mul_one] using
    (density_test β t hc (continuous_const (y := (1:ℝ))) u T free (fun _ _ ↦ rfl)).symm.trans
      (mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl))

/-- True endpoint laws. Both orders of the relative entropy occur
with positive sign. Division by the step size is part of the price. -/
theorem jeffreys (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (free : ∀ e ∈ T, u e = none) {v w : ℝ} (h : v < w) :
    let p := density β v Y u T
    let q := density β w Y u T
    signedStep β v w Y u T =
      (∫ V, (q V - p V) * (Real.log (q V) - Real.log (p V)) ∂π₀) / (w-v) ∧
    0 ≤ signedStep β v w Y u T := by
  intro p q
  have hm := slope_cont β v w hc u T
  have hp : Continuous p := Real.continuous_exp.comp (log_cont β v hc u T)
  have hq : Continuous q := Real.continuous_exp.comp (log_cont β w hc u T)
  have hs : signedStep β v w Y u T =
      (∫ V, (q V - p V) * (Real.log (q V) - Real.log (p V)) ∂π₀) / (w-v) := by
    unfold signedStep
    erw [density_test β w hc hm u T free (slope_fixed β v w Y u T),
      density_test β v hc hm u T free (slope_fixed β v w Y u T),
      ← integral_sub (integrable_cont (hq.mul hm)) (integrable_cont (hp.mul hm)),← integral_div]
    refine integral_congr_ae (.of_forall fun V ↦ ?_)
    simp only [Pi.mul_apply,q,p,density,wallSlope,Real.log_exp]
    ring
  refine ⟨hs,?_⟩
  rw [hs]
  refine div_nonneg (integral_nonneg fun V ↦ ?_) (sub_pos.mpr h).le
  rcases le_total (p V) (q V) with h₁|h₁
  · exact mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr
      (Real.log_le_log (Real.exp_pos _) h₁))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁) (sub_nonpos.mpr
    (Real.log_le_log (Real.exp_pos _) h₁))

/-- The raw symmetric divergence between adjacent normalized wall laws. -/
def edgeEntropy (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (J k : ℕ) :=
  let p := density β ((k:ℝ)/J) Y u T
  let q := density β (((k+1:ℕ):ℝ)/J) Y u T
  ∫ V, (q V - p V) * (Real.log (q V) - Real.log (p V)) ∂π₀

theorem entropy_step (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (free : ∀ e ∈ T, u e = none)
    {J : ℕ} (hJ : 0 < J) (k : ℕ) :
    let p := density β ((k:ℝ)/J) Y u T
    let q := density β (((k+1:ℕ):ℝ)/J) Y u T
    (∫ V, p V ∂π₀) = 1 ∧ (∫ V, q V ∂π₀) = 1 ∧
    0 ≤ edgeEntropy β Y u T J k ∧
    signedStep β ((k:ℝ)/J) (((k+1:ℕ):ℝ)/J) Y u T = J * edgeEntropy β Y u T J k := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hg : ((k+1:ℕ):ℝ)/J - (k:ℝ)/J = 1 / (J:ℝ) := by push_cast; ring
  have hv : (k:ℝ)/J < ((k+1:ℕ):ℝ)/J := sub_pos.mp (hg.symm ▸ (by positivity : 0 < 1 / (J:ℝ)))
  obtain ⟨he,hn⟩ := jeffreys β hc u T free hv
  rw [hg,div_div_eq_mul_div,div_one,mul_comm _ (J:ℝ)] at he
  rw [he] at hn
  exact ⟨density_one _ _ hc _ _ free, density_one _ _ hc _ _ free,
    nonneg_of_mul_nonneg_right hn hj,he⟩

/-- Keep the five weights inside each mesh cell before summing over time. -/
def charge (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (J k : ℕ) :=
  total 5 q fun i ↦ edgeEntropy β Y u (T i) J k

theorem weights (β : ℝ) {q : ℝ} (hq : 0 ≤ q) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (free : ∀ i < 5, ∀ e ∈ T i, u e = none)
    {J : ℕ} (hJ : 0 < J) :
    (∀ k < J, 0 ≤ charge β q Y u T J k) ∧
    meshPrice β q Y u T J = J * ∑ k ∈ Finset.range J, charge β q Y u T J k := by
  constructor
  · intro k _
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (pow_nonneg hq i)
      (entropy_step β hc u (T i) (free i (Finset.mem_range.mp hi)) hJ k).2.2.1
  unfold meshPrice samples charge total
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(entropy_step β hc u (T i) (free i (Finset.mem_range.mp hi)) hJ k).2.2.2]
  ring

/-- The uniform budget is on the sum over the entire grid, including
the reciprocal step. Equivalently the *average* weighted entropy
per cell must be of order the square of the step. -/
theorem budget (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (Y : Fin n → Ω → ℝ)
    (hc : ∀ j, Continuous (Y j)) (u : Fin n → L → Option G)
    (T : Fin n → ℕ → Finset L) (free : ∀ j i, i < 5 → ∀ e ∈ T j i, u j e = none)
    {J : ℕ} (hJ : 0 < J) (B : ℝ) :
    let d := fun k ↦ ∑ j, charge β q (Y j) (u j) (T j) J k
    (∀ k < J, 0 ≤ d k) ∧
    (∑ j, meshPrice β q (Y j) (u j) (T j) J) = J * ∑ k ∈ Finset.range J, d k ∧
    ((∑ j, meshPrice β q (Y j) (u j) (T j) J) ≤ B * n ↔
      (∑ k ∈ Finset.range J, d k) / J ≤ B * n / (J:ℝ)^2) := by
  intro d
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have he : (∑ j, meshPrice β q (Y j) (u j) (T j) J) = J * ∑ k ∈ Finset.range J, d k := by
    simp only [fun j ↦ (weights β hq (hc j) (u j) (T j) (free j) hJ).2, ← Finset.mul_sum]
    exact congrArg ((J:ℝ) * ·) Finset.sum_comm
  refine ⟨fun k hk ↦ Finset.sum_nonneg fun j _ ↦
    (weights β hq (hc j) (u j) (T j) (free j) hJ).1 k hk,he,?_⟩
  rw [he, sq, ← div_div, div_le_div_iff_of_pos_right hj, le_div_iff₀ hj,mul_comm (J:ℝ)]

/-- A deterministic lower profile for the variance *after* disclosure
can be subtracted before taking either endpoint expectation. -/
theorem corrected_secant (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (h : L → Option G)
    {P D d : ℝ → ℝ} (hp : ∀ t, HasDerivAt P (D t) t)
    (hd : ∀ t, HasDerivAt D (d t) t) {v w : ℝ} (hv : v < w)
    (floor : ∀ t ∈ Set.Icc v w, d t ≤ remaining β t Y h) :
    let F := fun t ↦ Real.log (parent β h (PinnedHeadTest4D.tilt Y t)) - P t
    average β v Y h Y - D v ≤ (F w - F v) / (w-v) ∧
    (F w - F v) / (w-v) ≤ average β w Y h Y - D w := by
  intro F
  let B := fun t ↦ average β t Y h Y - D t
  have h₁ (t) : HasDerivAt F (B t) t :=
    ((partition_deriv β h hc t).log (denominator_pos β t hc h).ne').sub (hp t)
  have h₂ (t) : HasDerivAt B (remaining β t Y h - d t) t :=
    (mean_deriv β h hc t).sub (hd t)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (h₁ t).continuousAt
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun t ↦ (h₂ t).continuousAt
  have inc (x y) (lo : v ≤ x) (hi : y ≤ w) (lt : x < y) : B x ≤ B y := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope B (fun r ↦ remaining β r Y h - d r)
      lt hB.continuousOn (fun t _ ↦ h₂ t)
    have hn := sub_nonneg.mpr (floor t ⟨lo.trans ht.1.le,ht.2.le.trans hi⟩)
    rw [he] at hn
    apply sub_nonneg.mp
    simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr lt)).mp hn
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F B hv hF.continuousOn (fun t _ ↦ h₁ t)
  rw [← he]
  exact ⟨inc v t le_rfl ht.2.le ht.1, inc t w ht.1.le le_rfl ht.2⟩

theorem ordered_mean (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : ∀ U, f U ≤ g U) :
    average β t Y u f ≤ average β t Y u g := by
  refine div_le_div_of_nonneg_right ?_ (denominator_pos β t hc u).le
  refine integral_mono
    (integrable_cont (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep)
      β).mul ((tilt_cont t hc).mul hf)).comp (pin_field u)))
    (integrable_cont (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep)
      β).mul ((tilt_cont t hc).mul hg)).comp (pin_field u))) fun U ↦ ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh _) (Real.exp_pos _).le)
    (wilsonBoltzmann4D_pos _ _ _).le

theorem step_subtract (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L)
    {P D d : ℝ → ℝ} (hp : ∀ t, HasDerivAt P (D t) t)
    (hd : ∀ t, HasDerivAt D (d t) t) {v w : ℝ} (hv : v < w)
    (floor : ∀ t ∈ Set.Icc v w, ∀ V, d t ≤ remaining β t Y (fasten T u V)) :
    signedStep β v w Y u T ≤
      (average β w Y u Y - D w) - (average β v Y u Y - D v) := by
  let F := fun t ↦ Real.log (parent β u (PinnedHeadTest4D.tilt Y t)) - P t
  let A := (F w - F v) / (w-v)
  let B := wallSlope β v w Y u T
  let C := fun t ↦ redraw β t Y T u Y
  let R := fun t U ↦ 1 * C t U + (-D t - A) * (1:ℝ)
  have hR (t) : Continuous (R t) := (continuous_const.mul
    (redraw_cont β t hc hc T u)).add continuous_const
  have hB : Continuous B := slope_cont β v w hc u T
  have he (t) : average β t Y u (R t) = average β t Y u Y - D t - A := by
    have hw := redraw_mask β t hc hc T u u (fun _ _ ↦ rfl)
      MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
    rw [Set.indicator_univ,Set.indicator_univ] at hw
    unfold R C
    rw [mean_linear β t hc u (redraw_cont β t hc hc T u) continuous_const,← hw,
      mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)]
    ring
  have interval (V) : R v V ≤ B V ∧ B V ≤ R w V := by
    have h := corrected_secant β hc (fasten T u V) hp hd hv (fun t ht ↦ floor t ht V)
    dsimp only at h
    unfold R C B A F wallSlope logRow redraw
    simp only [sub_div] at h ⊢
    constructor <;> linarith only [h.1,h.2]
  have lo := ordered_mean β v hc u (hR v) hB (fun V ↦ (interval V).1)
  have hi := ordered_mean β w hc u hB (hR w) (fun V ↦ (interval V).2)
  rw [he] at lo hi
  change average β w Y u B - average β v Y u B ≤ _
  linarith only [lo,hi]

/-- Subtraction under the two different, correctly normalized wall laws.
No factor depending on the number of steps occurs. -/
theorem mesh_subtract (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L)
    {P D d : ℝ → ℝ} (hp : ∀ t, HasDerivAt P (D t) t)
    (hd : ∀ t, HasDerivAt D (d t) t)
    (floor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ V, d t ≤ remaining β t Y (fasten T u V))
    {J : ℕ} (hJ : 0 < J) :
    samples β Y u T J + (D 1 - D 0) ≤ average β 1 Y u Y - average β 0 Y u Y := by
  let x := fun k : ℕ ↦ (k:ℝ)/J
  let f := fun k ↦ average β (x k) Y u Y - D (x k)
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hs : samples β Y u T J ≤ ∑ k ∈ Finset.range J, (f (k+1) - f k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have lt : x k < x (k+1) := by
      unfold x
      exact (div_lt_div_iff_of_pos_right hj).mpr (by exact_mod_cast Nat.lt_succ_self k)
    refine step_subtract β hc u T hp hd lt ?_
    intro t ht
    have h : x (k+1) ≤ 1 := (div_le_one hj).mpr
      (by exact_mod_cast (show k+1 ≤ J from Finset.mem_range.mp hk))
    exact floor t ⟨le_trans (by positivity) ht.1, ht.2.trans h⟩
  rw [Finset.sum_range_sub f] at hs
  unfold f x at hs
  rw [div_self hj.ne',Nat.cast_zero,zero_div] at hs
  linarith only [hs]

theorem samples_pressure (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {J : ℕ} (hJ : 0 < J) :
    samples β Y u T J ≤ average β 1 Y u Y - average β 0 Y u Y := by
  have h := mesh_subtract β hc u T (fun t ↦ hasDerivAt_const t (0:ℝ))
    (fun t ↦ hasDerivAt_const t (0:ℝ)) (fun t _ _ ↦ remaining_nonneg β t hc _) hJ
  simpa only [sub_zero,add_zero] using h

/-- Logarithmic mean compared with geometric mean. The form here
allows either ordering, and includes zero log difference. -/
theorem log_mean (x y : ℝ) :
    Real.exp ((x+y)/2) * (y-x)^2 ≤ (Real.exp y - Real.exp x) * (y-x) := by
  have aux (a b : ℝ) (hab : a ≤ b) :
      Real.exp ((a+b)/2) * (b-a)^2 ≤ (Real.exp b - Real.exp a) * (b-a) := by
    have h := Real.self_le_sinh_iff.mpr (show 0 ≤ (b-a)/2 by linarith)
    rw [Real.sinh_eq] at h
    have ht := mul_le_mul_of_nonneg_left
      (show b-a ≤ Real.exp ((b-a)/2) - Real.exp (-((b-a)/2)) by linarith only [h])
      (Real.exp_pos ((a+b)/2)).le
    rw [mul_sub _ (Real.exp _) (Real.exp _),← Real.exp_add,← Real.exp_add,
      show (a+b)/2 + (b-a)/2 = b by ring,show (a+b)/2 + -((b-a)/2) = a by ring] at ht
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hab)
  rcases le_total x y with h|h
  · exact aux x y h
  rw [add_comm x y,← neg_sub x y,neg_sq,← neg_sub (Real.exp x) (Real.exp y),neg_mul_neg]
  exact aux y x h

theorem log_speed (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {a b : ℝ} (h : a ≤ b) (V : Ω) :
    |logRow β b Y u T V - logRow β a Y u T V| ≤ H*(b-a) := by
  rcases h.eq_or_lt with h|h
  · simp [h]
  let F := fun r ↦ logRow β r Y u T V
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
    (log_score β t hc u T V).continuousAt
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ wallSignal β t Y u T V)
    h hF.continuousOn (fun t _ ↦ log_score β t hc u T V)
  have hS : |wallSignal β t Y u T V| ≤ H := mean_bound β (fasten T u V)
    (tilt_cont t hc) (fun _ ↦ Real.exp_pos _) (held_center_cost β u (tilt_cont t hc)
      (fun _ ↦ Real.exp_pos _) hc ho)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr h)] at hS
  exact (div_le_iff₀ (sub_pos.mpr h)).mp hS

theorem slope_square (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (free : ∀ e ∈ T, u e = none)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {v w : ℝ} (h : v < w) {t : ℝ} (ht : t ∈ Set.Icc v w) :
    let F := wallSlope β v w Y u T
    average β t Y u (fun U ↦ F U ^ 2) ≤
      Real.exp (H*(w-v)/2) * signedStep β v w Y u T / (w-v) := by
  intro F
  let K := Real.exp (H*(w-v)/2)
  let p := fun r ↦ density β r Y u T
  have cp (r) : Continuous (p r) := Real.continuous_exp.comp (log_cont β r hc u T)
  have cf : Continuous F := slope_cont β v w hc u T
  have fix := slope_fixed β v w Y u T
  have hs : signedStep β v w Y u T = ∫ V, (p w V - p v V) * F V ∂π₀ := by
    unfold signedStep
    erw [density_test β w hc cf u T free fix,density_test β v hc cf u T free fix,
      ← integral_sub (integrable_cont ((cp w).mul cf)) (integrable_cont ((cp v).mul cf))]
    exact integral_congr_ae (.of_forall fun U ↦ (sub_mul (p w U) (p v U) (F U)).symm)
  rw [density_test β t hc (f := fun U ↦ F U ^ 2) (cf.pow 2) u T free
    (fun U W ↦ congrArg (fun z : ℝ ↦ z^2) (fix U W)),hs,← integral_const_mul,← integral_div]
  refine integral_mono (integrable_cont ((cp t).mul (cf.pow 2)))
    (((integrable_cont (((cp w).sub (cp v)).mul cf)).const_mul K).div_const _) fun U ↦ ?_
  let x := logRow β v Y u T U
  let y := logRow β w Y u T U
  have ha : p t U ≤ K * Real.exp ((x+y)/2) := by
    unfold p density K
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold x y
    linarith only [(abs_le.mp (log_speed β hc u T ho ht.1 U)).2,
      (abs_le.mp (log_speed β hc u T ho ht.2 U)).1]
  have hh := sub_pos.mpr h
  have hm := mul_le_mul_of_nonneg_left (log_mean x y) (Real.exp_pos (H*(w-v)/2)).le
  change p t U * ((y-x)/(w-v))^2 ≤ K * ((Real.exp y - Real.exp x) * ((y-x)/(w-v))) / (w-v)
  refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
  calc
    _ = K * (Real.exp ((x+y)/2) * (y-x)^2) / (w-v)^2 := by field_simp
    _ ≤ K * ((Real.exp y - Real.exp x) * (y-x)) / (w-v)^2 :=
      div_le_div_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by field_simp

/-- The true prediction controls the signed change without charging
the underlying volume variance. This direction needs no mesh error. -/
theorem entropy_energy (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (free : ∀ e ∈ T, u e = none)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {v w : ℝ} (h : v < w)
    (hi : IntervalIntegrable (fun t ↦ wallEnergy β t Y u T) MeasureTheory.volume v w) :
    signedStep β v w Y u T ≤
      Real.exp (H*(w-v)/2) * ∫ t in v..w, wallEnergy β t Y u T := by
  let F := wallSlope β v w Y u T
  let R := covPath β Y u Set.univ F
  let K := Real.exp (H*(w-v)/2)
  let J := signedStep β v w Y u T
  have hk : 0 < K := Real.exp_pos _
  have hf : Continuous F := slope_cont _ _ _ hc _ _
  have hR : Continuous R := cov_cont β u hc hf MeasurableSet.univ
  have hr := hR.intervalIntegrable (μ := MeasureTheory.volume) v w
  have he : (∫ t in v..w, R t) = J := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ average_deriv β u hc hf MeasurableSet.univ t) hr]
    simp only [Set.indicator_univ,J,signedStep,F]
  have upper (t) (ht : t ∈ Set.Icc v w) :
      2 * R t ≤ K * wallEnergy β t Y u T + J / (w-v) := by
    let S := wallSignal β t Y u T
    have hs : Continuous S := wallSignal_cont β t hc u T
    have ho' := ordered_mean β t hc u (f := fun U ↦ 2*K*(F U*S U))
      (g := fun U ↦ K^2*S U^2 + F U^2)
      ((continuous_const (y := 2*K)).mul (hf.mul hs))
      ((continuous_const (y := K^2)).mul (hs.pow 2) |>.add (hf.pow 2))
      (fun U ↦ by linarith only [sq_nonneg (K * S U - F U)])
    have h₁ : average β t Y u (fun U ↦ 2*K*(F U * S U)) = 2*K * R t := by
      rw [show R t = _ from wall_test β t hc hf u T (slope_fixed β v w Y u T)]
      simpa only [zero_mul,add_zero] using mean_linear β t hc u (f := fun U ↦ F U * S U)
        (hf.mul hs) hf (2*K) 0
    have h₂ : average β t Y u (fun U ↦ K^2 * S U ^ 2 + F U ^ 2) =
        K^2 * wallEnergy β t Y u T + average β t Y u (fun U ↦ F U ^ 2) := by
      simpa only [one_mul,wallEnergy,S] using mean_linear β t hc u (f := fun U ↦ S U ^ 2)
        (g := fun U ↦ F U ^ 2) (hs.pow 2) (hf.pow 2) (K^2) 1
    rw [h₁,h₂] at ho'
    have h₃ : average β t Y u (fun U ↦ F U ^ 2) ≤ K * J / (w-v) :=
      slope_square β hc u T free ho h ht
    apply le_of_mul_le_mul_left _ hk
    rw [mul_div_assoc] at h₃
    linarith only [ho',h₃]
  have hj : IntervalIntegrable (fun _ ↦ J/(w-v)) MeasureTheory.volume v w :=
    intervalIntegrable_const
  have hu := intervalIntegral.integral_mono_on h.le (hr.const_mul 2) ((hi.const_mul K).add hj)
    upper
  rw [intervalIntegral.integral_const_mul,he,intervalIntegral.integral_add (hi.const_mul _) hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
    mul_div_cancel₀ _ (sub_pos.mpr h).ne'] at hu
  change J ≤ K * _
  linarith only [hu]

/-- The step size survives both density normalizations. Summing
over a full uniform grid therefore leaves no growing factor J. -/
theorem entropy_mesh (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {es : List L} (hv : admissibleOrder es u T) (ht : ∀ l ∈ T, l ∈ es)
    {J : ℕ} (hJ : 0 < J) :
    (∑ k ∈ Finset.range J, edgeEntropy β Y u T J k) / J ≤
      Real.exp (H / (2*J)) * (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u T) / (J:ℝ)^2 := by
  let W := fun t ↦ wallEnergy β t Y u T
  let x := fun i : ℕ ↦ (i:ℝ)/J
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hz : x 0 = 0 := by simp [x]
  have he : x J = 1 := div_self hj.ne'
  have hg (i) : x (i+1) - x i = 1 / (J:ℝ) := by
    unfold x
    push_cast
    ring
  have hx (i) : x i < x (i+1) := sub_pos.mp ((hg i).symm ▸ (by positivity : 0 < 1 / (J:ℝ)))
  have hi : IntervalIntegrable W MeasureTheory.volume 0 1 := by
    have h₀ : W = fun t ↦ runCost β Y u (1/10) true es u t +
        runCost β Y u (1/10) false es u t :=
      funext fun t ↦ (pass_energy β t hc u (1/10) ho hv ht).symm
    rw [h₀]
    exact (time_integrable β hc u _ ho hv true).add (time_integrable β hc u _ ho hv false)
  have Hs (i) (h : i < J) : IntervalIntegrable W MeasureTheory.volume (x i) (x (i+1)) := by
    refine hi.mono_set ?_
    rw [Set.uIcc_of_le zero_le_one,Set.uIcc_of_le (hx i).le]
    refine Set.Icc_subset_Icc (by unfold x; positivity) ?_
    exact (div_le_one hj).mpr (by exact_mod_cast (show i+1 ≤ J from h))
  have free : ∀ e ∈ T, u e = none := fun e he ↦ (hv.2 e (ht e he)).1
  let K := Real.exp (H/(2*J))
  have aux (k : ℕ) (hk : k ∈ Finset.range J) :
      J * edgeEntropy β Y u T J k ≤ K * ∫ t in x k..x (k+1), W t := by
    rw [← (entropy_step β hc u T free hJ k).2.2.2]
    have h := entropy_energy β hc u T free ho (hx k) (Hs k (Finset.mem_range.mp hk))
    rw [hg, show H*(1/(J:ℝ))/2 = H/(2*J) by ring] at h
    exact h
  have hs := Finset.sum_le_sum aux
  rw [← Finset.mul_sum,← Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals Hs,
    hz,he] at hs
  rw [intervalIntegral.integral_comp_sub_left (f := W),sub_self,sub_zero,sq,
    ← div_div, div_le_div_iff_of_pos_right hj, le_div_iff₀ hj,mul_comm _ (J:ℝ)]
  exact hs

/-- A certified loss for an exponential lower profile on every held
fiber. It is paid on every grid, including a single step. -/
theorem exp_debit (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {K r : ℝ} (hr : 0 < r)
    (floor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ V, K * Real.exp (-r * t) ≤
      remaining β t Y (fasten T u V)) {J : ℕ} (hJ : 0 < J) :
    samples β Y u T J + K / r * (1 - Real.exp (-r)) ≤
      average β 1 Y u Y - average β 0 Y u Y := by
  let f := fun t ↦ Real.exp (-r*t)
  have df (t : ℝ) : HasDerivAt f (f t * -r) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-r)).exp
  let P := fun t ↦ K / r^2 * f t
  let B := fun t ↦ -(K / r) * f t
  have hp (t : ℝ) : HasDerivAt P (B t) t := by
    refine ((df t).const_mul (K / r^2)).congr_deriv ?_
    unfold B
    field_simp
  have hb (t : ℝ) : HasDerivAt B (K * f t) t := by
    refine ((df t).const_mul (-(K/r))).congr_deriv ?_
    field_simp
  have h := mesh_subtract β hc u T hp hb floor hJ
  rwa [show K / r * (1 - Real.exp (-r)) = B 1 - B 0 by
    simp only [B,f,mul_one,mul_zero,Real.exp_zero]; ring]

theorem five_pressure (β : ℝ) {q : ℝ} (hq : 0 ≤ q)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) {J : ℕ} (hJ : 0 < J) :
    meshPrice β q Y u T J ≤ (∑ i ∈ Finset.range 5, q^i) * H := by
  have hh := held_pressure β hc u ho
  have hi := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t) hi] at hh
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (s := Finset.range 5) fun i _ ↦ mul_le_mul_of_nonneg_left
    ((samples_pressure β hc u (T i) hJ).trans hh) (pow_nonneg hq i)

/-- Charge the full pressure only on the mesh error. This permits
a uniform additive comparison even when the original variance grows. -/
theorem close_above (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {es : List L} (hv : admissibleOrder es u T) (ht : ∀ l ∈ T, l ∈ es)
    {J : ℕ} (hJ : 0 < J) :
    samples β Y u T J ≤ (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u T) + H^2/J/2 := by
  let A := samples β Y u T J
  let I := ∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u T
  let x := H/(2*J)
  have hh : 0 ≤ H := (abs_nonneg _).trans (ho 1 1)
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have free : ∀ e ∈ T, u e = none := fun e he ↦ (hv.2 e (ht e he)).1
  have he : A = J * ∑ k ∈ Finset.range J, edgeEntropy β Y u T J k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (entropy_step β hc u T free hJ k).2.2.2
  have ha : 0 ≤ A := by
    rw [he]
    exact mul_nonneg hj.le (Finset.sum_nonneg fun k _ ↦ (entropy_step β hc u T free hJ k).2.2.1)
  have ha' : A ≤ H := by
    have hw := held_pressure β hc u ho
    have hi := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t) hi] at hw
    exact (samples_pressure β hc u T hJ).trans hw
  have hi : Real.exp (-x) * A ≤ I := by
    have h := entropy_mesh β hc u T ho hv ht hJ
    rw [sq (J:ℝ),← div_div, div_le_div_iff_of_pos_right hj,le_div_iff₀ hj,
      mul_comm _ (J:ℝ),← he] at h
    rw [Real.exp_neg,← div_eq_inv_mul,div_le_iff₀' (Real.exp_pos _)]
    exact h
  have hx : x * A ≤ H^2/J/2 := by
    refine (mul_le_mul_of_nonneg_left ha' (by unfold x; positivity : 0 ≤ x)).trans_eq ?_
    unfold x
    ring
  change A ≤ I + _
  linarith only [hi,hx,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) ha]

theorem one_grid (β : ℝ) {q ε : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hε : 0 < ε)
    {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {D : ℕ} (hd : 5 * D ≤ R / 32) (E : ℕ → List L)
    (he : ∀ i ≤ 5, (E i).Nodup ∧ ∀ l, l ∈ E i ↔ l ∈ nearPair x R D i)
    {J : ℕ} (hJ : intervals β R c ε ≤ J) :
    let Y := origin β R c b σ x u v
    let W := wallPrice β q Y u 5 (nearPair x R D)
    let A := meshPrice β q Y u (nearPair x R D) J
    W ≤ 2*A + ε/2 ∧ A ≤ W + ε/2 := by
  intro Y W A
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  let T := nearPair x R D
  let f := fun i ↦ q^i * (∫ t in (0:ℝ)..1, wallEnergy β (1-t) Y u (T i))
  let g := fun i ↦ q^i * samples β Y u (T i) J
  have pair (i : ℕ) (hi : i ∈ Finset.range 5) :
      f i ≤ 2*g i + ε/10 ∧ g i ≤ f i + ε/10 := by
    have hi' := (Finset.mem_range.mp hi).le
    obtain ⟨hn,hh⟩ := he i hi'
    have hei : admissibleOrder (E i) u (T i) := by
      refine ⟨hn,?_⟩
      intro l hl
      have htt := (Finset.mem_filter.mp ((hh l).mp hl)).2
      unfold radius Nat.dist at htt
      have := (Nat.mul_le_mul_right D hi').trans hd
      exact ⟨(hu l).mpr (by omega), (hh l).mp hl⟩
    obtain ⟨h₁,_⟩ := sampled β hc u (T i) (one_range β hr hR c b σ x hu hv)
      hei (fun l ↦ (hh l).mpr) (show 0 < J from lt_of_lt_of_le (Nat.succ_pos _) hJ)
    have h₂ := close_above β hc u (T i) (one_range β hr hR c b σ x hu hv)
      hei (fun l ↦ (hh l).mpr) (show 0 < J from lt_of_lt_of_le (Nat.succ_pos _) hJ)
    have h₃ := (mul_le_of_le_one_left (by positivity : 0 ≤ (scalePrice β R c)^2/(J:ℝ))
      (pow_le_one₀ hq hq' : q^i ≤ 1)).trans (mesh_loss β R c hε hJ).1
    have hl := (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hq hq' : q^i ≤ 1)).trans
      (mesh_loss β R c hε hJ).2
    have hq₀ := pow_nonneg hq i
    unfold f g
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hq₀,
      mul_le_mul_of_nonneg_left h₂ hq₀,hl,h₃,hε]
  have h₁ := Finset.sum_le_sum (s := Finset.range 5) fun i hi ↦ (pair i hi).1
  have h₂ := Finset.sum_le_sum (s := Finset.range 5) fun i hi ↦ (pair i hi).2
  have he' : (∑ _i ∈ Finset.range 5, ε/10) = ε/2 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_add_distrib,← Finset.mul_sum,he'] at h₁
  rw [Finset.sum_add_distrib,he'] at h₂
  exact ⟨h₁,h₂⟩

/-- The signed five-integral price is comparable, to arbitrary
additive precision per origin, to finite endpoint comparisons on
the true marginal laws. The number of samples is independent of
the tuple and the size of the periodic box at a given R and β. -/
theorem five_grid {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    ∀ J : ℕ, intervals β R c ε ≤ J →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let A := ∑ j, meshPrice β q (Z j) (u j) (nearPair (x j) R D) J
    let d := fun k ↦ ∑ j, charge β q (Z j) (u j) (nearPair (x j) R D) J k
    (∀ k < J, 0 ≤ d k) ∧ A = J * ∑ k ∈ Finset.range J, d k ∧
    (∀ B : ℝ, A ≤ B * n ↔ (∑ k ∈ Finset.range J, d k) / J ≤ B * n / (J:ℝ)^2) ∧
    C ≤ 3*A + ε*n ∧ A ≤ 3/2*C + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := orders (1/5) (by norm_num) (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c (ε/2) (by positivity),eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256+160*D)] with m hm hz hm'
  intro R β M₂ q
  refine ⟨hm.1,?_⟩
  intro n b σ x hs u v hu hv E he J hJ Y Z C A d
  have hr : m + R/2 ≤ R + 2 := hz.2.1
  have hh : R/2 < M₂ := hz.2.2.1
  obtain ⟨h₁,h₂⟩ := hm.2 n b σ x hs u v hu hv E he
  let W := ∑ j, wallPrice β q (Z j) (u j) 5 (nearPair (x j) R D)
  have hj : |W-C| ≤ 1/5 * (C+W+ε/2*n) := h₁.trans h₂
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := (le_mul_of_one_le_right hq (by
    exact_mod_cast (by omega : 1 ≤ R) : (1:ℝ) ≤ R)).trans hm.1
  have hz' (j : Fin n) : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hf (j : Fin n) (i : ℕ) (hi : i < 5) (l) (hl : l ∈ nearPair (x j) R D i) :
      u j l = none := by
    have hdist := (Finset.mem_filter.mp hl).2
    unfold radius Nat.dist at hdist
    have := Nat.mul_le_mul_right D hi.le
    exact (hu j l).mpr (by omega)
  have hj' : 0 < J := lt_of_lt_of_le (Nat.succ_pos _) hJ
  have hbud := budget β hq Z hz' u (fun j ↦ nearPair (x j) R D) hf hj'
  refine ⟨(hbud 0).1,(hbud 0).2.1,fun B ↦ (hbud B).2.2,?_⟩
  have ht (j : Fin n) := one_grid β hq hq' hε (by omega : 128 ≤ R) hh c (b j) (σ j)
    (x j) (hu j) (hv j) (by omega : 5*D ≤ R/32) (E j) (he j) hJ
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (ht j).1
  have h₄ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (ht j).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₃
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₄
  change W ≤ 2*A + n*(ε/2) at h₃
  change A ≤ W + n*(ε/2) at h₄
  constructor <;> linarith only [h₃,h₄,(abs_le.mp hj).1,(abs_le.mp hj).2,
    show 0 ≤ ε*n by positivity]

end
end Aperanton.SignedOrderWilson4D

/-!
## Two hidden links of the actual growing electric and magnetic sources

Test of the initial variance method. The exterior can include arbitrary
extra pins outside a fixed window, in particular the two wall layers.
The claimed lower bound concerns the full conditional variance on a
fixed fiber, not a lower bound on a projected prediction.
-/

namespace Aperanton.CornerResponseWilson4D
open Aperanton.HeldOriginWilson4D (origin selected)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink)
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

open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear curvBilinear_conj
  curvBilinear_inv_left curvBilinear_inv_right)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (icnrParTransSpatialPlaq)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
  (linkRightMul continuous_linkRightMul measurePreserving_linkRightMul_linkHaar4D)
open Aperanton.Su2OneLinkSharpRow4D (plaqSum_update_eq stapleEnergy)
open Aperanton.CentreFluxSU2Sectors4D (charPlaq_negOne_mul charPlaq_one su2NegOne_eq_su2DiagI_sq)
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary su2_abs_charPlaq_le_two)
open Aperanton.OrdinaryWilsonHeadsWithTheEntireExteriorHeld4D (held_heads patchMean)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_self
  torusInfDist_shiftSite4D_le_one)
noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)

local notation "Wgt" => wilsonBoltzmann4D χ

def held (β : ℝ) (u : L → Option G) (f : Ω → ℝ) :=
  average β 0 (fun _ ↦ 0) u f

theorem held_eq (β : ℝ) (u : L → Option G) (f : Ω → ℝ) :
    held β u f = parent β u f / parent β u (fun _ ↦ 1) := by
  have h : PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) 0 = fun _ ↦ 1 := by
    funext U; simp [PinnedHeadTest4D.tilt]
  simp only [held,average,meanAt,h,one_mul]

theorem parent_form (β : ℝ) (u : L → Option G) (f : Ω → ℝ) :
    parent β u f = ∫ U, Wgt β (fill u U) * f (fill u U) ∂π₀ := rfl

theorem parent_integrable (β : ℝ) (u : L → Option G) {f : Ω → ℝ} (hf : Continuous f) :
    Integrable (fun U ↦ Wgt β (fill u U) * f (fill u U)) π₀ :=
  integrable_cont (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul
    hf).comp (pin_field u))

theorem parent_one (β : ℝ) (u : L → Option G) :
    0 < parent β u (fun _ ↦ 1) := by
  have h := denominator_pos β 0 (continuous_const (y := (0 : ℝ))) u
  rwa [show PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) 0 = fun _ ↦ 1 by
    funext U; simp [PinnedHeadTest4D.tilt]] at h

theorem parent_mono (β : ℝ) (u : L → Option G) {f g : Ω → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ U, f (fill u U) ≤ g (fill u U)) :
    parent β u f ≤ parent β u g := by
  refine integral_mono (parent_integrable β u hf) (parent_integrable β u hg) fun U ↦ ?_
  exact mul_le_mul_of_nonneg_left (h U) (wilsonBoltzmann4D_pos _ _ _).le

theorem parent_linear (β : ℝ) (u : L → Option G) {f g : Ω → ℝ} (hf : Continuous f)
    (hg : Continuous g) (a b : ℝ) :
    parent β u (fun V ↦ a * f V + b * g V) = a * parent β u f + b * parent β u g := by
  rw [parent_form,parent_form,parent_form,← integral_const_mul,← integral_const_mul,
    ← integral_add ((parent_integrable β u hf).const_mul a)
      ((parent_integrable β u hg).const_mul b)]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  dsimp only
  ring

/-- Endpoint comparison, including both normalizers. -/
theorem tilt_mean_ge (β : ℝ) (u : L → Option G) {Y S : Ω → ℝ}
    (hy : Continuous Y) (hs : Continuous S)
    (hz : parent β u (PinnedHeadTest4D.tilt S 1) ≤ parent β u (PinnedHeadTest4D.tilt Y 1)) :
    held β u S ≤ average β 1 Y u Y := by
  let a := held β u S
  let T := PinnedHeadTest4D.tilt Y 1
  have ht : Continuous T := tilt_cont _ hy
  have hp := parent_one β u
  have ha : a * parent β u (fun _ ↦ 1) = parent β u S := by
    rw [show a = _ from held_eq β u S,div_mul_cancel₀ _ hp.ne']
  have he (x : ℝ) :
      Real.exp a * x + Real.exp a * (1-a) * 1 ≤ Real.exp (1*x) := by
    have ht' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-a)) (Real.exp_pos a).le
    rw [← Real.exp_add,show a + (x-a) = x by ring] at ht'
    rw [one_mul]
    linarith only [ht']
  have hl : Real.exp a * parent β u (fun _ ↦ 1) ≤ parent β u T := by
    change _ ≤ parent β u (PinnedHeadTest4D.tilt Y 1)
    refine le_trans ?_ hz
    have h := parent_mono β u
      ((continuous_const.mul hs).add (continuous_const.mul continuous_const))
      (tilt_cont 1 hs)
      (f := fun V ↦ Real.exp a * S V + (Real.exp a * (1-a)) * 1)
      (fun V ↦ he (S (fill u V)))
    rw [parent_linear β u hs continuous_const] at h
    have ha₁ := congrArg (Real.exp a * ·) ha
    linarith only [h,ha₁]
  have hl' : parent β u (fun V ↦ (1 + a) * T V + (-Real.exp a) * 1) ≤
      parent β u (fun V ↦ T V * Y V) := by
    refine parent_mono β u ((continuous_const.mul ht).add (continuous_const.mul continuous_const))
      (ht.mul hy) fun U ↦ ?_
    let y := Y (fill u U)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-y)) (Real.exp_pos y).le
    rw [← Real.exp_add,show y + (a-y) = a by ring] at h
    simp only [T,PinnedHeadTest4D.tilt,one_mul]
    change (1 + a) * Real.exp y + -Real.exp a * 1 ≤ Real.exp y * y
    linarith
  rw [parent_linear β u ht continuous_const] at hl'
  change a ≤ parent β u (fun V ↦ T V * Y V) / parent β u T
  rw [le_div_iff₀ (show 0 < parent β u T from denominator_pos β 1 hy u)]
  linarith only [hl,hl']

local notation "V₅" => G × G × G × G × G
local notation "I₁" => LatticeGaugeModel4D.su2DiagI

/-- The conjugation in the upper face is retained here. -/
def effect (q r H J K : G) : ℝ :=
  2 * curvBilinear χ (q * H) (q * J * q⁻¹) -
  2 * curvBilinear χ (q * H) (K * r⁻¹)

theorem effect_at (H J K A B : G) :
    effect (A * H⁻¹) (B⁻¹ * K) H J K =
    2 * curvBilinear χ A (H⁻¹ * J * H) - 2 * curvBilinear χ A B := by
  unfold effect
  rw [show A * H⁻¹ * H = A by group, show K * (B⁻¹ * K)⁻¹ = B by group]
  have h := curvBilinear_conj χ (charPlaq_conj G su2FundRep) A A (H⁻¹ * J * H)
  rw [show A * A * A⁻¹ = A by group,
    show A * (H⁻¹ * J * H) * A⁻¹ = A * H⁻¹ * J * (A * H⁻¹)⁻¹ by group] at h
  rw [h]

theorem field_extremes (H J K : G) :
    (∃ q r, 8 ≤ effect q r H J K) ∧ (∃ q r, effect q r H J K ≤ -8) := by
  have hI : curvBilinear χ I₁ I₁ = 4 := by
    have hg := charPlaq_negOne_mul 1
    rw [mul_one,charPlaq_one,su2NegOne_eq_su2DiagI_sq,sq] at hg
    rw [curvBilinear,inv_mul_cancel,charPlaq_one,hg]
    norm_num
  have hJ := curvBilinear_inv_right χ (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) I₁ I₁
  let f (A B : G) := effect (A * H⁻¹) (B⁻¹ * K) H J K
  have neg (B : G) : f I₁⁻¹ B = -f I₁ B := by
    unfold f
    rw [effect_at,effect_at,curvBilinear_inv_left,curvBilinear_inv_left]
    ring
  have gap : f I₁ I₁⁻¹ - f I₁ I₁ = 16 := by
    unfold f
    rw [effect_at,effect_at,hJ,hI]
    ring
  rcases le_total 8 (f I₁ I₁⁻¹) with h | h
  · exact ⟨⟨_,_,h⟩,⟨I₁⁻¹*H⁻¹,(I₁⁻¹)⁻¹*K,(neg I₁⁻¹).le.trans (neg_le_neg h)⟩⟩
  have h' : f I₁ I₁ ≤ -8 := by linarith
  exact ⟨⟨I₁⁻¹*H⁻¹,I₁⁻¹*K,(show 8 ≤ f I₁⁻¹ I₁ by rw [neg]; linarith)⟩,⟨_,_,h'⟩⟩

def kick (z : V₅) (g : G × G) : ℝ :=
  effect (z.1 * g.1) (z.2.1 * g.2) z.2.2.1 z.2.2.2.1 z.2.2.2.2

set_option maxHeartbeats 900000 in
-- Composing the five character factors generates a large continuity proof.
theorem kick_cont (g : G × G) : Continuous (fun z ↦ kick z g) := by
  have hc := continuous_charPlaq G su2FundRep
  unfold kick effect curvBilinear
  exact (continuous_const.mul
    ((hc.comp (by fun_prop)).sub (hc.comp (by fun_prop)))).sub
      (continuous_const.mul ((hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))))

/-- Only these fixed Haar translations are used, even though the
winning member of the cover can depend on the whole configuration. -/
theorem finite_turns : ∃ T : Finset (G × G), T.Nonempty ∧
    ∀ (z : V₅) (a : ℝ), ∃ g ∈ T, 6 * |a| ≤ a * kick z g := by
  classical
  have f (a : ℝ) (ha : a = 1 ∨ a = -1) :
      ∃ T : Finset (G × G), ∀ z : V₅, ∃ g ∈ T, 6 < a * kick z g := by
    let U (g : G × G) := {z : V₅ | 6 < a * kick z g}
    have ho (g) : IsOpen (U g) := isOpen_lt continuous_const (continuous_const.mul (kick_cont g))
    have hc : Set.univ ⊆ ⋃ g, U g := by
      intro z _
      have h : ∃ q r, 6 < a * effect q r z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
        obtain ⟨hp,hn⟩ := field_extremes z.2.2.1 z.2.2.2.1 z.2.2.2.2
        rcases ha with rfl | rfl
        · obtain ⟨q,r,h⟩ := hp
          exact ⟨q,r,by linarith⟩
        obtain ⟨q,r,h⟩ := hn
        exact ⟨q,r,by linarith⟩
      obtain ⟨q,r,hq⟩ := h
      refine Set.mem_iUnion.mpr ⟨(z.1⁻¹ * q,z.2.1⁻¹ * r),?_⟩
      simpa only [U,Set.mem_ofPred,kick,mul_inv_cancel_left] using hq
    obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho hc
    refine ⟨T,fun z ↦ ?_⟩
    obtain ⟨g,hg,hz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ z))
    exact ⟨g,hg,hz⟩
  obtain ⟨P,hP⟩ := f 1 (.inl rfl)
  obtain ⟨N,hN⟩ := f (-1) (.inr rfl)
  obtain ⟨g,hg,_⟩ := hP 1
  refine ⟨P ∪ N,⟨g,Finset.mem_union_left _ hg⟩,?_⟩
  intro z a
  rcases le_total 0 a with h | h
  · obtain ⟨j,hj,hj'⟩ := hP z
    refine ⟨j,Finset.mem_union_left _ hj,?_⟩
    rw [abs_of_nonneg h,mul_comm 6]
    exact mul_le_mul_of_nonneg_left (by linarith) h
  obtain ⟨j,hj,hj'⟩ := hN z
  refine ⟨j,Finset.mem_union_right _ hj,?_⟩
  rw [abs_of_nonpos h]
  linarith only [mul_le_mul_of_nonpos_left hj'.le h]

def firstDir (b : Bool) : Fin 4 := if b then 2 else 1
def lastDir (b : Bool) : Fin 4 := if b then 3 else 2

def move (b : Bool) (x : Λ) (g : G × G) (U : Ω) :=
  linkRightMul (x,lastDir b) g.2 (linkRightMul (x,0) g.1 U)

theorem move_preserves (b : Bool) (x : Λ) (g : G × G) :
    MeasurePreserving (move b x g) π₀ π₀ :=
  (measurePreserving_linkRightMul_linkHaar4D G (x,lastDir b) g.2).comp
    (measurePreserving_linkRightMul_linkHaar4D G (x,0) g.1)

omit [NeZero M] in
theorem move_cont (b : Bool) (x : Λ) (g : G × G) :
    Continuous (move b x g) :=
  (continuous_linkRightMul G (x,lastDir b) g.2).comp (continuous_linkRightMul G (x,0) g.1)

omit [NeZero M] in
theorem move_off {x y : Λ} (hy : y ≠ x) (b : Bool) (g : G × G) (U : Ω) (i : Fin 4) :
    move b x g U (y,i) = U (y,i) := by
  simp [move,linkRightMul,hy]

omit [NeZero M] in
theorem move_fill (b : Bool) (x : Λ) (g : G × G) (U : Ω) {h : L → Option G}
    (hf : ∀ i, h (x, i) = none) :
    fill h (move b x g U) = move b x g (fill h U) := by
  funext ⟨y,i⟩
  by_cases hy : y = x
  · subst y
    simp [move,linkRightMul,fill,hf,Function.update_apply]
  simp [fill,move_off hy]

omit [NeZero M] in
theorem step_ne {x y : Λ} {d : ℕ} (hd : d + 1 < M)
    (h : ∀ i, ∃ j : ℕ, j ≤ d ∧ y i = (j : ZMod (cube4 M i)) + x i) (l : Fin 4) :
    shiftSite4D y l ≠ x ∧
    ∀ i, ∃ j : ℕ, j ≤ d+1 ∧ shiftSite4D y l i = (j : ZMod (cube4 M i)) + x i := by
  constructor
  · intro he
    obtain ⟨j,hj,hj'⟩ := h l
    have hl := congrFun he l
    simp only [shiftSite4D,Function.update_self,hj'] at hl
    have hz : ((j+1:ℕ) : ZMod (cube4 M l)) = 0 := by
      have : ((j+1:ℕ) : ZMod (cube4 M l)) + x l = 0 + x l := by
        calc
          _ = (j : ZMod (cube4 M l)) + x l + 1 := by push_cast; abel
          _ = _ := by rw [hl,zero_add]
      exact add_right_cancel this
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by change j+1 < M; omega),ZMod.val_zero] at hv
    omega
  intro i
  obtain ⟨j,hj,hj'⟩ := h i
  by_cases hi : i = l
  · subst i
    exact ⟨j+1,by omega,by simp only [shiftSite4D,Function.update_self,hj']; push_cast; abel⟩
  exact ⟨j,by omega,by simpa only [shiftSite4D,Function.update_of_ne hi] using hj'⟩

omit [NeZero M] in
theorem no_return {x y : Λ} {R : ℕ} (h : y ∈ coreBoxAt M R x) (hm : R / 2 + 2 < M) :
    (∀ i, shiftSite4D y i ≠ x) ∧ ∀ i j, shiftSite4D (shiftSite4D y i) j ≠ x := by
  have hv : ∀ i, ∃ j : ℕ, j ≤ R/2 ∧ y i = (j : ZMod (cube4 M i)) + x i := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    exact fun i ↦ ⟨k i, Nat.lt_succ_iff.mp (k i).2,rfl⟩
  have hs := step_ne (by omega : R/2+1 < M) hv
  exact ⟨fun i ↦ (hs i).1, fun i j ↦ (step_ne hm (hs i).2 j).1⟩

omit [NeZero M] in
theorem other_sites {x y : Λ} {R : ℕ} (hm : R / 2 + 2 < M)
    (h : y ∈ coreBoxAt M R x) (hy : y ≠ x) (b : Bool) (g : G × G) (U : Ω) :
    electricMagnetic b y (move b x g U) = electricMagnetic b y U := by
  obtain ⟨h₁,h₂⟩ := no_return h hm
  change WilsonContactHead.raw (firstDir b) (lastDir b) y (move b x g U) =
    WilsonContactHead.raw (firstDir b) (lastDir b) y U
  rw [WilsonContactHead.raw_eq,WilsonContactHead.raw_eq]
  simp only [orientedPlaqHolonomy4D,icnrParTransSpatialPlaq,move_off hy,move_off (h₁ _),
    move_off (h₂ _ _)]

def factors (b : Bool) (x : Λ) (U : Ω) : V₅ :=
  let k := firstDir b
  let l := lastDir b
  (U (x,0), U (x,l),
   U (shiftSite4D x 0,1) * (U (shiftSite4D x 1,0))⁻¹ * (U (x,1))⁻¹,
   orientedPlaqHolonomy4D U (shiftSite4D x 0) k l,
   U (x,k) * U (shiftSite4D x k,l) * (U (shiftSite4D x l,k))⁻¹)

omit [NeZero M] in
theorem at_origin (hm : 2 < M) (b : Bool) (x : Λ) (U : Ω) (g : G × G) :
    electricMagnetic b x (move b x g U) = kick (factors b x U) g := by
  obtain ⟨h₁,h₂⟩ := no_return (core_origin 0 x) (by omega)
  change WilsonContactHead.raw (firstDir b) (lastDir b) x (move b x g U) = _
  rw [WilsonContactHead.raw_eq]
  have hs (i : Fin 4) (hi : i ≠ 0) (hi' : i ≠ lastDir b) :
      move b x g U (x,i) = U (x,i) := by simp [move,linkRightMul,hi,hi']
  have h₀ : move b x g U (x,0) = U (x,0) * g.1 := by
    cases b <;> simp [move,linkRightMul,lastDir]
  have hl : move b x g U (x,lastDir b) = U (x,lastDir b) * g.2 := by
    cases b <;> simp [move,linkRightMul,lastDir]
  have hp := hs 1 (by decide) (by cases b <;> decide)
  have hk := hs (firstDir b) (by cases b <;> decide) (by cases b <;> decide)
  simp only [kick,factors,effect,icnrParTransSpatialPlaq,orientedPlaqHolonomy4D,
    move_off (h₁ _),move_off (h₂ _ _),h₀,hp,hk,hl,SU2StapledNormalizer4D.chi,mul_assoc]

def coeff (R : ℕ) (c : Bool → ℝ) (b σ : Bool) :=
  amplitude R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) 0

open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_symm)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (torusInfDist_le_of_mem_coreBoxAt)

omit [NeZero M] in
theorem line_changes {x z y : Λ} {R : ℕ} (hm : R / 2 + 2 < M) (b : Bool)
    (hz : ∀ j, j ≠ lastDir b → z j = x j)
    (h : y ∈ coreBoxAt M R x) (hy : y ≠ z) (g : G × G) (U : Ω) :
    electricMagnetic b y (move b z g U) = electricMagnetic b y U := by
  have hv : ∀ i, ∃ j : ℕ, j ≤ R/2 ∧ y i = (j : ZMod (cube4 M i)) + x i := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hw
    exact fun i ↦ ⟨k i, Nat.lt_succ_iff.mp (k i).2,rfl⟩
  have away (W : Λ) (hw : ∀ i, ∃ j : ℕ, j ≤ R/2 + 1 ∧ W i = (j : ZMod (cube4 M i)) + x i)
      (i : Fin 4) (hi : i ≠ lastDir b) : shiftSite4D W i ≠ z := by
    intro he
    obtain ⟨j,hj,hj'⟩ := hw i
    have hl := congrFun he i
    simp only [shiftSite4D,Function.update_self,hj',hz i hi] at hl
    have ht : ((j+1 : ℕ) : ZMod (cube4 M i)) + x i = 0 + x i := by
      calc
        _ = (j : ZMod (cube4 M i)) + x i + 1 := by push_cast; abel
        _ = _ := by rw [hl,zero_add]
    have hh := congrArg ZMod.val (add_right_cancel ht)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by change j+1 < M; omega),ZMod.val_zero] at hh
    omega
  have hy' := away y (fun i ↦ by
    obtain ⟨j,hj,hj'⟩ := hv i
    exact ⟨j,by omega,hj'⟩)
  have h₀ := hy' 0 (by cases b <;> decide)
  have h₁ := hy' 1 (by cases b <;> decide)
  have hk := hy' (firstDir b) (by cases b <;> decide)
  have h₂ := away _ (step_ne (by omega : R/2+1 < M) hv 0).2
    (firstDir b) (by cases b <;> decide)
  have hk' (w : Λ) : move b z g U (w,firstDir b) = U (w,firstDir b) := by
    cases b <;> simp [move,linkRightMul,firstDir,lastDir]
  change WilsonContactHead.raw (firstDir b) (lastDir b) y (move b z g U) =
    WilsonContactHead.raw (firstDir b) (lastDir b) y U
  rw [WilsonContactHead.raw_eq,WilsonContactHead.raw_eq]
  simp only [orientedPlaqHolonomy4D,icnrParTransSpatialPlaq,move_off hy,
    move_off h₀,move_off h₁,move_off hk,move_off h₂,hk']

/-- A line transverse to both other positive directions in the
electric and magnetic faces. Sites are spaced by three. -/
theorem line_sites (b : Bool) (x : Λ) {R : ℕ} (hm : R / 2 + 2 < M) :
    ∃ S : Finset Λ, S.card = R/16+1 ∧
      (∀ z ∈ S, z ∈ coreBoxAt M R x ∧ ∀ i, i ≠ lastDir b → z i = x i) ∧
      (∀ z ∈ S, ∀ y ∈ S, z ≠ y → 2 < torusInfDist M z y) := by
  let F := fun n : ℕ ↦ fun i : Fin 4 ↦
    ((if i = lastDir b then 3*n else 0 : ℕ) : ZMod (cube4 M i)) + x i
  let I := Finset.range (R/16+1)
  have h (j k : ℕ) (_hj : j ∈ I) (hk : k ∈ I) (hs : j < k) :
      2 < torusInfDist M (F j) (F k) := by
    have ht := Finset.mem_range.mp hk
    have he : F k (lastDir b) = F j (lastDir b) + ((3*(k-j) : ℕ) : ZMod (cube4 M (lastDir b))) := by
      simp only [F,ite_true]
      have he' : 3*k = 3*j + 3*(k-j) := by omega
      rw [he',Nat.cast_add]
      abel
    have hg := Finset.le_sup
      (f := fun i ↦ torusCoordDist M (F j i) (F k i)) (Finset.mem_univ (lastDir b))
    rw [he] at hg
    have hc : torusCoordDist M (F j (lastDir b))
        (F j (lastDir b) + ((3*(k-j) : ℕ) : ZMod (cube4 M (lastDir b)))) = 3*(k-j) :=
      coord_add _ (by omega : 2*(3*(k-j)) < M)
    rw [hc] at hg
    exact lt_of_lt_of_le (by omega : 2 < 3*(k-j)) hg
  have ne (j k : ℕ) (hj : j ∈ I) (hk : k ∈ I) (hs : j ≠ k) :
      2 < torusInfDist M (F j) (F k) := by
    rcases lt_or_gt_of_ne hs with ht|ht
    · exact h j k hj hk ht
    rw [torusInfDist_symm]
    exact h k j hk hj ht
  refine ⟨I.image F,?_,?_,?_⟩
  · unfold I
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro j hj k hk he
    by_contra hn
    have h' := ne j k hj hk hn
    rw [he,torusInfDist_self] at h'
    omega
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨?_,fun i hi ↦ by simp [F,hi]⟩
    have ht := Finset.mem_range.mp hj
    let a : Fin 4 → Fin (R/2+1) := fun i ↦ ⟨if i = lastDir b then 3*j else 0,
      by split <;> omega⟩
    exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,rfl⟩
  intro z hz y hy hn
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
  exact ne j k hj hk fun hh ↦ hn (congrArg F hh)

theorem along_line (β : ℝ) {R : ℕ} (hm : R / 2 + 2 < M) (c : Bool → ℝ) (b σ : Bool)
    (x z : Λ) (hz : z ∈ coreBoxAt M R x)
    (hd : ∀ i, i ≠ lastDir b → z i = x i) {u v : L → Option G} (hp : buffered (fun l ↦ l.1 = z) u v)
    (U : Ω) (g : G × G) :
    let Y := origin β R c b σ x u v
    let a := coeff R c b σ
    Y (move b z g U) - Y U =
      a * (electricMagnetic b z (move b z g U) - electricMagnetic b z U) := by
  intro Y a
  let V := move b z g U
  have he : ∀ p, edgeTerm u v V p = edgeTerm u v U p := by
    intro p
    unfold edgeTerm
    by_cases hg : ∃ e ∈ plaqBoundary p, e.1 = z
    · have hh (W : Ω) : plaquetteHolonomy4D (fill v W) p = plaquetteHolonomy4D (fill u W) p :=
        face_local _ _ _ fun l hl ↦ by simp only [fill, hp p hg l hl]
      rw [hh,hh,sub_self,sub_self]
    have hh (w : L → Option G) :
        plaquetteHolonomy4D (fill w V) p = plaquetteHolonomy4D (fill w U) p := by
      refine face_local _ _ _ fun l hl ↦ ?_
      have hn : l.1 ≠ z := fun h₁ ↦ hg ⟨l,hl,h₁⟩
      have ht : V l = U l := move_off hn b g U l.2
      simp only [fill,ht]
    rw [hh u,hh v]
  change Y V - Y U = _
  unfold Y origin
  rw [face_sum,face_sum,Finset.sum_congr rfl (fun p _ ↦ he p),add_sub_add_right_eq_sub]
  simp only [source,Fintype.sum_unique,← mul_sub,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single z]
  · simp only [centeredHead,sub_sub_sub_cancel_right]
    rfl
  · intro y hy hn
    simp only [centeredHead, V,line_changes hm b hd hy hn,sub_self]
  exact fun h ↦ False.elim (h hz)

theorem exact_change (β : ℝ) {R : ℕ} (hm : R / 2 + 2 < M) (c : Bool → ℝ) (b σ : Bool)
    (x : Λ) {u v : L → Option G} (hp : buffered (fun l ↦ l.1 = x) u v)
    (U : Ω) (g : G × G) :
    let Y := origin β R c b σ x u v
    let a := coeff R c b σ
    Y (move b x g U) - Y U =
      a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U) := by
  exact along_line β hm c b σ x x (core_origin R x) (fun _ _ ↦ rfl) hp U g

theorem star_loss (hm : 2 ≤ M) (e : L) (U : Ω) (g : G) :
    Klitys.plaqSum χ U ≤ Klitys.plaqSum χ (linkRightMul e g U) + 24 := by
  obtain ⟨r,v,hr,h₆,_,he⟩ := star_value hm e U
  have hh := plaqSum_update_eq χ U e (U e)
  rw [Function.update_eq_self] at hh
  have hb (z : G) : |stapleEnergy χ U e z| ≤ 12 := by
    rw [he,abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul h₆ (su2_abs_charPlaq_le_two _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  unfold linkRightMul
  rw [hh,plaqSum_update_eq]
  linarith only [(abs_le.mp (hb (U e))).2,(abs_le.mp (hb (U e * g))).1]

theorem move_loss (hm : 2 ≤ M) (b : Bool) (x : Λ) (U : Ω) (g : G × G) :
    Klitys.plaqSum χ U ≤ Klitys.plaqSum χ (move b x g U) + 48 := by
  unfold move
  linarith only [star_loss hm (x,0) U g.1,
    star_loss hm (x,lastDir b) (linkRightMul (x,0) g.1 U) g.2]

/-- Full normalized comparison. The cost per moved link is 24 beta
and the cover is applied before integration. -/
theorem pay_pair {β : ℝ} (hb : 0 ≤ β) (hm : 2 < M) (b : Bool) (x : Λ)
    {h : L → Option G} (hf : ∀ i, h (x, i) = none)
    {Y : Ω → ℝ} (hc : Continuous Y) (a : ℝ)
    (hy : ∀ U g, Y (move b x g U) - Y U =
      a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U))
    {T : Finset (G × G)} (hn : T.Nonempty)
    (ht : ∀ (z : V₅) (w : ℝ), ∃ g ∈ T, 6 * |w| ≤ w * kick z g) :
    let S := fun U ↦ Y U - a * electricMagnetic b x U + (6 * |a| - 48 * β - Real.log T.card)
    parent β h (PinnedHeadTest4D.tilt S 1) ≤ parent β h (PinnedHeadTest4D.tilt Y 1) := by
  intro S
  let Z := fun U ↦ Wgt β (fill h U) * Real.exp (Y (fill h U))
  have cz : Continuous Z := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (Real.continuous_exp.comp hc)).comp (pin_field h)
  have pos (g : G × G) (U : Ω) : 0 ≤ Z (move b x g U) :=
    mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le
  have ht' : (0:ℝ) < T.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have hh (U : Ω) :
      Wgt β (fill h U) * Real.exp (S (fill h U)) ≤
        (T.card : ℝ)⁻¹ * ∑ g ∈ T, Z (move b x g U) := by
    obtain ⟨g,hg,hg'⟩ := ht (factors b x (fill h U)) a
    rw [← at_origin hm] at hg'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ Z (move b x j U)) (fun j _ ↦ pos j U) hg)
      (inv_nonneg.mpr ht'.le))
    unfold Z S
    rw [move_fill b x g U hf,
      Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
      ← Real.exp_add,← Real.exp_add, show (T.card:ℝ)⁻¹ = Real.exp (-Real.log T.card)
        by rw [Real.exp_neg,Real.exp_log ht'],← Real.exp_add,Real.exp_le_exp]
    linarith only [hg',hy (fill h U) g,
      mul_le_mul_of_nonneg_left (move_loss (by omega) b x (fill h U) g) hb]
  have hs : Continuous S := (hc.sub (continuous_const.mul (head_cont b x))).add continuous_const
  have it (g : G × G) (_ : g ∈ T) :
      Integrable (fun U ↦ Z (move b x g U)) π₀ := integrable_cont (cz.comp (move_cont b x g))
  have he (g : G × G) : (∫ U, Z (move b x g U) ∂π₀) = ∫ U, Z U ∂π₀ := by
    have hp := move_preserves b x g
    conv_rhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      cz.measurable.aestronglyMeasurable]
  simp only [parent_form,PinnedHeadTest4D.tilt,one_mul]
  refine (integral_mono (parent_integrable β h (Real.continuous_exp.comp hs))
    ((integrable_finsetSum T it).const_mul _) hh).trans_eq ?_
  erw [integral_const_mul,integral_finsetSum _ it]
  simp only [he,Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ ht'.ne']
  rfl

theorem gain {β : ℝ} (hb : 0 ≤ β) (hm : 2 < M) (b : Bool) (x : Λ)
    {h : L → Option G} (hf : ∀ i, h (x, i) = none)
    {Y : Ω → ℝ} (hc : Continuous Y) (a : ℝ)
    (hy : ∀ U g, Y (move b x g U) - Y U =
      a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U))
    {T : Finset (G × G)} (hn : T.Nonempty)
    (ht : ∀ (z : V₅) (w : ℝ), ∃ g ∈ T, 6 * |w| ≤ w * kick z g)
    (hsmall : |held β h (electricMagnetic b x)| ≤ 2) :
    4 * |a| - 48 * β - Real.log T.card ≤ ∫ t in (0 : ℝ)..1, remaining β t Y h := by
  let B := 6 * |a| - 48 * β - Real.log T.card
  let S := fun U ↦ Y U - a * electricMagnetic b x U + B
  have hs : Continuous S := (hc.sub (continuous_const.mul (head_cont b x))).add continuous_const
  have hp : held β h S ≤ average β 1 Y h Y :=
    tilt_mean_ge β h hc hs (pay_pair hb hm b x hf hc a hy hn ht)
  have he : held β h S = held β h Y - a * held β h (electricMagnetic b x) + B := by
    have eq : S = fun U ↦ 1 * (1 * Y U + -a * electricMagnetic b x U) + B * 1 := by
      funext U
      unfold S
      ring
    rw [held_eq,held_eq,held_eq,eq,
      parent_linear β h (f := fun U ↦ 1*Y U + -a*electricMagnetic b x U) (g := fun _ ↦ 1)
        ((continuous_const.mul hc).add (continuous_const.mul
        (head_cont b x))) continuous_const, parent_linear β h hc (head_cont b x)]
    have hn' := (parent_one β h).ne'
    field_simp ; ring
  have hz : average β 0 Y h Y = held β h Y := by
    unfold held average
    have h : PinnedHeadTest4D.tilt Y 0 = PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) 0 := by
      funext U; simp [PinnedHeadTest4D.tilt]
    rw [h]
  have hj := (remaining_cont β hc h).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β h hc t) hj,hz]
  have hh : a * held β h (electricMagnetic b x) ≤ |a| * 2 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsmall (abs_nonneg a))
  unfold B at he
  linarith only [he,hp,hh]

theorem patch_eq (β : ℝ) (h : L → Option G) (b : Bool) (x : Λ) :
    held β h (electricMagnetic b x) =
    patchMean (fun l ↦ h l = none) β (fill h 1) (electricMagnetic b x) := by
  have hw := continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β
    (N := cube4 M)
  rw [held_eq,parent_form,parent_form]
  simp only [mul_one]
  erw [trim_pins h _ (hw.mul (head_cont b x)).measurable (fun l ↦ h l = none) (fun _ ↦ Iff.rfl),
      trim_pins h _ hw.measurable (fun l ↦ h l = none) (fun _ ↦ Iff.rfl)]
  rfl

/-- Both ordinary means are bounded by two, including on an arbitrary
assignment off one fixed window. Nothing is asserted for a tilted mean. -/
theorem ordinary_corner :
    ∃ (d : ℕ) (β₀ : ℝ), 0 < β₀ ∧ ∀ (m : ℕ) [NeZero m], 2*d < m →
      ∀ β, β₀ ≤ β → ∀ (h : Link4D (cube4 m) → Option G) (x : Site4D (cube4 m)),
      (∀ l, torusInfDist m x l.1 ≤ d → h l = none) →
      ∀ b, |held β h (electricMagnetic b x)| ≤ 2 := by
  obtain ⟨r,C,hC,ht⟩ := held_heads (by norm_num : (0:ℝ) < 1/16)
  refine ⟨r+1,3072*C,by positivity,?_⟩
  intro m _ hm β hb h x hf b
  let k := firstDir b
  let l := lastDir b
  have hk : k < l := by cases b <;> decide
  have hp := ht m (fun l ↦ h l = none) (fill h 1) β x k l
    ((by positivity : 0 ≤ 3072*C).trans hb) (by omega) hk
    (fun e he ↦ hf e ((ball_distance he).trans (Nat.le_succ _)))
    (fun e he ↦ hf e ((torusInfDist_triangle x (shiftSite4D x 0) e.1).trans
      (by have := torusInfDist_shiftSite4D_le_one x 0; have := ball_distance he; omega)))
  rw [patch_eq]
  refine hp.trans ?_
  have h : 48*C ≤ Real.exp (β * (1/16/4)) := by
    linarith only [hb, Real.add_one_le_exp (β * (1/16/4))]
  rw [Real.exp_neg]
  have h' := (div_le_iff₀ (Real.exp_pos (β * (1/16/4)))).mpr
    (show 48*C ≤ 1 * Real.exp (β * (1/16/4)) by linarith)
  rw [div_eq_mul_inv] at h'
  linarith only [h']

/-- Any boundary pair, no optimizing assumption. The same bound holds
on every additional record which misses the corner window. -/
theorem at_all_records :
    ∃ (d : ℕ) (β₀ B : ℝ), 0 < β₀ ∧
    ∀ (m : ℕ) [NeZero m], 2*d < m → ∀ (β : ℝ), β₀ ≤ β →
    ∀ (R : ℕ), 16 ≤ R → R/2 + 2 < m →
    ∀ (c : Bool → ℝ) (b σ : Bool) (x : Site4D (cube4 m))
      (u v h : Link4D (cube4 m) → Option G),
      throughRadius x (4*R/5) u → throughRadius x (4*R/5) v →
      (∀ l, torusInfDist m x l.1 ≤ d → h l = none) →
      let Y := origin β R c b σ x u v
      4 * |coeff R c b σ| - 48*β - B ≤
        ∫ s in (0:ℝ)..1, remaining β (1-s) Y h := by
  obtain ⟨d,β₀,hβ₀,ho⟩ := ordinary_corner
  obtain ⟨T,hn,ht⟩ := finite_turns
  refine ⟨d,β₀,Real.log T.card,hβ₀,?_⟩
  intro m _ hm β hb R hr hR c b σ x u v h hu hv hf Y
  have hp : buffered (fun l ↦ l.1 = x) u v := by
    rintro p ⟨l,hl,he⟩ k hk
    have hd := face_dist p hl hk
    rw [he] at hd
    rw [(hu k).mpr (by omega),(hv k).mpr (by omega)]
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hx : ∀ i, h (x,i) = none :=
    fun i ↦ hf (x,i) (by simp [torusInfDist_self])
  rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ remaining β t Y h),
    sub_self,sub_zero]
  exact gain (hβ₀.le.trans hb) (by omega) b x hx hc (coeff R c b σ)
    (exact_change β hR c b σ x hp) hn ht (ho m hm β hb h x hf b)

/-- Linear growth of the coefficient dominates every affine cost in
the coupling for a bounded-above higher-loop remainder. -/
theorem eventually_large {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    (H : ℝ) {a : ℝ} (hp : 0 < a) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    H + 48 * β < a * R := by
  let c := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  have hc : 0 < c := (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  let D := δ * M₁ / (16*ℓ)
  have hD : 0 < D := div_pos (mul_pos hδ (Nat.cast_pos.mpr (NeZero.pos M₁))) (by positivity)
  let F := H + 48 * (b₀ + c * (51/121) * (b₀/c) + A) + a
  let B := 48 * (c * Real.log 2 + c * (51/121) * Real.log 2)
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have ht : Tendsto (fun m : ℕ ↦ (F + B * (m:ℝ))/2^m) atTop (𝓝 0) := by
    simpa only [pow_zero,pow_one,mul_zero,zero_add,← mul_div_assoc,mul_one,add_div]
      using (h₀.const_mul F).add (h₁.const_mul B)
  filter_upwards [ha,ht.eventually (gt_mem_nhds (mul_pos hp hD))] with m hm hl
  intro R β
  have hR : D * 2^m < (R:ℝ) + 1 := by
    have h : D * 2^m = δ/(16*twoLoopSpacing ℓ M₁ m) := by
      unfold D twoLoopSpacing dyadicConfBase
      push_cast
      field_simp
    rw [h]
    exact Nat.lt_floor_add_one _
  have hg : 2 ≤ b₀/c + (m:ℝ) * Real.log 2 :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G su2IsCompactConnectedSimpleLieGroup hb hd).1 m
  have hf : F + B * m < a * D * 2^m := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp hl
  have hv := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by linarith only [hg] : 0 < b₀/c + (m:ℝ) * Real.log 2))
    (by positivity : 0 ≤ c * (51/121))
  change H + 48 * (b₀ + (m:ℝ) * (c * Real.log 2) +
    c * (51 / 121:ℝ) * Real.log (b₀/c + (m:ℝ) * Real.log 2) + db m) < _
  unfold F B at hf
  linarith only [hv,hf,hm,hc,mul_lt_mul_of_pos_left hR hp]

theorem size_coeff {c : Bool → ℝ} (h : ∀ b, 0 < c b) (R : ℕ) (b σ : Bool) :
    4 * |coeff R c b σ| = (128/c b) * R := by
  have hp := h b
  cases σ <;> simp [coeff,amplitude,abs_div,abs_mul,abs_of_pos hp] <;> ring

/-- The same exterior quantifier as for the five clean integrals.
Every extra pin outside the window is allowed. This includes every
prefix of every one of those passes. No observation in the core is used. -/
theorem fails_uniform_variance {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {c : Bool → ℝ} (hc : ∀ b, 0 < c b) (H : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    ∀ (b σ : Bool) (x : Site4D (cube4 M₂))
      (u v h : Link4D (cube4 M₂) → Option G),
      throughRadius x (4*R/5) u → throughRadius x (4*R/5) v →
      (∀ l, torusInfDist M₂ x l.1 ≤ R/2 → h l = none) →
      let Y := origin β R c b σ x u v
      H < ∫ s in (0:ℝ)..1, remaining β (1-s) Y h := by
  obtain ⟨d,β₀,B,_,h⟩ := at_all_records
  have ht := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  let K' := fun m ↦ K m - 3
  have hk' : Tendsto K' atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hK.eventually (eventually_ge_atTop (n + 3))] with m hm
    unfold K'
    omega
  have hg (b : Bool) := eventually_large (M₁ := M₁) hℓ hδ hb hd ha (H+B)
    (show 0 < 128 / c b from div_pos (by norm_num) (hc b))
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hk',
    hK.eventually (eventually_ge_atTop 3), eventually_ge_atTop (32 + 2*d),
    ht.eventually (eventually_ge_atTop β₀),hg false,hg true] with m hh h₃ h₀ hβ hf ht'
  intro R β M₂ b σ x u v recd hu hv hx Y
  have hr : m + R/2 ≤ R+2 := hh.2.1
  have hi : R/2 < twoLoopTorusSide M₁ K' m := hh.2.2.1
  have he : M₂ = 8 * twoLoopTorusSide M₁ K' m := by
    change twoLoopTorusSide M₁ K m = _
    unfold twoLoopTorusSide
    rw [show K m = K' m + 3 from (Nat.sub_add_cancel h₃).symm,pow_add]
    ring
  refine lt_of_lt_of_le ?_ (h M₂ (by omega) β hβ R (by omega) (by omega)
    c b σ x u v recd hu hv (fun l hl ↦ hx l (by omega)))
  rw [size_coeff hc]
  have hh' : H+B + 48*β < (128/c b) * R := by cases b <;> assumption
  linarith only [hh']

open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (spin spin_unit spin_pair spin_onto spin_shift V normal close_edge)
open Aperanton.SignedWilsonResponsesAfterParallelColumnCuts4D (electric_bound)
local notation "dotR" => inner ℝ

/-- A spherical cap detects every nonzero real linear form. -/
theorem cap_linear {w x : V} (hn : w ≠ 0) (hx : ‖x‖ = 1) (b : ℝ) :
    ∃ y : V, ‖y‖ = 1 ∧ ‖y-x‖ ≤ 1/400 ∧ dotR w y ≠ b := by
  by_cases h : dotR w x = b
  · let c : ℝ := 999999/1000001
    let s : ℝ := 2000/1000001
    have step (u : V) (hu : ‖u‖ = 1) (ho : dotR x u = 0) :
        ‖c • x + s • u‖ = 1 ∧ ‖c • x + s • u - x‖ ≤ 1/400 := by
      have hc : 0 ≤ c := by unfold c; norm_num
      have hs : 0 ≤ s := by unfold s; norm_num
      have h₁ : ‖c • x + s • u‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg hc,
          Real.norm_of_nonneg hs,real_inner_smul_left,real_inner_smul_right,hx,hu,ho]
        norm_num [c,s]
      refine ⟨h₁,?_⟩
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/400)).mp
      rw [norm_sub_sq_real,h₁,hx,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,hx,real_inner_comm x u,ho]
      norm_num [c,s]
    by_cases hb : b = 0
    · rw [hb] at h ⊢
      let u := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := by simp [u,norm_smul,hn]
      have ho : dotR x u = 0 := by
        unfold u
        rw [real_inner_smul_right,real_inner_comm w x,h,mul_zero]
      refine ⟨_, (step u hu ho).1,(step u hu ho).2,?_⟩
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h,mul_zero,zero_add]
      unfold u
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      have hw := norm_pos_iff.mpr hn
      unfold s
      exact ne_of_gt (by positivity)
    obtain ⟨u,hu,hx',hw,_⟩ := normal x w 0
    refine ⟨_,(step u hu hx').1,(step u hu hx').2,?_⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h,hw,mul_zero,add_zero]
    intro hh
    exact (show c ≠ 1 by norm_num [c]) (mul_right_cancel₀ hb (hh.trans (one_mul b).symm))
  exact ⟨x,hx,by simp,h⟩

theorem read_form (A B : G) :
    curvBilinear χ A B = 2 * dotR (spin A - spin A⁻¹) (spin B) := by
  have h₁ := spin_pair A B
  have h₂ := spin_pair A⁻¹ B
  rw [inv_inv] at h₂
  unfold SU2StapledNormalizer4D.chi at h₁ h₂
  rw [curvBilinear,inner_sub_left]
  linarith

theorem read_sym (A B : G) : curvBilinear χ A B = curvBilinear χ B A := by
  have h₀ := charPlaq_inv G su2FundRep (A⁻¹ * B)
  have h₁ := charPlaq_conj G su2FundRep B (A * B)
  rw [mul_inv_rev,inv_inv] at h₀
  rw [show B * (A * B) * B⁻¹ = B * A by group] at h₁
  rw [curvBilinear,curvBilinear,← h₀,h₁]

theorem cap_test {A : G} (hw : spin A - spin A⁻¹ ≠ 0) (B : G) (b : ℝ) :
    ∃ y : G, ‖spin y - spin B‖ ≤ 1/400 ∧ curvBilinear χ A y ≠ b := by
  obtain ⟨v,hv,hl,hn⟩ := cap_linear hw (spin_unit B) (b/2)
  obtain ⟨y,rfl⟩ := spin_onto v hv
  refine ⟨y,hl,?_⟩
  rw [read_form]
  exact fun h ↦ hn (by linarith)

theorem spin_metric (p q : G) : ‖spin q - spin p‖^2 = 2 - χ (p⁻¹*q) := by
  have ht := spin_pair p q
  unfold SU2StapledNormalizer4D.chi at ht
  rw [norm_sub_rev,norm_sub_sq_real,spin_unit,spin_unit]
  linarith

def tiny (g : G × G) : Prop :=
  ‖spin g.1 - spin 1‖ ≤ 1/400 ∧ ‖spin g.2 - spin 1‖ ≤ 1/400

/-- Both moves are multiplication on the right in the original link frame. -/
theorem tiny_move (z : V₅) : ∃ g : G × G, tiny g ∧ kick z g ≠ kick z 1 := by
  obtain ⟨q,r,H,J,K⟩ := z
  have hi : spin I₁ - spin I₁⁻¹ ≠ 0 := by
    intro h
    have hg := charPlaq_negOne_mul 1
    rw [mul_one,charPlaq_one,su2NegOne_eq_su2DiagI_sq,sq] at hg
    have ht := read_form I₁ I₁
    rw [curvBilinear,inv_mul_cancel,charPlaq_one,hg,h,inner_zero_left] at ht
    norm_num at ht
  obtain ⟨A,ha,ha'⟩ := cap_test hi (q*H) 0
  have hw : spin A - spin A⁻¹ ≠ 0 := by
    intro hn
    apply ha'
    rw [read_sym,read_form,hn,inner_zero_left,mul_zero]
  let c := curvBilinear χ A (H⁻¹*J*H)
  obtain ⟨B,hb,hb'⟩ := cap_test hw (K*r⁻¹) (c - effect q r H J K / 2)
  let g := q⁻¹ * (A * H⁻¹)
  let k := r⁻¹ * (B⁻¹ * K)
  have h₁ : ‖spin g - spin 1‖ = ‖spin A - spin (q*H)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [spin_metric,spin_metric,inv_one,one_mul,
      ← charPlaq_conj G su2FundRep H ((q * H)⁻¹ * A),show H * ((q * H)⁻¹ * A) * H⁻¹ = g by
        unfold g; group]
  have h₂ : ‖spin k - spin 1‖ = ‖spin B - spin (K*r⁻¹)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [spin_metric,spin_metric,inv_one,one_mul,← charPlaq_inv G su2FundRep ((K*r⁻¹)⁻¹ * B),
      ← charPlaq_conj G su2FundRep r⁻¹ (((K*r⁻¹)⁻¹ * B)⁻¹),
      show r⁻¹ * ((K*r⁻¹)⁻¹ * B)⁻¹ * (r⁻¹)⁻¹ = k by unfold k; group]
  refine ⟨(g,k),⟨h₁.le.trans ha,h₂.le.trans hb⟩,?_⟩
  change effect (q*g) (r*k) H J K ≠ effect (q*1) (r*1) H J K
  rw [show q*g = A*H⁻¹ by unfold g; group,show r*k = B⁻¹*K by unfold k; group,
    mul_one,mul_one,effect_at]
  intro he
  apply hb'
  unfold c
  linarith only [he]

/-- A single strictly positive finite minimum, independent of the box,
the prescribed field, the coupling and the signed source. -/
theorem tiny_cover : ∃ (T : Finset (G × G)) (d : ℝ), 0 < d ∧ (∀ g ∈ T, tiny g) ∧
    ∀ z : V₅, ∃ g ∈ T, d ≤ |kick z g - kick z 1| := by
  classical
  choose g hg hn using tiny_move
  let D (z : V₅) := |kick z (g z) - kick z 1| / 2
  have hd (z) : 0 < D z := half_pos (abs_pos.mpr (sub_ne_zero.mpr (hn z)))
  let U (z : V₅) := {y : V₅ | D z < |kick y (g z) - kick y 1|}
  have ho (z) : IsOpen (U z) :=
    isOpen_lt continuous_const ((kick_cont (g z)).sub (kick_cont 1)).abs
  have hc : Set.univ ⊆ ⋃ z, U z := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z,half_lt_self (abs_pos.mpr (sub_ne_zero.mpr (hn z)))⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho hc
  obtain ⟨z,hz,_⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ 1))
  obtain ⟨w,hw,hl⟩ := Finset.exists_min_image T D ⟨z,hz⟩
  refine ⟨T.image g,D w,hd w,?_,?_⟩
  · intro k hk
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hk
    exact hg y
  intro y
  obtain ⟨i,hi,h'⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
  exact ⟨g i, Finset.mem_image_of_mem g hi,(hl i hi).trans
    (show D i < |kick y (g i) - kick y 1| from h').le⟩

theorem small_loss (hm : 2 ≤ M) (e : L) (U : Ω) (g : G)
    (hg : ‖spin g - spin 1‖ ≤ 1 / 400) :
    Klitys.plaqSum χ U ≤ Klitys.plaqSum χ (linkRightMul e g U) + 3/50 := by
  obtain ⟨r,v,hr,h₆,_,he⟩ := star_value hm e U
  have hh := plaqSum_update_eq χ U e (U e)
  rw [Function.update_eq_self] at hh
  have hc := close_edge v⁻¹ (U e) 1 g (by simp) hg
  rw [mul_one] at hc
  have h₁ := spin_pair v⁻¹ (U e)
  have h₂ := spin_pair v⁻¹ (U e * g)
  rw [inv_inv] at h₁ h₂
  unfold SU2StapledNormalizer4D.chi at h₁ h₂
  have hi : χ (v * U e) ≤ χ (v * (U e * g)) + 1/100 := by linarith only [hc,h₁,h₂]
  unfold linkRightMul
  rw [hh,plaqSum_update_eq,he,he]
  linarith only [mul_le_mul_of_nonneg_left hi hr,h₆]

def weight (β t : ℝ) (Y : Ω → ℝ) (U : Ω) := Wgt β U * PinnedHeadTest4D.tilt Y t U

theorem weight_pos (β t : ℝ) (Y : Ω → ℝ) (U : Ω) : 0 < weight β t Y U :=
  mul_pos (wilsonBoltzmann4D_pos _ _ _) (Real.exp_pos _)

theorem short_price (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (t : ℝ)
    (b : Bool) (x : Λ) (Y : Ω → ℝ) (a : ℝ)
    (hy : ∀ U g, Y (move b x g U) - Y U =
      a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U))
    (U : Ω) {g : G × G} (hg : tiny g) :
    weight β t Y U ≤ Real.exp (3/25*β + 32*|t*a|) * weight β t Y (move b x g U) := by
  have hs : Klitys.plaqSum χ U ≤ Klitys.plaqSum χ (move b x g U) + 3/25 := by
    unfold move
    linarith only [small_loss hm (x,0) U g.1 hg.1,
      small_loss hm (x,lastDir b) (linkRightMul (x,0) g.1 U) g.2 hg.2]
  have ht : |t * (Y (move b x g U) - Y U)| ≤ |t*a| * 32 := by
    rw [hy,← mul_assoc,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (electric_bound b x _) (electric_bound b x _)).trans (by norm_num)))
      (abs_nonneg _)
  simp only [weight,PinnedHeadTest4D.tilt,Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_left hs hb]

theorem variation_cover :
    ∃ (T : Finset (G × G)) (d : ℝ), 0 < d ∧ T.Nonempty ∧ (∀ g ∈ T, tiny g) ∧
    ∀ (m : ℕ) [NeZero m], 2 < m →
    ∀ (b : Bool) (x : Site4D (cube4 m)) (Y : (Link4D (cube4 m) → G) → ℝ) (a : ℝ),
      (∀ U g, Y (move b x g U) - Y U =
        a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U)) →
    ∀ U s, ∃ g ∈ T, d * a^2 ≤ (Y (move b x g U) - s)^2 := by
  classical
  obtain ⟨T,d,hd,hT,ht⟩ := tiny_cover
  refine ⟨insert 1 T,(d/2)^2,by positivity,Finset.insert_nonempty _ _,?_,?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|h
    · simp [tiny]
    exact hT _ h
  intro m _ hm b x Y a hy U s
  obtain ⟨g,hg,h⟩ := ht (factors b x U)
  have hr : move b x 1 U = U := by
    simp [move, SU2HaarLieIBPCasimirAndWittenStein4D.linkRightMul_one]
  rw [← at_origin hm,← at_origin hm,hr] at h
  have hl : |a| * d ≤ |Y (move b x g U) - Y U| := by
    rw [hy,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg a)
  have ha : |a| * d ≤ |Y (move b x g U) - s| + |Y U - s| := by
    refine hl.trans ?_
    rw [← sub_sub_sub_cancel_right (Y (move b x g U)) (Y U) s]
    exact abs_sub _ _
  obtain ⟨k,hk,h₀⟩ : ∃ k ∈ insert (1 : G × G) T, |a| * (d/2) ≤ |Y (move b x k U)-s| := by
    by_cases he : |a| * (d/2) ≤ |Y U-s|
    · exact ⟨1,Finset.mem_insert_self _ _,by rw [hr]; exact he⟩
    exact ⟨g,Finset.mem_insert_of_mem hg,by linarith only [ha,he]⟩
  refine ⟨k,hk,?_⟩
  have hw := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [mul_pow,sq_abs,sq_abs,mul_comm] at hw
  exact hw

theorem responsive_floor :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) [NeZero m], 2 < m →
      ∀ β : ℝ, 0 ≤ β → ∀ (t : ℝ) (b : Bool) (x : Site4D (cube4 m))
        (Y : (Link4D (cube4 m) → G) → ℝ) (a : ℝ), Continuous Y →
        (∀ U g, Y (move b x g U) - Y U =
          a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U)) →
      ∀ F : (Link4D (cube4 m) → G) → ℝ, Continuous F →
      (∀ U g, F (move b x g U) - F U =
        a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U)) →
      ∀ h, (∀ i, h (x,i) = none) →
        d * a^2 * Real.exp (-(3/25*β + 32*|t*a|)) ≤ average β t Y h (fun U ↦ (F U)^2) := by
  obtain ⟨T,d,hd,hn,hT,ht⟩ := variation_cover
  have hN : (0:ℝ) < T.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  refine ⟨d / T.card,by positivity,?_⟩
  intro m _ hm β hb t b x Y a hc hy F cF hF h hf
  let w := fun U ↦ weight β t Y (fill h U)
  let f := fun U ↦ w U * (F (fill h U))^2
  let K := Real.exp (3/25*β+32*|t*a|)
  have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field h)
  have cf : Continuous f := cw.mul ((cF.comp (pin_field h)).pow 2)
  let μ := linkHaar4D G (cube4 m)
  have hz : 0 < ∫ U, w U ∂μ := denominator_pos β t hc h
  have pos (U) : 0 < w U := weight_pos _ _ _ _
  have hk : 0 < K := Real.exp_pos _
  have hq (U) : (d*a^2) * w U ≤ K * ∑ g ∈ T, f (move b x g U) := by
    obtain ⟨g,hg,hl⟩ := ht m hm b x F a hF (fill h U) 0
    rw [sub_zero] at hl
    have hw : w U ≤ K * w (move b x g U) := by
      unfold w
      rw [move_fill b x g U hf]
      exact short_price (by omega) hb t b x Y a hy _ (hT g hg)
    refine (mul_le_mul hl hw (pos U).le (sq_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ f (move b x j U))
        (fun j _ ↦ mul_nonneg (pos _).le (sq_nonneg _)) hg) hk.le)
    unfold f
    rw [move_fill b x g U hf]
    exact le_of_eq (by ring)
  have it (g : G × G) (_ : g ∈ T) :
      Integrable (fun U ↦ f (move b x g U)) μ := integrable_cont (cf.comp (move_cont b x g))
  have he (g : G × G) : (∫ U, f (move b x g U) ∂μ) = ∫ U, f U ∂μ := by
    have hp := move_preserves b x g
    unfold μ
    conv_rhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      cf.measurable.aestronglyMeasurable]
  have hw := integral_mono (μ := μ) ((integrable_cont cw).const_mul (d*a^2))
    ((integrable_finsetSum T it).const_mul K) hq
  erw [integral_const_mul,integral_const_mul,integral_finsetSum _ it] at hw
  simp only [he,Finset.sum_const,nsmul_eq_mul] at hw
  have hp : average β t Y h (fun U ↦ (F U)^2) = (∫ U, f U ∂μ) / (∫ U, w U ∂μ) := by
    unfold average meanAt parent
    apply congrArg (· / (∫ U, w U ∂μ))
    refine integral_congr_ae (.of_forall fun U ↦ ?_)
    simp only [f,w,weight,mul_assoc]
    rfl
  rw [hp,Real.exp_neg]
  change d / T.card * a^2 * K⁻¹ ≤ _
  rw [le_div_iff₀ hz]
  field_simp
  linarith only [hw]

theorem center_redraw (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (V : Ω) :
    let h := fasten T u V
    wallSignal β t Y u T V = average β t Y h Y - average β t Y u Y := by
  intro h
  let X := fun U ↦ Y U - average β t Y u Y
  have hw := split_average β t hc h (average β t Y u Y) MeasurableSet.univ
  rw [Set.indicator_univ,Set.compl_univ] at hw
  have h₀ : average β t Y h ((∅ : Set Ω).indicator X) = 0 :=
    mean_on_fiber β t hc _ _ _ (by simp)
  change average β t Y h X = _
  exact (add_zero _).symm.trans (by rw [← h₀]; exact hw)

/-- The wall and the still hidden part use the same normalized tilt.
The outer integral samples the wall, including any original pins. -/
theorem exact_split (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    remaining β t Y u - average β t Y u (fun U ↦ remaining β t Y (fasten T u U)) =
      wallEnergy β t Y u T := by
  let X := fun U ↦ (Y U - average β t Y u Y)^2
  have hx : Continuous X := (hc.sub continuous_const).pow 2
  let F := redraw β t Y T u X
  have hF : Continuous F := redraw_cont β t hc hx T u
  let Z := fun U ↦ (wallSignal β t Y u T U)^2
  have hz : Continuous Z := (wallSignal_cont β t hc u T).pow 2
  have hm : remaining β t Y u = average β t Y u F := by
    have ht := redraw_mask β t hc hx T u u (fun _ _ ↦ rfl) MeasurableSet.univ
      (fun _ _ _ ↦ Iff.rfl)
    rw [Set.indicator_univ,Set.indicator_univ] at ht
    refine Eq.trans ?_ ht
    unfold X
    rw [residual_square β t hc,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  have he : (fun U ↦ remaining β t Y (fasten T u U)) = fun U ↦ F U - Z U := by
    funext U
    change _ = average β t Y (fasten T u U) X - (wallSignal β t Y u T U)^2
    unfold X
    rw [center_redraw β t hc,residual_square β t hc,add_sub_cancel_right]
  rw [hm,he]
  let w := PinnedHeadTest4D.tilt Y t
  have cw := tilt_cont t hc
  have e : parent β u (fun U ↦ w U * (F U - Z U)) =
      parent β u (fun U ↦ w U * F U) - parent β u (fun U ↦ w U * Z U) := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg,mul_add,mul_neg] using
      parent_linear β u (f := fun U ↦ w U * F U) (g := fun U ↦ w U * Z U)
        (cw.mul hF) (cw.mul hz) 1 (-1)
  change parent β u (fun U ↦ w U * F U) / parent β u w -
    parent β u (fun U ↦ w U * (F U - Z U)) / parent β u w =
    parent β u (fun U ↦ w U * Z U) / parent β u w
  rw [e,sub_div,sub_sub_cancel]

/-- Constant floors can be integrated against the changing wall law. -/
theorem subtract (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (p : ℝ)
    (hf : ∀ V, p ≤ remaining β t Y (fasten T u V)) :
    wallEnergy β t Y u T + p ≤ remaining β t Y u := by
  let f := fun U ↦ remaining β t Y (fasten T u U)
  have hc' : Continuous f :=
    (redraw_cont β t hc (hc.pow 2) T u).sub ((redraw_cont β t hc hc T u).pow 2)
  rw [← exact_split β t hc]
  suffices p ≤ average β t Y u f by
    change _ - average β t Y u f + p ≤ _
    linarith only [this]
  have hp := denominator_pos β t hc u
  have cw := tilt_cont t hc
  unfold average meanAt
  rw [le_div_iff₀ hp]
  let w := PinnedHeadTest4D.tilt Y t
  have h : parent β u (fun U ↦ p * w U + 0 * w U) ≤ parent β u (fun U ↦ w U * f U) := by
    refine parent_mono β u ((continuous_const.mul cw).add (continuous_const.mul cw))
      (cw.mul hc') fun U ↦ ?_
    rw [zero_mul,add_zero,mul_comm p]
    exact mul_le_mul_of_nonneg_left (hf (fill u U)) (Real.exp_pos _).le
  rw [parent_linear β u cw cw,zero_mul,add_zero] at h
  exact h

/-- With the entire radius-two neighborhood fixed, the local term
is an exact shift of the normalized inner prediction. The law of the
remaining links in the fiber has the local term removed. -/
theorem signal_turn (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (A : Finset L) (b : Bool) (x : Λ) (a : ℝ)
    (hA : ∀ l : L, torusInfDist M x l.1 ≤ 2 → l ∈ A)
    (hy : ∀ U g, Y (move b x g U) - Y U =
        a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U))
    (U : Ω) (g : G × G) :
    wallSignal β t Y u A (move b x g U) - wallSignal β t Y u A U =
      a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U) := by
  let Z := fun W ↦ Y W - a * electricMagnetic b x W
  have hz : Continuous Z := hc.sub (continuous_const.mul (head_cont _ _))
  have shift (V : Ω) : HeldOriginWilson4D.shiftOn (fasten A u V) Y Z
      (a * electricMagnetic b x V) := by
    intro W
    have he : electricMagnetic b x (fill (fasten A u V) W) = electricMagnetic b x V := by
      have hh := head_local β b x (U := fill (fasten A u V) W) (V := V)
        (fun y j hj ↦ by simp [fill,fasten,hA (y,j) hj])
      unfold centeredHead at hh
      exact sub_left_inj.mp hh
    unfold Z
    rw [he,sub_add_cancel]
  let J : Finset L := {(x,0), (x,lastDir b)}
  have hJ (l : L) (hl : l ∈ J) : l.1 = x := by
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl <;> rfl
  have hs : screened J A := by
    refine ⟨fun l hl ↦ hA l (by rw [hJ l hl,torusInfDist_self]; decide),?_⟩
    rintro p ⟨l,hl,hj⟩ k hk
    exact hA _ (by rw [← hJ l hj]; exact (face_dist p hl hk).trans (by decide))
  have away (V : Ω) (k : G × G) (e : L) (he : e ∉ J) : move b x k V e = V e := by
    simp only [J,Finset.mem_insert,Finset.mem_singleton,not_or] at he
    simp [move,linkRightMul,he.1,he.2]
  have hide (V W : Ω) (h : ∀ l ∉ J, V l = W l) : Z V = Z W := by
    let k := ((W (x,0))⁻¹ * V (x,0),(W (x,lastDir b))⁻¹ * V (x,lastDir b))
    have hm : move b x k W = V := by
      funext l
      by_cases hl : l ∈ J
      · simp only [J,Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl|rfl <;> cases b <;> simp [k,move,linkRightMul,lastDir]
      exact (away W k l hl).trans (h l hl).symm
    have ht := hy W k
    rw [hm] at ht
    unfold Z
    linarith only [ht]
  have h₀ : average β t Z (fasten A u (move b x g U)) Z =
      average β t Z (fasten A u U) Z :=
    redraw_wall β t (Y := Z) (f := Z) hs u (fun V W h ↦ ⟨hide V W h,hide V W h⟩)
      _ _ (fun l _ hl ↦ away U g l hl)
  rw [center_redraw β t hc,center_redraw β t hc,(shift _).center β t hz,
    (shift U).center β t hz,h₀]
  ring

/-- Orthogonal accounting by the true conditional-mean square at
each deletion. All the remaining sites are integrated jointly. -/
theorem packed_floor :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) [NeZero m], 2 < m →
      ∀ β : ℝ, 0 ≤ β → ∀ (t : ℝ) (b : Bool)
        (Y : (Link4D (cube4 m) → G) → ℝ) (a : ℝ), Continuous Y →
      ∀ S : Finset (Site4D (cube4 m)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 < torusInfDist m x y) →
      (∀ x ∈ S, ∀ U g, Y (move b x g U) - Y U =
        a * (electricMagnetic b x (move b x g U) - electricMagnetic b x U)) →
      ∀ h, (∀ x ∈ S, ∀ i, h (x,i) = none) →
        S.card * (d * a^2 * Real.exp (-(3/25*β + 32*|t*a|))) ≤ remaining β t Y h := by
  obtain ⟨d,hd,hw⟩ := responsive_floor
  refine ⟨d,hd,?_⟩
  intro m _ hm β hb t b Y a hc S
  let c := d * a^2 * Real.exp (-(3/25*β + 32*|t*a|))
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ h _
    simpa only [Finset.card_empty,Nat.cast_zero,zero_mul] using remaining_nonneg β t hc h
  | @insert x S hx ih =>
    intro sep hy h hf
    have hx' := Finset.mem_insert_self x S
    let A := Finset.univ.filter (fun l : Link4D (cube4 m) ↦ l.1 ∉ S)
    have ha (l : Link4D (cube4 m)) (hl : torusInfDist m x l.1 ≤ 2) : l ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hn ↦ ?_⟩
      exact hl.not_gt (sep x hx' _ (Finset.mem_insert_of_mem hn)
        (fun he ↦ hx (he.symm ▸ hn)))
    have he : c ≤ wallEnergy β t Y h A :=
      hw m hm β hb t b x Y a hc (hy x hx') _ (wallSignal_cont β t hc h A)
        (signal_turn β t hc h A b x a ha (hy x hx')) _ (hf x hx')
    have hh (V) : S.card * c ≤ remaining β t Y (fasten A h V) := by
      refine ih (fun y h₁ z h₂ ↦ sep _ (Finset.mem_insert_of_mem h₁) _
        (Finset.mem_insert_of_mem h₂)) (fun y h₁ ↦ hy _ (Finset.mem_insert_of_mem h₁)) _ ?_
      intro y h₁ i
      simp [A,fasten,h₁,hf y (Finset.mem_insert_of_mem h₁) i]
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (add_le_add he le_rfl).trans (subtract β t hc h A _ hh)

/-- The moving wall can be any set of observations outside the core
box. The lower variance terms come from successive conditional squares
under the same tilt, with no independent-block hypothesis. -/
theorem fiber_curve :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) [NeZero m], 2 < m →
    ∀ β : ℝ, 0 ≤ β → ∀ t : ℝ, ∀ R : ℕ, 16 ≤ R → R/2 + 2 < m →
    ∀ (c : Bool → ℝ) (b σ : Bool) (x : Site4D (cube4 m))
      (u v : Link4D (cube4 m) → Option G),
      throughRadius x (4*R/5) u → throughRadius x (4*R/5) v →
    ∀ (T : Finset (Link4D (cube4 m))), (∀ e ∈ T, R/2 < torusInfDist m x e.1) →
      let Y := origin β R c b σ x u v
      let a := coeff R c b σ
      ∀ V, ((R/16+1 : ℕ) : ℝ) *
        (d * a^2 * Real.exp (-(3/25*β+32*|t*a|))) ≤ remaining β t Y (fasten T u V) := by
  obtain ⟨d,hd,hf⟩ := packed_floor
  refine ⟨d,hd,?_⟩
  intro m _ hm β hb t R hr hR c b σ x u v hu hv T ht Y a V
  obtain ⟨S,hS,hz,hs⟩ := line_sites b x hR
  have dist z (h : z ∈ S) : torusInfDist m x z ≤ R/2 :=
    torusInfDist_le_of_mem_coreBoxAt (hz z h).1
  have hp z (h : z ∈ S) : buffered (fun l ↦ l.1 = z) u v := by
    rintro p ⟨l,hl,he⟩ k hk
    have hw := face_dist p hl hk
    rw [he] at hw
    have h₁ := torusInfDist_triangle x z k.1
    have h₂ := dist z h
    rw [(hu k).mpr (by omega),(hv k).mpr (by omega)]
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  rw [← hS]
  refine hf m hm β hb t b Y a hc S hs
    (fun z h ↦ along_line β hR c b σ x z (hz z h).1 (hz z h).2 (hp z h)) _ ?_
  intro z h i
  have he : (z,i) ∉ T := fun hw ↦ (dist z h).not_gt (ht (z,i) hw)
  have hu' := (hu (z,i)).mpr ((dist z h).trans (by omega))
  simp [fasten,he,hu']

/-- Only the remaining hidden variance is subtracted. The wall
term uses its own projected, globally centered score. -/
theorem hidden_at_wall :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) [NeZero m], 2 < m →
    ∀ β : ℝ, 0 ≤ β → ∀ t : ℝ, ∀ R : ℕ, 16 ≤ R → R/2 + 2 < m →
    ∀ (c : Bool → ℝ) (b σ : Bool) (x : Site4D (cube4 m))
      (u v : Link4D (cube4 m) → Option G),
      throughRadius x (4*R/5) u → throughRadius x (4*R/5) v →
    ∀ (T : Finset (Link4D (cube4 m))), (∀ e ∈ T, R/2 < torusInfDist m x e.1) →
      let Y := origin β R c b σ x u v
      let a := coeff R c b σ
      wallEnergy β t Y u T + ((R/16+1 : ℕ) : ℝ) *
        (d * a^2 * Real.exp (-(3/25*β+32*|t*a|))) ≤ remaining β t Y u := by
  obtain ⟨d,hd,hf⟩ := fiber_curve
  refine ⟨d,hd,?_⟩
  intro m _ hm β hb t R hr hR c b σ x u v hu hv T ht Y a
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  exact subtract β t hc u T _ (hf m hm β hb t R hr hR c b σ x u v hu hv T ht)

/-- A moving-wall subtraction. We keep the true partition ratio on
the two branches. Averaging a bound for a fixed record over a different
tilt would not give this inequality. -/
theorem integrated_hidden :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) [NeZero m], 2 < m →
    ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 16 ≤ R → R/2 + 2 < m →
    ∀ (c : Bool → ℝ) (b σ : Bool) (x : Site4D (cube4 m))
      (u v : Link4D (cube4 m) → Option G),
      throughRadius x (4*R/5) u → throughRadius x (4*R/5) v →
    ∀ (T : Finset (Link4D (cube4 m))) (es : List (Link4D (cube4 m))),
      (∀ e ∈ T, R/2 < torusInfDist m x e.1) → admissibleOrder es u T → (∀ l ∈ T, l ∈ es) →
      let Y := origin β R c b σ x u v
      let a := coeff R c b σ
      1 ≤ |a| →
      (∫ s in (0:ℝ)..1, runCost β Y u (1/10) true es u (1-s)) +
        (∫ s in (0:ℝ)..1, runCost β Y u (1/10) false es u (1-s)) +
          ((R/16+1 : ℕ) : ℝ) * (d * |a| * Real.exp (-(3/25*β))) ≤
        average β 1 Y u Y - average β 0 Y u Y := by
  obtain ⟨d,hd,h⟩ := hidden_at_wall
  refine ⟨d * Real.exp (-32), by positivity, ?_⟩
  intro m _ hm β hb R hr hR c b σ x u v hu hv T es hx he ht Y a ha
  have hh := fun t ↦ h m hm β hb t R hr hR c b σ x u v hu hv T hx
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have ho := mixed_range β (show R/2 < m by omega) c (fun _ : Fin 1 ↦ b)
    (fun _ ↦ σ) (fun _ ↦ x) (outer_cover hu hv)
  have hi (z) := time_integrable β hc u (1/10) ho he z
  let f := fun t ↦ remaining β t Y u - (runCost β Y u (1/10) true es u t +
    runCost β Y u (1/10) false es u t)
  have hu' := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hf : IntervalIntegrable f MeasureTheory.volume 0 1 := hu'.sub ((hi true).add (hi false))
  let D := ((R/16+1 : ℕ) : ℝ) * d
  have hD : 0 < D := by unfold D; positivity
  have lower (t) : D*a^2 * Real.exp (-(3/25*β+32*|t*a|)) ≤ f t := by
    unfold f D
    rw [pass_energy β t hc u (1/10) ho he ht,le_sub_iff_add_le,add_comm]
    simpa only [mul_assoc] using hh t
  have hp : 0 < |a| := by linarith
  have hl : 0 ≤ |a|⁻¹ := by positivity
  have he' := inv_le_one_of_one_le₀ ha
  let C := D*a^2 * Real.exp (-(3/25*β+32))
  have h₀ : (∫ _ in (0:ℝ)..|a|⁻¹, C) ≤ ∫ t in (0:ℝ)..1, f t := by
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hl he'
      (Filter.Eventually.of_forall fun t ↦ (by positivity :
        0 ≤ D*a^2 * Real.exp (-(3/25*β+32*|t*a|))).trans (lower t)) hf)
    have hsub : Set.uIcc (0:ℝ) |a|⁻¹ ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hl,Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl he'
    refine intervalIntegral.integral_mono_on hl intervalIntegrable_const (hf.mono_set hsub) ?_
    intro t ht'
    refine le_trans ?_ (lower t)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp,abs_mul,abs_of_nonneg ht'.1]
    have h' := mul_le_mul_of_nonneg_right ht'.2 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at h'
    linarith
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₀
  have eq : |a|⁻¹ * C = D * Real.exp (-32) * |a| * Real.exp (-(3/25*β)) := by
    unfold C
    rw [neg_add_rev,Real.exp_add,← sq_abs a]
    field_simp
  unfold f at h₀
  rw [eq,intervalIntegral.integral_sub hu' ((hi true).add (hi false)),
    intervalIntegral.integral_add (hi true) (hi false),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t) hu'] at h₀
  rw [intervalIntegral.integral_comp_sub_left (f := runCost β Y u (1/10) true es u),
    intervalIntegral.integral_comp_sub_left (f := runCost β Y u (1/10) false es u),
    sub_self,sub_zero]
  unfold D at h₀
  linarith only [h₀]

/-- Every partial list has the same initial center and both signed
parts. No observation is made at either of the two test links. -/
theorem hidden_in_each_pass :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) [NeZero m], 2 < m →
    ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 128 ≤ R → R/2 + 2 < m →
    ∀ (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)),
      (∀ i j, i ≠ j → 4 * R < torusInfDist m (x i) (x j)) →
    ∀ (j : Fin n) (u v : Link4D (cube4 m) → Option G),
      throughRadius (x j) (4*R/5) u → throughRadius (x j) (4*R/5) v →
    ∀ (D i : ℕ), i * D ≤ R/32 → ∀ (es : List (Link4D (cube4 m))),
      es.Nodup → (∀ e ∈ es, e ∈ nearPair (x j) R D i) →
      let Y := mixed β (source β R c b σ x) u v
      let a := coeff R c (b j) (σ j)
      1 ≤ |a| →
      (∫ s in (0:ℝ)..1, runCost β Y u (1/10) true es u (1-s)) +
        (∫ s in (0:ℝ)..1, runCost β Y u (1/10) false es u (1-s)) +
          ((R/16+1 : ℕ) : ℝ) * (d * |a| * Real.exp (-(3/25*β))) ≤
        average β 1 Y u Y - average β 0 Y u Y := by
  obtain ⟨d,hd,h⟩ := integrated_hidden
  refine ⟨d,hd,?_⟩
  intro m _ hm β hb R hr hR n c b σ x hs j u v hu hv D i hi es hn he Y a ha
  let Z := origin β R c (b j) (σ j) (x j) u v
  obtain ⟨A,hA⟩ := selected β (by omega : 4 ≤ R) c b σ x hs j hu v
  have hz : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have dist (l) (hl : l ∈ es) : R/2 < torusInfDist m (x j) l.1 ∧
      torusInfDist m (x j) l.1 ≤ 4 * R / 5 := by
    have hh := (Finset.mem_filter.mp (he l hl)).2
    unfold radius Nat.dist at hh
    omega
  have free := fun l hl ↦ (hu l).mpr (dist l hl).2
  have hrun (clean : Bool) (t : ℝ) :
      runCost β Y u (1/10) clean es u t = runCost β Z u (1/10) clean es u t :=
    hA.run hA β t hz _ _ _ hn free
  have hx (e) (he' : e ∈ es.toFinset) : R/2 < torusInfDist m (x j) e.1 :=
    (dist e (List.mem_toFinset.mp he')).1
  have hv' : admissibleOrder es u es.toFinset :=
    ⟨hn, fun l hl ↦ ⟨free l hl, List.mem_toFinset.mpr hl⟩⟩
  have hw := h m hm β hb R (by omega) hR c (b j) (σ j) (x j) u v hu hv es.toFinset es
    hx hv' (fun _ ↦ List.mem_toFinset.mp) ha
  have gain_eq (t) : average β t Y u Y = average β t Z u Z + A := hA.center β t hz
  simp only [hrun,gain_eq,add_sub_add_right_eq_sub]
  exact hw

/-- Even a crude upper estimate on the physical two-loop slope suffices.
Here the upper bound on the schedule remainder is essential to the argument. -/
theorem many_sites {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ} [NeZero M₁]
    {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {H : ℝ} (hH : 0 < H) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    H < ((R/16+1 : ℕ) : ℝ) * Real.exp (-(3/25*β)) := by
  let c := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  have hc : 0 < c := (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have hc' : c ≤ 1 := by
    unfold c
    rw [oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2.2]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [Real.pi_gt_three]
  let D := δ * M₁ / (16*ℓ)
  have hD : 0 < D := div_pos (mul_pos hδ (Nat.cast_pos.mpr (NeZero.pos M₁))) (by positivity)
  let B := b₀ + c * (51/121) * (b₀/c) + A
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun m : ℕ ↦ (m:ℝ) * (Real.log 2 / 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [ha, hlim.eventually (eventually_gt_atTop
    (Real.log (16*H) + 3/25*B - Real.log D))] with m hm ht
  intro R β
  have hg : 2 ≤ b₀/c + (m:ℝ) * Real.log 2 :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G su2IsCompactConnectedSimpleLieGroup hb hd).1 m
  have hv := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by linarith only [hg] : 0 < b₀/c + (m:ℝ) * Real.log 2))
    (by positivity : 0 ≤ c * (51/121))
  have hu : β ≤ B + 2 * ((m:ℝ) * Real.log 2) := by
    change b₀ + (m:ℝ) * (c * Real.log 2) + c * (51 / 121:ℝ) *
      Real.log (b₀/c + (m:ℝ) * Real.log 2) + db m ≤ _
    unfold B
    have h₁ := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (m:ℝ) * Real.log 2)
    linarith only [h₁,hm,hv,hc,show 0 ≤ (m:ℝ) * Real.log 2 by positivity]
  have he : 16*H * Real.exp (3/25*β) < D * 2^m := by
    have h : Real.log (16*H) + 3/25*β < Real.log D + (m:ℝ) * Real.log 2 := by
      linarith only [ht,hu,show 0 ≤ (m:ℝ) * Real.log 2 by positivity]
    have k := Real.exp_lt_exp.mpr h
    rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log hD,
      Real.exp_log (by positivity : 0 < 16*H),Real.exp_log (by norm_num : (0:ℝ) < 2)] at k
    exact k
  have hR : D * 2^m < (R:ℝ) + 1 := by
    have h : D * 2^m = δ/(16*twoLoopSpacing ℓ M₁ m) := by
      unfold D twoLoopSpacing dyadicConfBase
      push_cast
      field_simp
    rw [h]
    exact Nat.lt_floor_add_one _
  have h₁ : (R:ℝ) + 1 ≤ 16*((R/16+1:ℕ):ℝ) := by
    exact_mod_cast (by omega : R + 1 ≤ 16*(R/16+1))
  rw [Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _)]
  linarith only [he,hR,h₁]

open Aperanton.SignedOrderWilson4D (samples exp_debit meshPrice)

/-- The same disjoint terms survive both conditional log partitions
of each entropy comparison. This bound is uniform in the number
of observations of the interpolation parameter. -/
theorem samples_hidden :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) [NeZero m], 2 < m →
    ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 128 ≤ R → R/2 + 2 < m →
    ∀ (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)),
      (∀ i j, i ≠ j → 4 * R < torusInfDist m (x i) (x j)) →
    ∀ (j : Fin n) (u v : Link4D (cube4 m) → Option G),
      throughRadius (x j) (4*R/5) u → throughRadius (x j) (4*R/5) v →
    ∀ (D i : ℕ), i * D ≤ R/32 → ∀ J : ℕ, 0 < J →
      let Y := mixed β (source β R c b σ x) u v
      let Z := origin β R c (b j) (σ j) (x j) u v
      let a := coeff R c (b j) (σ j)
      1 ≤ |a| →
      samples β Z u (nearPair (x j) R D i) J +
          ((R/16+1 : ℕ) : ℝ) * (d * |a| * Real.exp (-(3/25*β))) ≤
        average β 1 Y u Y - average β 0 Y u Y := by
  obtain ⟨d,hd,h⟩ := fiber_curve
  refine ⟨d/64,by positivity,?_⟩
  intro m _ hm β hb R hr hR n c b σ x hs j u v hu hv D i hi J hJ Y Z a ha
  have hc : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  obtain ⟨A,hA⟩ := selected β (by omega : 4 ≤ R) c b σ x hs j hu v
  have eq (t) : average β t Y u Y = average β t Z u Z + A := hA.center β t hc
  rw [eq,eq,add_sub_add_right_eq_sub]
  let T := nearPair (x j) R D i
  let N := ((R/16+1 : ℕ) : ℝ)
  let K := N * (d * a^2 * Real.exp (-(3/25*β)))
  let r := 32*|a|
  have ht (e) (he : e ∈ T) : R/2 < torusInfDist m (x j) e.1 := by
    have hh := (Finset.mem_filter.mp he).2
    unfold radius Nat.dist at hh
    omega
  have hr' : 0 < r := by unfold r; linarith only [ha]
  have hf (t : ℝ) (ht' : t ∈ Set.Icc (0 : ℝ) 1) (V) :
      K * Real.exp (-r*t) ≤ remaining β t Z (fasten T u V) := by
    have hw := h m hm β hb t R (by omega) hR c (b j) (σ j) (x j) u v hu hv T ht V
    change N * (d * a^2 * Real.exp (-(3/25*β + 32*|t*a|))) ≤ _ at hw
    unfold K r
    rw [mul_assoc N,mul_assoc (d*a^2),← Real.exp_add]
    rw [abs_mul,abs_of_nonneg ht'.1] at hw
    rwa [show -(3/25*β) + -(32*|a|)*t = -(3/25*β + 32*(t*|a|)) by ring]
  refine le_trans (add_le_add le_rfl ?_) (exp_debit β hc u T hr' hf hJ)
  have hx : 1/2 ≤ 1 - Real.exp (-r) := by
    rw [Real.exp_neg]
    have h₁ : 2 ≤ Real.exp r := by
      refine le_trans ?_ (Real.add_one_le_exp r)
      unfold r
      linarith only [ha]
    have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h₁
    rw [one_div (Real.exp r)] at h₂
    linarith only [h₂]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx
    (show 0 ≤ K/r by unfold K N; positivity))
  change N * (d/64 * |a| * _) ≤ _
  unfold K r
  rw [← sq_abs a]
  have hp : 0 < |a| := lt_of_lt_of_le zero_lt_one ha
  apply le_of_eq
  field_simp ; ring

/-- Before the positions, held assignments, signs and admissible
prefixes are chosen, the hidden part of a single pass exceeds any
prescribed multiple of R. This concerns the amount left behind by
the pass. It is not an estimate of the clean part alone. -/
theorem physical_hidden {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ} [NeZero M₁]
    {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {c : Bool → ℝ} (hc : ∀ b, 0 < c b) {H : ℝ} (hH : 0 < H) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (j : Fin n) (u v : Link4D (cube4 M₂) → Option G),
      throughRadius (x j) (4*R/5) u → throughRadius (x j) (4*R/5) v →
    ∀ (D i : ℕ), i * D ≤ R/32 → ∀ (es : List (Link4D (cube4 M₂))),
      es.Nodup → (∀ e ∈ es, e ∈ nearPair (x j) R D i) →
      let Y := mixed β (source β R c b σ x) u v
      ((∫ s in (0:ℝ)..1, runCost β Y u (1/10) true es u (1-s)) +
        (∫ s in (0:ℝ)..1, runCost β Y u (1/10) false es u (1-s)) +
          H * R < average β 1 Y u Y - average β 0 Y u Y) ∧
      ∀ J : ℕ, 0 < J →
        samples β (origin β R c (b j) (σ j) (x j) u v) u (nearPair (x j) R D i) J +
          H * R < average β 1 Y u Y - average β 0 Y u Y := by
  obtain ⟨d₁,hd₁,hp⟩ := hidden_in_each_pass
  obtain ⟨d₂,hd₂,hgri⟩ := samples_hidden
  let d := min d₁ d₂
  have hd' : 0 < d := lt_min hd₁ hd₂
  let K' := fun m ↦ K m - 3
  have hk' : Tendsto K' atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hK.eventually (eventually_ge_atTop (n + 3))] with m hm
    unfold K'
    omega
  have he (b) := many_sites (M₁ := M₁) hℓ hδ hb hd ha
    (div_pos (mul_pos hH (hc b)) (show 0 < 32*d by positivity))
  have hl (b) := eventually_large (M₁ := M₁) hℓ hδ hb hd ha 4
    (div_pos (by norm_num : (0:ℝ) < 128) (hc b))
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hk',
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    hK.eventually (eventually_ge_atTop 3), eventually_ge_atTop 132,
    he false,he true,hl false,hl true] with m hg hz h₃ h₀ he₀ he₁ hl₀ hl₁
  intro R β M₂ n b σ x hs j u v hu hv D i hi es hn ht Y
  have hr : m + R/2 ≤ R+2 := hg.2.1
  have hh : R/2 < twoLoopTorusSide M₁ K' m := hg.2.2.1
  have eq : M₂ = 8 * twoLoopTorusSide M₁ K' m := by
    change twoLoopTorusSide M₁ K m = _
    unfold twoLoopTorusSide
    rw [show K m = K' m + 3 from (Nat.sub_add_cancel h₃).symm,pow_add]
    ring
  have hb' : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have sep (l k : Fin n) (h : l ≠ k) : 4 * R < torusInfDist M₂ (x l) (x k) :=
    hz.2.2.2 _ _ (hs l k h)
  have h₁ : 4 + 48*β < 128 / c (b j) * R := by cases b j <;> assumption
  have a₀ := size_coeff hc R (b j) (σ j)
  have ha' : 1 ≤ |coeff R c (b j) (σ j)| := by linarith only [hb',h₁,a₀]
  have save (z : ℝ) (hz₀ : d ≤ z) :
      H * R < ((R/16+1:ℕ):ℝ) * (z * |coeff R c (b j) (σ j)| * Real.exp (-(3/25*β))) := by
    refine lt_of_lt_of_le (b := ((R/16+1:ℕ):ℝ) *
      (d * |coeff R c (b j) (σ j)| * Real.exp (-(3/25*β)))) ?_ (by gcongr)
    have h₂ : H * c (b j) / (32*d) < ((R/16+1:ℕ):ℝ) * Real.exp (-(3/25*β)) := by
      cases b j <;> assumption
    have hx := (div_lt_iff₀ (by positivity : 0 < 32*d)).mp h₂
    have hy := mul_lt_mul_of_pos_right hx (by exact_mod_cast (by omega : 0 < R) : 0 < (R:ℝ))
    have h₄ := hc (b j)
    field_simp at a₀
    apply lt_of_mul_lt_mul_right _ h₄.le
    have hz' := congrArg (fun z : ℝ ↦ z * d * ((R/16+1 : ℕ) : ℝ) * Real.exp (-(3/25*β))) a₀
    linarith only [hy,hz']
  constructor
  · exact lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (save d₁ (min_le_left _ _)))
      (hp M₂ (by omega) β hb' R (by omega) (by omega) n c b σ x sep j u v hu hv D i hi es hn ht ha')
  intro J hJ
  exact lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (save d₂ (min_le_right _ _)))
    (hgri M₂ (by omega) β hb' R (by omega) (by omega) n c b σ x sep j u v hu hv D i hi J hJ ha')

/-- For both heads and all assignments the full-pressure payment
overestimates the actual grid by at least H R per origin, for every
prescribed H, on all sufficiently late cutoffs. No choice of the
number of steps recovers this loss. -/
theorem full_pressure_loss {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ} [NeZero M₁]
    {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {c : Bool → ℝ} (hc : ∀ b, 0 < c b) {H : ℝ} (hH : 0 < H) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4*R/5) (u j)) →
      (∀ j, throughRadius (x j) (4*R/5) (v j)) →
    ∀ (D : ℕ), 5 * D ≤ R/32 → ∀ q : ℝ, 0 ≤ q → ∀ J : ℕ, 0 < J →
      let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
      let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
      let A := ∑ j, meshPrice β q (Z j) (u j) (nearPair (x j) R D) J
      let F := ∑ j, (average β 1 (Y j) (u j) (Y j) - average β 0 (Y j) (u j) (Y j))
      A + n * (H * R) ≤ (∑ i ∈ Finset.range 5, q^i) * F := by
  filter_upwards [physical_hidden (M₁ := M₁) hℓ hδ hb hd ha hK hc hH] with m h
  intro R β M₂ n b σ x hs u v hu hv D hD q hq J hJ Y Z A F
  have h₁ : 1 ≤ ∑ i ∈ Finset.range 5, q^i := by
    simpa only [pow_zero] using Finset.single_le_sum
      (f := fun i : ℕ ↦ q^i) (s := Finset.range 5) (fun i _ ↦ pow_nonneg hq i)
      (show 0 ∈ Finset.range 5 by decide)
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ H * (R:ℝ) by positivity)
  rw [one_mul] at h₂
  have hj (j : Fin n) :
      meshPrice β q (Z j) (u j) (nearPair (x j) R D) J + H * R ≤
      (∑ i ∈ Finset.range 5, q^i) *
        (average β 1 (Y j) (u j) (Y j) - average β 0 (Y j) (u j) (Y j)) := by
    refine le_trans (add_le_add le_rfl h₂) ?_
    unfold meshPrice SignedOrderWilson4D.total
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← mul_add]
    have hd' := (Nat.mul_le_mul_right D (Finset.mem_range.mp hi).le).trans hD
    exact mul_le_mul_of_nonneg_left
      ((h n b σ x hs j (u j) (v j) (hu j) (hv j) D i hd' [] (by simp)
        (by simp)).2 J hJ).le (pow_nonneg hq i)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hj j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at ht
  exact ht

end
end Aperanton.CornerResponseWilson4D
