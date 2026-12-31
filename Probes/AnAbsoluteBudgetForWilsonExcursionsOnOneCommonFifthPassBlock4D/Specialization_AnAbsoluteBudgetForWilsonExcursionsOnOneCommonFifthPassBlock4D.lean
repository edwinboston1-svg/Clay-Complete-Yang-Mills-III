import Aperanton.AnAbsoluteBudgetForWilsonExcursionsOnOneCommonFifthPassBlock4D

open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonReturnBand4D (sub_right)
open Aperanton.WilsonPriceTransport4D (creditScale inward outward)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D hiding residual
open Aperanton.WilsonFourShell4D (residual)
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem inclusion
  expectation_add expectation_scale)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont square_pos)
open Aperanton.WilsonLateTilt4D (start start_mem)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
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

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup


-- The selection theorem is applied before either choice of mask.
example (β q : ℝ) {R D k : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (hr' : 64 * (4 * D) ≤ R) (hk : 0 < k) (hl : 128 * k ≤ R) (c : Bool → ℝ)
    (hs : scalePrice β R c ≤ (R : ℝ) ^ 5 * creditScale c)
    {ε : ℝ} (hp : 28672 * k * creditScale c * (q * R) ^ 4 ≤ ε)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (u v : Fin n → L → Option G)
    (hu : ∀ j, throughRadius (x j) (4 * R / 5) (u j))
    (hv : ∀ j, throughRadius (x j) (4 * R / 5) (v j))
    (hw : cutoff β q R ∈ I₁) :
    let Y := source β R c b σ x
    let Z := fun j ↦ mixed β Y (u j) (v j)
    let J := R / 32 - 4*D
    let S := persistent β Y blank (joined x R) (4*D) J R
    let F := fun j ↦ persistent β (Z j) (u j) (rim (x j) R) (4*D) J R
    ∃ d, 4 * D ≤ d ∧ d + k ≤ R / 32 ∧
      q^4 * tariffSlice β Y blank (joined x R) S (cutoff β q R) d k +
        (∑ j, q^4 * tariffSlice β (Z j) (u j) (rim (x j) R) (F j) (cutoff β q R) d k) ≤ ε*n := by
  intro Y Z J S F
  obtain ⟨d, A, B, h₁, h₂, ht, hj, hm'⟩ :=
    both_clocks β q hr hm hr' hk hl c hs hp b σ x sep u v hu hv
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz (j) : Continuous (Z j) := mixed_cont β hy _ _
  exact ⟨d, h₁, h₂, le_trans (add_le_add (initial β q hy hj hw J).1.2
    (Finset.sum_le_sum fun j _ ↦ (initial β q (hz j) (hm' j).2 hw J).1.2)) ht⟩

-- A simultaneous denominator and the denominator of a held origin.
example (β t : ℝ) (R : ℕ) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ) (j : Fin n) (u v : L → Option G)
    (T : Finset L) (V : Ω) :
    let Y := source β R c b σ x
    let Z := origin β R c (b j) (σ j) (x j) u v
    0 < parent β blank (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β (fasten T blank V) (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β u (PinnedHeadTest4D.tilt Z t) ∧
    0 < parent β (fasten T u V) (PinnedHeadTest4D.tilt Z t) := by
  intro Y Z
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  exact ⟨denominator_pos β t hy _, denominator_pos β t hy _,
    denominator_pos β t hz _, denominator_pos β t hz _⟩


-- A test of the averaging argument alone. This increasing numerical
-- profile obeys the physical endpoint range but is not asserted to be
-- a Wilson energy. No block has bounded increments at any earlier weight.
example {P : ℝ} (hp : 0 < P) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let l := slopeC
    let β := sched (2*l) (fun _ ↦ 0) m
    let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let I := fun d : ℕ ↦ (R : ℝ)^4 * d
    (∀ d ≤ R / 32, I d ∈ Set.Icc (0:ℝ) (scalePrice β R (fun _ ↦ 1))) ∧
      ∀ i ≤ (3:ℕ), ∀ d k : ℕ, 0 < k → C < q^i * (I (d+k) - I d) := by
  have hℓ : 0 < slopeC :=
    (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (10*C / (P^4 * Real.log 2))
  filter_upwards [WilsonTiltOriginCheck4D.comparison_prices P,
    physical_price (ℓ := 1) (δ := 16) (M₁ := 1) (b₀ := 2*slopeC) (db := fun _ ↦ 0)
      zero_lt_one (by norm_num) le_rfl (fun _ ↦ neg_nonpos.mpr hℓ.le) hp zero_lt_one,
    eventually_ge_atTop m₀] with m h hq hm
  intro l β R q I
  have h₀ : 0 < P^4 * (1 + ((m:ℝ)*Real.log 2)/10) := by positivity
  have hu : P^4 * (1 + ((m:ℝ)*Real.log 2)/10) ≤ q^4 * (R:ℝ)^5 := h.1
  have h₁ : C < q^4 * (R:ℝ)^5 := by
    apply lt_of_lt_of_le _ hu
    have hx := hm₀.trans_le (Nat.cast_le.mpr hm)
    linarith only [(div_lt_iff₀ (by positivity : 0 < P^4 * Real.log 2)).mp hx,
      show 0 < P^4 by positivity]
  have h₂ : q * R ≤ 1 := hq _ (by positivity) le_rfl
  have hr : 1 ≤ (R:ℝ) := by
    have hpos : R ≠ 0 := by
      intro hz
      have hh := h₀.trans_le hu
      simp [hz] at hh
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpos
  have h₃ : 0 ≤ q := by unfold q; positivity
  have h₄ := (le_mul_of_one_le_right h₃ hr).trans h₂
  constructor
  · intro d hd
    refine ⟨by unfold I; positivity, ?_⟩
    have he : (d:ℝ) ≤ R := by exact_mod_cast (show d ≤ R by omega)
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (R:ℝ)^4)).trans ?_
    rw [← pow_succ]
    unfold scalePrice
    norm_num
    linarith only [show (0:ℝ) ≤ (R:ℝ)^5 by positivity,
      show (0:ℝ) ≤ |β| * (R:ℝ)^3 by positivity]
  intro i hi d k hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hf : q^4 * (R:ℝ)^5 ≤ q^3 * (R:ℝ)^4 := by
    rw [show q^4 * (R:ℝ)^5 = q^3 * (R:ℝ)^4 * (q*R) by ring]
    exact mul_le_of_le_one_right (by positivity) h₂
  refine h₁.trans_le (hf.trans ?_)
  refine mul_le_mul (pow_le_pow_of_le_one h₃ h₄ hi) ?_ (by positivity) (by positivity)
  unfold I
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ (R:ℝ)^4)]


-- Conditional diagnostic on the Wilson predictions themselves. A
-- positive starting energy rules out sign agreement on every compatible
-- field. This does not posit that any particular energy is positive.
example (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (h : Bridges β Y u T Z)
    (hp : 0 < wallEnergy β t Y u T) :
    let f := wallSignal β t Y u T
    let g := wallSignal β t Y u Z
    0 < average β t Y u (fun V ↦ max 0 (-(f V * g V))) := by
  intro f g
  have cf : Continuous f := wallSignal_cont β t hc u _
  have cg : Continuous g := wallSignal_cont β t hc u _
  have same : shiftOn u Y Y 0 := fun _ ↦ (add_zero _).symm
  have pos : ∃ V, 0 < f (fill u V) * g (fill u V) := by
    by_contra! hn
    have ha : average β t Y u (fun V ↦ f V * g V) =
        average β t Y u (fun V ↦ min 0 (f V * g V)) :=
      same.test β t (fun V ↦ (min_eq_right (hn V)).symm)
    have hb := ordered_mean β t hc u
      (f := fun V ↦ min 0 (f V * g V)) (g := fun _ ↦ 0)
      (continuous_const.min (cf.mul cg)) continuous_const (fun _ ↦ min_le_left _ _)
    rw [← ha, mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at hb
    exact (not_le.mpr (hp.trans_eq (h.2 t).symm)) hb
  obtain ⟨V, hv⟩ := pos
  let a := f (fill u V)
  have opp : ∃ W, a * g (fill u W) < 0 := by
    by_contra! hn
    have hm : 0 < average β t Y u (fun U ↦ max 0 (a * g U)) :=
      WilsonTiltOriginCheck4D.positive_of_compatible β t hc u
        (continuous_const.max (continuous_const.mul cg)) (fun _ ↦ le_max_left _ _)
        (V := V) (hv.trans_le (le_max_right _ _))
    have he : average β t Y u (fun U ↦ max 0 (a * g U)) = average β t Y u (fun U ↦ a * g U) :=
      same.test β t (fun W ↦ max_eq_right (hn W))
    have hz : average β t Y u g = 0 := WilsonRingLoss4D.signal_zero β t hc u Z
    rw [he, expectation_scale β t hc u cg, hz, mul_zero] at hm
    exact (lt_irrefl _) hm
  obtain ⟨W, hw⟩ := opp
  let P := fun l ↦ if l ∈ T then V l else W l
  have hf : f (fill u P) = f (fill u V) := by
    have he : fasten T u (fill u P) = fasten T u (fill u V) := by
      funext l
      by_cases hl : l ∈ T <;> simp [fasten, P, hl, fill]
    simp only [f, wallSignal, redraw, he]
  have hg : g (fill u P) = g (fill u W) := by
    have he : fasten Z u (fill u P) = fasten Z u (fill u W) := by
      funext l
      by_cases hl : l ∈ Z
      · simp [fasten, P, hl, fill, h.1 l hl]
      simp [fasten, hl]
    simp only [g, wallSignal, redraw, he]
  apply WilsonTiltOriginCheck4D.positive_of_compatible β t hc u
    (continuous_const.max (cf.mul cg).neg) (fun _ ↦ le_max_left _ _) (V := P)
  change 0 < max 0 (-(f (fill u P) * g (fill u P)))
  rw [hf, hg]
  exact (neg_pos.mpr hw).trans_le (le_max_right _ _)

end
