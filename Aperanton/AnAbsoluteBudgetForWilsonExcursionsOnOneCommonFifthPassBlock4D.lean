import Aperanton.SignedWilsonIntervalsAndTheEnergyOfCommonPredictionsOnSeparatedWalls4D

/-!
# One long run with a small absolute fifth-pass excursion bill

Sum energy gains over disjoint depth blocks before choosing a block.
The same block pays the exceptional maxima over every tilt subinterval
on both clocks. The remaining common part can still be large.
-/

namespace Aperanton.WilsonFifthRun4D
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


def gain (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (d k : ℕ) :=
  slice β Y u T Set.univ 1 (d+k) - slice β Y u T Set.univ 1 d

/-- Keep arbitrary measurable time restrictions. Their total maximal
charge is controlled by an increase on the unrestricted clock. -/
theorem one_clock (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e r d k : ℕ} (h : History β Y u T e)
    (hr : r ≤ d) (hd : d + k ≤ e)
    (hb : ∀ i j, i < j → j ≤ e → Bridges β Y u (T i) (T j))
    {S : Set ℝ} (hs : MeasurableSet S) {w : ℝ} (hw : w ∈ I₁) :
    let B := tariffSlice β Y u T S w d k
    let C := commonSlice β Y u T S w d k
    0 ≤ B ∧ B ≤ 112 * gain β Y u T d k ∧
      slice β Y u T S w r + B ≤ C + 112 * gain β Y u T d k := by
  intro B C
  let f := fun i t ↦ wallEnergy β t Y u (T i)
  have hf (i) : IntervalIntegrable (f i) volume 0 1 := energy_time β hc u _
  have hi (i) := restrict_time le_rfl hw.1 hw.2 (masked hs (hf i))
  have hm (i j : ℕ) (hi : i ≤ j) (hj : j ≤ e) (t : ℝ) : f i t ≤ f j t := by
    rcases hi.eq_or_lt with h' | h'
    · rw [h']
    exact (projection_step β t hc (hb i j h' hj)).2.2
  have h₁ : slice β Y u T S w r ≤ slice β Y u T S w d := by
    refine intervalIntegral.integral_mono_on hw.1 (hi r) (hi d) ?_
    intro t _
    by_cases ht : t ∈ S
    · simp only [Set.indicator_of_mem ht]
      exact hm r d hr (by omega) t
    simp [ht]
  have h₂ : slice β Y u T S w (d+k) - slice β Y u T S w d ≤ gain β Y u T d k := by
    have hn (t : ℝ) : 0 ≤ f (d+k) t - f d t :=
      sub_nonneg.mpr (hm d (d+k) (by omega) hd t)
    unfold gain slice
    simp only [Set.indicator_univ]
    rw [← intervalIntegral.integral_sub (hi _) (hi _),
      ← intervalIntegral.integral_sub (hf _) (hf _)]
    have hp := (hf (d+k)).sub (hf d)
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hw.1 hw.2
      (.of_forall hn) hp)
    refine intervalIntegral.integral_mono_on hw.1 ((hi _).sub (hi _))
      (restrict_time le_rfl hw.1 hw.2 hp) ?_
    intro t _
    by_cases ht : t ∈ S
    · simp only [Set.indicator_of_mem ht, le_refl]
    simpa only [Set.indicator_of_notMem ht, sub_zero] using hn t
  have hd' : C ≤ slice β Y u T S w d := by
    refine intervalIntegral.integral_mono_on hw.1
      (restrict_time le_rfl hw.1 hw.2 (masked hs (common_time β hc u T d k))) (hi d) ?_
    intro t _
    by_cases ht : t ∈ S
    · simp only [Set.indicator_of_mem ht]
      obtain ⟨he, ⟨hn, _⟩, _⟩ := pay_exception β t hc h hd
      exact sub_nonneg.mp (he ▸ hn)
    simp [ht]
  obtain ⟨hn, hu⟩ := integrated_exception β hc h hd hs hw
  change 113 * slice β Y u T S w d + B ≤ C + 112 * slice β Y u T S w (d+k) at hu
  exact ⟨hn, by linarith only [hd', hu, h₂], by linarith only [h₁, hu, h₂]⟩

/-- Average over disjoint blocks of a prescribed length. -/
theorem choose_run (I : ℕ → ℝ) {r R k : ℕ} (hk : 0 < k)
    (hr : 64 * r ≤ R) (hl : 128 * k ≤ R)
    {q C η : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ I r)
    (hb : ∀ d ≤ R / 32, I d ≤ (R : ℝ) ^ 5 * C)
    (hp : 14336 * k * C * (q * R) ^ 4 ≤ η) :
    ∃ d, r ≤ d ∧ d + k ≤ R / 32 ∧ 112 * q^4 * (I (d+k) - I d) ≤ η := by
  let m := R / (64*k)
  have hm : 0 < m := Nat.div_pos (by omega) (by omega)
  have he' : r + m*k ≤ R / 32 := by
    have h₁ := Nat.div_mul_le_self R (64*k)
    change m * (64*k) ≤ R at h₁
    rw [show m * (64*k) = 64 * (m*k) by ring] at h₁
    omega
  have hsize : R ≤ 128 * k * m := by
    have h₁ := Nat.mod_add_div R (64*k)
    have h₂ := Nat.mod_lt R (by omega : 0 < 64*k)
    change R % (64*k) + 64*k*m = R at h₁
    have h₃ := Nat.mul_le_mul_left (64*k) (show 1 ≤ m by omega)
    linarith
  let F := fun i ↦ I (r+i*k)
  have hs : (∑ i ∈ Finset.range m, 112 * q^4 * (F (i+1) - F i)) ≤ (m:ℝ) * η := by
    rw [← Finset.mul_sum, Finset.sum_range_sub]
    have hx : F m - F 0 ≤ (R : ℝ) ^ 5 * C := by
      simpa [F] using (sub_le_self _ hn).trans (hb _ he')
    have h₁ : (R:ℝ) ≤ 128 * k * m := by exact_mod_cast hsize
    have h₂ := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 112 * (q * R) ^ 4 * C by positivity)
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 112 * q^4),
      h₂, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  by_contra! h
  have hf (i : ℕ) (hi : i ∈ Finset.range m) :
      η < 112 * q^4 * (F (i+1) - F i) := by
    unfold F
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have h₁ := Nat.mul_le_mul_right k (show i+1 ≤ m from Finset.mem_range.mp hi)
    rw [Nat.succ_mul] at h₁
    exact h (r+i*k) (by omega) (by omega)
  have ht := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne') hf
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  exact (not_lt.mpr hs) ht

/-- The fifth weight stands outside the actual tilt restriction.
The same error allowance works for all subintervals and masks,
including the persistent mask on the initial interval. -/
def Covers (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (r d k : ℕ) (δ : ℝ) :=
  ∀ (S : Set ℝ), MeasurableSet S → ∀ w ∈ I₁,
    let A := tariffSlice β Y u T S w d k
    let C := commonSlice β Y u T S w d k
    q^4 * A ∈ Set.Icc (0:ℝ) δ ∧ q^4 * (slice β Y u T S w r + A - C) ≤ δ

theorem covers (β q : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e r d k : ℕ} (h : History β Y u T e)
    (hr : r ≤ d) (hd : d + k ≤ e)
    (hb : ∀ i j, i < j → j ≤ e → Bridges β Y u (T i) (T j)) :
    Covers β q Y u T r d k (112 * q^4 * gain β Y u T d k) := by
  intro S hs w hw A C
  obtain ⟨hn, hl, hu⟩ := one_clock β hc h hr hd hb hs hw
  have hp : 0 ≤ q^4 := by positivity
  rw [show 112 * q^4 * gain β Y u T d k = q^4 * (112 * gain β Y u T d k) by ring]
  exact ⟨⟨mul_nonneg hp hn, mul_le_mul_of_nonneg_left hl hp⟩,
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hu) hp⟩

/-- The same allowance controls the entire mixed source on the held fiber.
Both normalized laws use the same pinned fiber and selected depth. -/
theorem shifted_covers {β q : ℝ} {Y Z : Ω → ℝ} {u : L → Option G}
    {T : ℕ → Finset L} {r d k : ℕ} {δ a : ℝ} (s : shiftOn u Y Z a)
    (hz : Continuous Z) (h : Covers β q Z u T r d k δ) :
    Covers β q Y u T r d k δ := by
  have hc (t i j) : commonAt β t Y u T i j = commonAt β t Z u T i j :=
    s.test β t fun V ↦ congrArg (fun F ↦ common F j) (shifted_path s β t hz T i V)
  have ht (t i j) : tariffAt β t Y u T i j = tariffAt β t Z u T i j :=
    s.test β t fun V ↦ congrArg (fun F ↦ tariff F j) (shifted_path s β t hz T i V)
  simpa only [Covers, tariffSlice, commonSlice, slice, s.wall β _ hz, hc, ht] using h

set_option maxHeartbeats 1200000 in
-- Sum the endpoint charges before the averaging step so the depth is shared.
theorem both_clocks (β q : ℝ) {R r k : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (hr' : 64 * r ≤ R) (hk : 0 < k) (hl : 128 * k ≤ R) (c : Bool → ℝ)
    (hs : scalePrice β R c ≤ (R : ℝ) ^ 5 * creditScale c)
    {ε : ℝ} (hp : 28672 * k * creditScale c * (q * R) ^ 4 ≤ ε)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (u v : Fin n → L → Option G)
    (hu : ∀ j, throughRadius (x j) (4 * R / 5) (u j))
    (hv : ∀ j, throughRadius (x j) (4 * R / 5) (v j)) :
    let Y := source β R c b σ x
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    ∃ (d : ℕ) (A : ℝ) (B : Fin n → ℝ), r ≤ d ∧ d + k ≤ R / 32 ∧
      A + ∑ j, B j ≤ ε * n ∧ Covers β q Y blank (joined x R) r d k A ∧
      ∀ j, Covers β q (Z j) (u j) (rim (x j) R) r d k (B j) ∧
        Covers β q (mixed β Y (u j) (v j)) (u j) (rim (x j) R) r d k (B j) := by
  intro Y Z
  let F := slice β Y blank (joined x R) Set.univ 1
  let H := fun j ↦ slice β (Z j) (u j) (rim (x j) R) Set.univ 1
  let I := fun d ↦ F d + ∑ j, H j d
  have hw : (1:ℝ) ∈ I₁ := ⟨zero_le_one, le_rfl⟩
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz (j) : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hf (d) : F d ∈ Set.Icc (0:ℝ) (countPrice R c b σ) :=
    slice_bounds β hy blank _ MeasurableSet.univ hw d (oscillation β hm c b σ x)
  have hh (j d) : H j d ∈ Set.Icc (0:ℝ) (scalePrice β R c) :=
    slice_bounds β (hz j) (u j) _ MeasurableSet.univ hw d
      (one_range β hr hm c (b j) (σ j) (x j) (hu j) (hv j))
  have hn : 0 ≤ I r := add_nonneg (hf r).1 (Finset.sum_nonneg fun j _ ↦ (hh j r).1)
  have hb (d) : I d ≤ (R : ℝ) ^ 5 * (2 * creditScale c * n) := by
    have h₁ : countPrice R c b σ ≤ scalePrice β R c * n := by
      refine (tuple_price (by omega : 1 ≤ R) c b σ).trans ?_
      unfold scalePrice
      rw [add_mul, mul_right_comm _ (n:ℝ)]
      exact le_add_of_nonneg_right (by positivity)
    have h₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hh j d).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    unfold I
    linarith only [(hf d).2, h₁, h₂, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]
  have hc : 0 ≤ 2 * creditScale c * n := by unfold creditScale; positivity
  obtain ⟨d, hd, hd', ht⟩ := choose_run I hk hr' hl hc hn (fun d _ ↦ hb d)
    (q := q) (η := ε*n)
    (by linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)])
  refine ⟨d, 112 * q^4 * gain β Y blank (joined x R) d k,
    fun j ↦ 112 * q^4 * gain β (Z j) (u j) (rim (x j) R) d k, hd, hd', ?_,
    covers β q hy (joint_history β hr c b σ x sep) hd hd'
      (fun _ _ hi hj ↦ joint_bridge β hr c b σ x sep hi hj), ?_⟩
  · unfold I at ht
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum] at ht
    exact ht
  intro j
  obtain ⟨_, hshift⟩ := selected β (by omega : 4 ≤ R) c b σ x sep j (hu j) (v j)
  have hcov := covers β q (hz j) (held_history β hr c (b j) (σ j) (x j) (hu j) (hv j)) hd hd'
    (fun _ _ hi hj ↦ held_bridge β hr c (b j) (σ j) (x j) (hu j) (hv j) hi hj)
  exact ⟨hcov, shifted_covers hshift (hz j) hcov⟩

def fourRetained (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (D J : ℕ) :=
  ∑ i ∈ Finset.range 4, q^i * slice β Y u T (persistent β Y u T (4*D) J R) 1 (i*D)

/-- Insert exactly the retained fifth interval. The block error
covers both the entire exceptional charge and the comparison. -/
theorem initial (β q : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {D d k : ℕ} {δ : ℝ}
    (h : Covers β q Y u T (4 * D) d k δ) {R : ℕ} (hw : cutoff β q R ∈ I₁) (J : ℕ) :
    let S := persistent β Y u T (4*D) J R
    let B := tariffSlice β Y u T S (cutoff β q R) d k
    let C := commonSlice β Y u T S (cutoff β q R) d k
    q^4 * B ∈ Set.Icc (0:ℝ) δ ∧
    WilsonFourShell4D.residual β q R Y u T D J + q^4 * B ≤
      fourRetained β q R Y u T D J + q^4 * C + δ := by
  intro S B C
  have he : WilsonFourShell4D.residual β q R Y u T D J =
      fourRetained β q R Y u T D J + q^4 * slice β Y u T S (cutoff β q R) (4*D) := by
    rw [WilsonFourShell4D.residual, show 5 = 4+1 from rfl, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
    · intro i hi
      simp only [ite_eq_right (Finset.mem_range.mp hi).ne, slice]
    simp [slice, S]
  obtain ⟨hn, hu⟩ := h S (persistent_measurable β hc u T _ _ _) _ hw
  rw [he]
  change q^4 * (slice β Y u T S (cutoff β q R) (4*D) + B - C) ≤ δ at hu
  exact ⟨hn, by linarith only [hu]⟩

set_option maxHeartbeats 1000000 in
-- The threshold precedes all choices of labels and assignments.
/-- The block length may grow. Every fixed minimum N is eventually
admissible. The statement works for any fixed pass spacing and
positive prefactor, in particular the same witnesses as physical_runs. -/
theorem physical_block {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (D : ℕ) {P : ℝ} (hP : 0 < P) (c : Bool → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    128 * N ≤ R ∧ N * (q * R)^2 ≤ 1 ∧
    ∀ k : ℕ, 0 < k → 128 * k ≤ R → k * (q * R)^2 ≤ 1 →
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    let Y := source β R c b σ x
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    ∃ (d : ℕ) (A : ℝ) (B : Fin n → ℝ), 4 * D ≤ d ∧ d + k ≤ R / 32 ∧
      A + ∑ j, B j ≤ ε * n ∧ Covers β q Y blank (joined x R) (4*D) d k A ∧
      ∀ j, Covers β q (Z j) (u j) (rim (x j) R) (4*D) d k (B j) ∧
        Covers β q (mixed β Y (u j) (v j)) (u j) (rim (x j) R) (4*D) d k (B j) := by
  have hc : 0 < creditScale c := by unfold creditScale; positivity
  let e := min 1 (min (1 / ((N:ℝ)+1)) (ε / (28672 * creditScale c)))
  have he : 0 < e := by unfold e; positivity
  filter_upwards [physical_price (M₁ := M₁) hℓ hδ hb hd hP he,
    CornerResponseWilson4D.eventually_large (M₁ := M₁) hℓ hδ hb hd ha 0 zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 * D + 128 * N + 256)] with m hp hβ hx hm
  intro R β M₂ q
  have hm' : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hβ₀ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  change 0 + 48 * β < 1 * R at hβ
  have hs := scale_uniform β (show 1 ≤ R by omega)
    (by rw [abs_of_nonneg hβ₀]; linarith only [hβ, hβ₀]) c
  have hq : q * R ≤ e := hp _ (by positivity) le_rfl
  have hq' : 0 ≤ q * R := by unfold q; positivity
  have h₁ : (q * R)^2 ≤ e :=
    (pow_le_of_le_one hq' (hq.trans (min_le_left _ _)) (by decide : 2 ≠ 0)).trans hq
  have h₂ := h₁.trans (min_le_right _ _)
  have hn := (le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp (h₂.trans (min_le_left _ _))
  have hb' := (le_div_iff₀ (by positivity : 0 < 28672 * creditScale c)).mp
    (h₂.trans (min_le_right _ _))
  refine ⟨by omega, by linarith only [hn, sq_nonneg (q*R)], ?_⟩
  intro k hk hl ht n b σ x sep u v hu hv
  have h₃ : 28672 * k * creditScale c * (q * R)^4 ≤ ε := by
    have h := mul_le_mul_of_nonneg_right ht (by positivity :
      0 ≤ (q * R)^2 * (28672 * creditScale c))
    linarith only [h, hb']
  exact both_clocks β q hr hx.2.2.1 (by omega : 64 * (4*D) ≤ R) hk hl c hs h₃ b σ x
    (fun i j h ↦ hx.2.2.2 _ _ (sep i j h)) u v hu hv
end
end Aperanton.WilsonFifthRun4D
