import Aperanton.TheTotalVariationOfTheNormalizedWilsonRecordsAcrossAllFivePasses4D

/-!
# Absorbing the variation of the first four Wilson walls

Use the same square energy that is being priced to pay the variation.
This increases the admissible fall at the first four walls without
using the pressure of the full source. The fifth wall uses the
shortened clock once. Large uncompensated falls remain to be bounded.
-/

namespace Aperanton.WilsonWallAbsorption4D

open Aperanton.WilsonRecordSweep4D
open Aperanton.WilsonFastRecords4D
open Aperanton.WilsonPairedRecords4D
open Aperanton.WilsonRecordChange4D
open Aperanton.WilsonPriceTransport4D (creditScale)
open Aperanton.WilsonCommonPredictions4D (slice slice_bounds current_mono)
open Aperanton.WilsonFifthRun4D (choose_run)
open Aperanton.WilsonFifthTime4D
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonFourShell4D (scale_uniform)
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonPriceTransport4D (inward outward)
open Aperanton.WilsonPeak4D
open Aperanton.WilsonInnerRecord4D (localHead shell outer inside_rim outer_screen
  edge edge_cont mix)
open Aperanton.WilsonNextWall4D
open Aperanton.WilsonWallCutoff4D
open Aperanton.WilsonReturnBand4D
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.WilsonPinnedFlux4D
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonTiltOriginCheck4D hiding rise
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

variable {n : ℕ}

variable {R d : ℕ} {β q a e H : ℝ} {c : Bool → ℝ}
local notation "π₂" => Measure.prod (linkHaar4D G (cube4 M)) (linkHaar4D G (cube4 M))

variable {r K : ℝ}

theorem self_price (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) (hf : ∀ l ∈ T, u l = none)
    {w b N : ℝ} (hw : 0 < w) (hs : b ^ 2 ≤ N * w) :
    2 * b * (∫ V, envelope β Y u T V ∂π₀) ≤
      2 * b + (w * windowEnergy β 0 1 Y u T + N) := by
  have h (t : ℝ) : 2 * b * (∫ V, traffic β t Y u T V ∂π₀) ≤
      w * wallEnergy β t Y u T + N := by
    let p := density β t Y u T
    let g := wallSignal β t Y u T
    have hc : Continuous p := density_path β hy u T continuous_const continuous_id'
    have hg : Continuous g := signal_ct β hy u T continuous_const continuous_id'
    have hi : Integrable (fun V ↦ traffic β t Y u T V) π₀ := integrable_cont (hc.mul hg.abs)
    have hj : Integrable (fun V ↦ p V * g V ^ 2) π₀ := integrable_cont (hc.mul (hg.pow 2))
    have hk : Integrable p π₀ := integrable_cont hc
    have he : wallEnergy β t Y u T = ∫ V, p V * g V ^ 2 ∂π₀ :=
      density_test β t hy (hg.pow 2) u T hf (fun V W ↦
        congrArg (· ^ 2) (signal_fixed β t Y u (Finset.Subset.refl T) u V W))
    have hm : (∫ V, p V ∂π₀) = 1 := density_one β t hy u T hf
    have ho := integral_mono (hi.const_mul (2*b)) ((hj.const_mul w).add (hk.const_mul N))
      (fun V ↦ by
        have hn : 0 ≤ p V := (Real.exp_pos _).le
        have hx : 2*b*|g V| ≤ w * g V ^ 2 + N := by
          apply le_of_mul_le_mul_left _ hw
          nlinarith only [hs,sq_nonneg (w*|g V|-b),
            congrArg (fun x ↦ w^2 * x) (sq_abs (g V))]
        change 2*b*(p V * |g V|) ≤ w*(p V * g V ^ 2)+N*p V
        linarith only [mul_le_mul_of_nonneg_left hx hn])
    simp only [Pi.add_apply] at ho
    rw [integral_const_mul, integral_add (hj.const_mul w) (hk.const_mul N),
      integral_const_mul,integral_const_mul,hm,mul_one,← he] at ho
    exact ho
  obtain ⟨_,hc,he⟩ := traffic_swap β hy u T
  have hj := energy_time β hy u T
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one hc
  have hk : IntervalIntegrable (fun _ ↦ N) volume (0 : ℝ) 1 := intervalIntegrable_const
  have ho := intervalIntegral.integral_mono_on zero_le_one (hi.const_mul (2*b))
    ((hj.const_mul w).add hk) (fun t _ ↦ h t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hj.const_mul w) hk,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul] at ho
  rw [he,density_one β 0 hy u T hf,mul_add,mul_one]
  exact add_le_add le_rfl ho

def threshold (N w : ℝ) := min N (Real.sqrt (N*w))

theorem absorb (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) (hf : ∀ l ∈ T, u l = none)
    {w N : ℝ} (hw : 0 < w) (hn : 0 ≤ N) :
    let A := w * windowEnergy β 0 1 Y u T
    let B := dueAt β 1 w (threshold N w) Y u T
    B ≤ A ∧ A ≤ 2 * B + 3 * N := by
  intro A B
  have ht : 0 ≤ threshold N w := le_min hn (Real.sqrt_nonneg _)
  have hh : threshold N w ^ 2 ≤ N * w :=
    (pow_le_pow_left₀ ht (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (mul_nonneg hn hw.le))
  have hp := self_price β hy u T hf hw hh
  obtain ⟨h₁,h₂⟩ := cap_loss β zero_le_one hy u T hf w ht
  have hc : threshold N w ≤ N := min_le_left _ _
  unfold A B
  exact ⟨sub_nonneg.mp h₁,by linarith only [hp,h₂,hc]⟩

def charged (β q ε N : ℝ) (R : ℕ) (c : Bool → ℝ)
    (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) :=
  (∑ i ∈ Finset.range 4, dueAt β 1 (q^i) (threshold (ε*N) (q^i)) Y u (T i)) +
    dueAt β (cutoff β q R) (q^4) (allowanceAt N ε (travel β R c)) Y u (T 4)

theorem both_sides (hb : 1 ≤ β) (hq : 0 < q) (hr : 128 ≤ R) (c : Bool → ℝ)
    {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (hf : ∀ i ≤ 4, ∀ l ∈ T i, u l = none)
    {N ε : ℝ} (hn : N = 0 ∨ 1 ≤ N) (he : 0 < ε)
    (hw : (∫ t in (0 : ℝ)..1, (t + floorTime β) * remaining β t Y u) ≤
      2 * WilsonLateTilt4D.cost c * β * (R : ℝ) ^ 4 * N) :
    let F := outstanding β q R Y u T
    let B := charged β q ε N R c Y u T
    B ≤ F ∧ F ≤ 2 * B + 14 * ε * N := by
  intro F B
  let b := allowanceAt N ε (travel β R c)
  have ht := travel_pos hb R c
  have hp : 0 ≤ b := by unfold b allowanceAt; split <;> positivity
  have hi (i : ℕ) (h : i ≤ 4) (a : ℝ) (ha : 0 ≤ a) :
      q^i * windowEnergy β 0 a Y u (T i) - dueAt β a (q^i) b Y u (T i) ∈
        Set.Icc (0 : ℝ) (ε*N) := by
    have h₁ := cap_loss β ha hy u (T i) (hf i h) (q^i) hp
    refine ⟨h₁.1,h₁.2.trans ?_⟩
    rcases hn with h₀ | h₀
    · simp [b,allowanceAt,h₀]
    refine (mul_le_mul_of_nonneg_left (cover_mass hb hr c hy u _ (hf i h) h₀ hw)
      hp).trans_eq ?_
    have nz := (zero_lt_one.trans_le h₀).ne'
    simp only [b,allowanceAt,ite_eq_right nz]
    field_simp
  have h₁ := hi 4 le_rfl (cutoff β q R) (by unfold cutoff; positivity)
  have hn₀ : 0 ≤ N := by rcases hn with h | h <;> linarith
  have ha : 0 ≤ cutoff β q R := by unfold cutoff; positivity
  have he₀ : 0 ≤ q^4 * windowEnergy β 0 (cutoff β q R) Y u (T 4) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ha
      (fun t _ ↦ wall_nonneg β t hy u _))
  let f := fun i ↦ q^i * windowEnergy β 0 1 Y u (T i)
  let g := fun i ↦ dueAt β 1 (q^i) (threshold (ε*N) (q^i)) Y u (T i)
  have h (i : ℕ) (h : i ∈ Finset.range 4) :
      g i ≤ f i ∧ f i ≤ 2 * g i + 3 * (ε*N) :=
    absorb β hy u _ (hf i (Finset.mem_range.mp h).le) (pow_pos hq i)
      (mul_nonneg he.le hn₀)
  have hl := Finset.sum_le_sum fun i hi ↦ (h i hi).1
  have hu := Finset.sum_le_sum fun i hi ↦ (h i hi).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at hu
  have ht' : wallPrice β q Y u 4 T =
      ∑ i ∈ Finset.range 4, q^i * windowEnergy β 0 1 Y u (T i) := by
    unfold wallPrice windowEnergy
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y u (T i)),
      sub_zero,sub_self]
  unfold F B outstanding charged
  rw [ht']
  refine ⟨add_le_add hl (sub_nonneg.mp h₁.1),?_⟩
  change (∑ i ∈ Finset.range 4, f i) + _ ≤
    2 * ((∑ i ∈ Finset.range 4, g i) + dueAt β _ _ b Y u (T 4)) + _
  norm_num at hu
  linarith only [hu,he₀,h₁.2]

theorem signed_price {A B J E : ℝ} (h₁ : B ≤ A ∧ A ≤ 2 * B + 14 * E)
    (h₂ : |A - J| ≤ 11 * E) : J ∈ Set.Icc (B - 11 * E) (2 * B + 25 * E) := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₂
  constructor <;> linarith only [h₁.1,h₁.2,h₃,h₄]

set_option maxHeartbeats 3000000 in
-- Compare the full signed Swift expression, including the four earlier
-- terms, before any further estimate of the sum over large falls.
theorem physical_threshold {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ) (N : ℕ), 0 < ε →
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let a₀ := cutoff β q R
    let s := factorTime c (ε/4) * baseTime β q R
    let r := speedScale β q ε R c
    0 < r ∧ N ≤ r * a₀ ∧ 0 < s ∧ s ≤ a₀ ∧ a₀ ≤ 1 ∧ 4 * D < R / 32 ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let S := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    let A := allEnds β q S blank T
    let F := outstanding β q R S blank T
    let J := shiftedPrice β q R S blank T
    let X := charged β q ε n R c S blank T
    (X ≤ F ∧ F ≤ 2 * X + 14 * (ε*n)) ∧
    (∀ d : Fin n → ℕ, (∀ j, 4*D ≤ d j ∧ d j ≤ R/32) →
    ∀ E : Fin n → Set ((Link4D (cube4 M₂) → G) × (Link4D (cube4 M₂) → G)),
      (∀ j, light β a₀ R S (localHead β R c (b j) (σ j) (x j)) blank
        (inward R (d j) (x j)) (scalePrice β R c) (E j)) →
    ∀ f : Fin n → (Link4D (cube4 M₂) → G) → ℝ, (∀ j, reference (f j)) →
      let L₀ := (wallPrice β q S blank 4 T +
        ∑ j, (swift β q a₀ r R (scalePrice β R c) S (localHead β R c (b j) (σ j) (x j)) blank
          (inward R (d j) (x j)) (f j) (E j) -
          correction β q a₀ S (localHead β R c (b j) (σ j) (x j)) blank
            (inward R (4*D) (x j)) (inward R (d j) (x j))))
      L₀ ∈ Set.Icc (X - 11 * (ε*n)) (2*X + 25 * (ε*n))) ∧
    |F-J| ≤ ε/4*n ∧ J ≤ 2*A + ε*n ∧ A ≤ J + ε*n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β S (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let U := ∑ j, outstanding β q R (Z j) (u j) (Ls j)
    let B := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let W := ∑ j, shiftedPrice β q R (Z j) (u j) (Ls j)
    let P' := fun j ↦ charged β q ε 1 R c (Z j) (u j) (Ls j)
    ((∑ j, P' j) ≤ U ∧ U ≤ 2 * (∑ j, P' j) + 14 * (ε*n)) ∧
    (∀ j, ∀ d : ℕ, 4*D ≤ d → d ≤ R/32 →
      ∀ E : Set ((Link4D (cube4 M₂) → G) × (Link4D (cube4 M₂) → G)),
      light β a₀ R (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
        (inward R d (x j)) (scalePrice β R c) E →
      ∀ f : (Link4D (cube4 M₂) → G) → ℝ, reference f →
      let I := ∫ t in (0:ℝ)..a₀, debitAt β (Z j) (u j) (edge β (u j) (v j))
        (outward R (4*D) (x j)) t
      let L₀ := (wallPrice β q (Z j) (u j) 4 (Ls j) +
        (swift β q a₀ r R (scalePrice β R c) (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
          (inward R d (x j)) f E - correction β q a₀ (Z j)
            (localHead β R c (b j) (σ j) (x j)) (u j) (inward R (4*D) (x j))
            (inward R d (x j)) - q^4 * I))
      0 ≤ I ∧ L₀ ∈ Set.Icc (P' j - 11 * ε) (2 * P' j + 25 * ε)) ∧
    |U-W| ≤ ε/4*n ∧ W ≤ 2*B + ε*n ∧ B ≤ W + ε*n ∧
    W ≤ 3 / 2 * C + ε*n ∧ C ≤ 3 / 2 * W + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_speed (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε N hε
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c ε N hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hβ.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (256 : ℕ)] with m hm hz hArc h₃ hm'
  intro R β M₂ q a₀ s r
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have hM : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hb' : 1 ≤ β := h₃
  have hp := zero_lt_one.trans_le hb'
  have hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1 :=
    small_arc hp.le (hArc _ (by positivity) le_rfl)
  obtain ⟨h₁,h₂,h₃',h₄,h₅,h₆,rest⟩ := hm
  refine ⟨h₁,h₂,h₃',h₄,h₅,h₆,?_⟩
  intro n b σ x sep S T A F J X
  have hr₀ : 0 < R := by omega
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨h₇,h₈,h₉,h₁₀,held⟩ := rest n b σ x sep
  have hx : X ≤ F ∧ F ≤ 2 * X + 14 * (ε*n) := by
    have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
      fun i j h' ↦ hz.2.2.2 _ _ (sep i j h')
    have hn : (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
      exact_mod_cast (show n = 0 ∨ 1 ≤ n by omega)
    rw [← mul_assoc (14 : ℝ)]
    exact both_sides hb' hq hR c (source_cont _ _ _ _ _ _) blank T
      (fun _ _ _ _ ↦ rfl) hn hε (joint_budget hb' hR hM hcap c b σ x hs)
  refine ⟨hx,?_,h₈,h₉,h₁₀,?_⟩
  · intro d hde E hE f hf L₀
    apply signed_price hx
    rw [← mul_assoc]
    exact h₇ d hde E hE f hf
  intro u v hu hv E hE Y Z Ls U B C W P'
  obtain ⟨h₁₁,h₁₂⟩ := held u v hu hv E hE
  let f := fun j ↦ outstanding β q R (Z j) (u j) (Ls j)
  have part (j : Fin n) : P' j ≤ f j ∧ f j ≤ 2 * P' j + 14 * ε := by
    have hs (i : ℕ) (hi : i ≤ 4) : ∀ l ∈ Ls j i, u j l = none := by
      have hh := (held_free β hR c (b j) (σ j) (x j) (hu j) (hv j)
        ((Nat.mul_le_mul_right D hi).trans_lt h₆)).1
      simpa only [Ls,nearPair,rim,one_mul] using hh
    have hz' : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) (u j) (v j)
    have hm' := both_sides hb' hq hR c hz' (u j) (Ls j) hs (N := 1) (Or.inr le_rfl)
      hε (by
        rw [mul_one]
        exact weighted_budget hb' hR hM hcap c (b j) (σ j) (x j) (hu j) (hv j))
    simpa only [mul_one] using hm'
  refine ⟨⟨Finset.sum_le_sum (fun j _ ↦ (part j).1),?_⟩,?_,h₁₂⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (part j).2
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_comm (n : ℝ),mul_assoc] at h
    exact h
  intro j d h₁₃ h₁₄ A' hA f' hf I L₀
  obtain ⟨hi,hl⟩ := h₁₁ j d h₁₃ h₁₄ A' hA f' hf
  exact ⟨hi,signed_price (part j) hl⟩

end
end Aperanton.WilsonWallAbsorption4D
