import Aperanton.TheExcludedIntervalAndTheFiniteDepthCostOfTheWilsonWallComparison4D

/-!
# The signed cost of conditioning one paired Wilson wall on the next

Use the actual tilt without a time change or a change of starting pins.
Subtract the lost conditional variance before summing in radius. This
gives a smaller price than the finite-depth return comparison. No sign
is imposed on the individual differences or on their sum.
-/

namespace Aperanton.WilsonNextWall4D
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

def nextAt (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T Z : Finset L) :=
  let f := wallSignal β t Y u T
  cost2 β t Y u (redraw β t Y Z u f)

def nextAmount (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T Z : Finset L) :=
  ∫ t in (0:ℝ)..1, nextAt β t Y u T Z

theorem next_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T Z : Finset L) :
    IntervalIntegrable (fun t ↦ nextAt β t Y u T Z) volume 0 1 := by
  have h : regular (fun t ↦ redraw β t Y Z u (wallSignal β t Y u T)) :=
    regular_read β hc u Z (f := fun t ↦ wallSignal β t Y u T)
      (signal_ct β hc u T (t := fun z : I₁ × Ω ↦ (z.1:ℝ))
        (continuous_subtype_val.comp continuous_fst) continuous_snd)
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  unfold regular at h
  let g := fun t ↦ redraw β t Y Z u (wallSignal β t Y u T)
  exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ g t V * g t V) (h.mul h)

theorem signed_balance (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hh : Bridges β Y u T Z) :
    let f := wallSignal β t Y u T
    let g := wallSignal β t Y u Z
    let z := redraw β t Y Z u f
    cost2 β t Y u (fun V ↦ f V - z V) = wallEnergy β t Y u T - nextAt β t Y u T Z ∧
    cost2 β t Y u (fun V ↦ g V - z V) =
      wallEnergy β t Y u Z - 2 * wallEnergy β t Y u T + nextAt β t Y u T Z := by
  intro f g z
  have hf : Continuous f := wallSignal_cont β t hc u _
  have hg : Continuous g := wallSignal_cont β t hc u _
  have hz : Continuous z := redraw_cont β t hc hf Z u
  have h₁ : pairing β t Y u f z = pairing β t Y u z z := paired_redraw β t hc u Z hf hf
  have h₂ : pairing β t Y u g z = wallEnergy β t Y u T := by
    unfold z
    rw [pull β t hc u Z hg hf (signal_fixed β t Y u (Finset.Subset.refl _) u),
      WilsonWallNeighborhood4D.flip]
    exact hh.2 t
  have h₃ : pairing β t Y u f f = wallEnergy β t Y u T := by simp [pairing,wallEnergy,f,sq]
  have h₄ : pairing β t Y u g g = wallEnergy β t Y u Z := by simp [pairing,wallEnergy,g,sq]
  change _ = _ - pairing β t Y u z z ∧ _ = _ - _ + pairing β t Y u z z
  unfold cost2
  constructor
  · rw [sub_left β t (h := fun V ↦ f V - z V) hc u hf hz (hf.sub hz),sub_right β t hc u hf hz hf,
      sub_right β t hc u hf hz hz,WilsonWallNeighborhood4D.flip β t Y u z f,h₁,h₃]
    ring
  rw [sub_left β t (h := fun V ↦ g V - z V) hc u hg hz (hg.sub hz),sub_right β t hc u hg hz hg,
    sub_right β t hc u hg hz hz,WilsonWallNeighborhood4D.flip β t Y u z g,h₂,h₄]
  ring

theorem loss_sandwich (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hh : Bridges β Y u T Z) :
    let I := amount β Y u
    let L₀ := I T - nextAmount β Y u T Z
    0 ≤ L₀ ∧ L₀ ≤ I Z - I T := by
  intro I L₀
  have h₁ := energy_time β hc u T
  have h₂ := energy_time β hc u Z
  have h₃ := next_time β hc u T Z
  have step (t : ℝ) : nextAt β t Y u T Z ≤ wallEnergy β t Y u T ∧
      2 * wallEnergy β t Y u T - wallEnergy β t Y u Z ≤ nextAt β t Y u T Z := by
    let f := wallSignal β t Y u T
    let g := wallSignal β t Y u Z
    let z := redraw β t Y Z u f
    have hf : Continuous f := wallSignal_cont β t hc u _
    have hg : Continuous g := wallSignal_cont β t hc u _
    have hz : Continuous z := redraw_cont β t hc hf Z u
    have pos (a : Ω → ℝ) (ha : Continuous a) : 0 ≤ cost2 β t Y u a := by
      have h := square_minorant β t hc u ha ha 0
      unfold cost2
      linarith only [h]
    obtain ⟨e₁,e₂⟩ := signed_balance β t hc hh
    have p₁ := pos (fun V ↦ f V - z V) (hf.sub hz)
    have p₂ := pos (fun V ↦ g V - z V) (hg.sub hz)
    rw [e₁] at p₁
    rw [e₂] at p₂
    exact ⟨sub_nonneg.mp p₁,by linarith only [p₂]⟩
  have h := intervalIntegral.integral_mono_on zero_le_one ((h₁.const_mul 2).sub h₂) h₃
    (fun t _ ↦ (step t).2)
  rw [intervalIntegral.integral_sub (h₁.const_mul 2) h₂,intervalIntegral.integral_const_mul] at h
  change 2 * I T - I Z ≤ nextAmount β Y u T Z at h
  exact ⟨sub_nonneg.mpr (intervalIntegral.integral_mono_on zero_le_one h₃ h₁
    (fun t _ ↦ (step t).1)),by unfold L₀; linarith only [h]⟩

theorem compare_one (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hh : Bridges β Y u T Z)
    {B : Fin 19 → Finset L} (hs : ∀ d, B d ⊆ T) :
    2 * nextAt β t Y u T Z - wallEnergy β t Y u T ≤ traceAt β t Y u T B 1 := by
  let f := wallSignal β t Y u T
  let z := redraw β t Y Z u f
  have hf : Continuous f := wallSignal_cont β t hc u _
  have hz : Continuous z := redraw_cont β t hc hf Z u
  have h (d) : pairing β t Y u z z ≤
      pairing β t Y u f (redraw β t Y (Finset.univ \ B d) u f) := by
    let A := Finset.univ \ B d
    have ha : Z ⊆ A := fun l h ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun e ↦ hh.1 l h (hs d e)⟩
    have hfix : ∀ U V, z (fill (fasten A u U) V) = z U := by
      apply fixed_by
      intro U V h
      have e : fasten Z u U = fasten Z u V := by
        funext l
        by_cases hl : l ∈ Z
        · simp only [fasten,ite_eq_left hl,h l (ha hl)]
        simp [fasten,hl]
      simp only [z,redraw,e]
    have hl := square_minorant β t hc u hz (redraw_cont β t hc hf A u) 1
    rw [pull β t hc u A hz hf hfix,WilsonWallNeighborhood4D.flip β t Y u z f] at hl
    have he : pairing β t Y u f z = pairing β t Y u z z := paired_redraw β t hc u Z hf hf
    rw [he] at hl
    rw [paired_redraw β t hc u _ hf hf]
    unfold A at hl
    linarith only [hl]
  have h₁ : nextAt β t Y u T Z ≤ pairing β t Y u f (shellOp β t Y u T B f) := by
    rw [op_pair β t hc u T B hf hf (signal_fixed β t Y u (Finset.Subset.refl _) u)]
    refine le_trans (b := (1 / 19:ℝ) * ∑ _ : Fin 19, pairing β t Y u z z) ?_
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ h d) (by norm_num))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change pairing β t Y u z z ≤ _
    norm_num
    linarith
  have e : pairing β t Y u f f = wallEnergy β t Y u T := by simp [pairing,wallEnergy,f,sq]
  have h₂ := square_minorant β t hc u hf (op_ct β t hc u T B hf) 1
  rw [e] at h₂
  change _ ≤ pairing β t Y u (shellOp β t Y u T B f) (shellOp β t Y u T B f)
  linarith only [h₁,h₂]

theorem compare_mean (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hh : Bridges β Y u T Z)
    {B : Fin 19 → Finset L} (hs : ∀ d, B d ⊆ T) :
    2 * nextAmount β Y u T Z - amount β Y u T ≤ returns β Y u T B 1 := by
  have h₁ := next_time β hc u T Z
  have h₂ := energy_time β hc u T
  have h := intervalIntegral.integral_mono_on zero_le_one ((h₁.const_mul 2).sub h₂)
    (trace_time β hc u T B 1) (fun t _ ↦ compare_one β t hc hh hs)
  rw [intervalIntegral.integral_sub (h₁.const_mul 2) h₂,intervalIntegral.integral_const_mul] at h
  exact h

def net (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T Z : Finset L) (k : ℕ) :=
  slice5 k * amount β Y u T - weight6 k * (amount β Y u T - nextAmount β Y u T Z)

def signed (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (J : ℕ) :=
  ∑ i ∈ Finset.range J, net β Y u (T i) (T (i + 1)) (J - (i + 1))

theorem before_late (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hh : Bridges β Y u T Z)
    {B : Fin 19 → Finset L} (hs : ∀ d, B d ⊆ T) (k : ℕ) :
    net β Y u T Z k ≤ slice5 k * returns β Y u T B (horizon k) := by
  let H := returns β Y u T B
  let A := amount β Y u T
  let C := nextAmount β Y u T Z
  have hz : 0 ≤ A - C := (loss_sandwich β hc hh).1
  have he : H 0 = A := (first_step β hc hh hs 1 zero_le_one).1
  have h₁ : 2 * C - A ≤ H 1 := compare_mean β hc hh hs
  have hd (j : ℕ) : 2 * (C - A) ≤ H (j + 1) - H j := by
    induction j with
    | zero => linarith only [he,h₁]
    | succ j ih =>
      have ht := trace_step β hc u T B j 1
      change 1 * H (j + 1) - 1 * (1 * H j) ≤ H (j + 2) - 1 * H (j + 1) at ht
      linarith only [ht,ih]
  have hb := Finset.sum_le_sum (s := Finset.range (horizon k)) (fun j _ ↦ hd j)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub,he] at hb
  change slice5 k * A - weight6 k * (A - C) ≤ slice5 k * H (horizon k)
  linarith only [mul_le_mul_of_nonneg_left hb (by unfold slice5; positivity : 0 ≤ slice5 k),
    mul_le_mul_of_nonneg_right (weight_step k).2 hz]

theorem beats_returns (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ)
    (hh : ∀ i < J, Bridges β Y u (T i) (T (i + 1)))
    (hs : ∀ i < J, ∀ d, B i d ⊆ T i) :
    signed β Y u T J ≤ delayed β Y u T B J :=
  Finset.sum_le_sum fun i hi ↦ before_late β hc (hh i (Finset.mem_range.mp hi))
    (hs i (Finset.mem_range.mp hi)) _

theorem telescoped (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (J : ℕ)
    (hh : ∀ i < J, Bridges β Y u (T i) (T (i + 1))) :
    weight6 J * amount β Y u (T 0) ≤ weight6 0 * amount β Y u (T J) +
      signed β Y u T J := by
  let F := fun i ↦ -(weight6 (J - i) * amount β Y u (T i))
  have hi (i : ℕ) (e : i ∈ Finset.range J) :
      F (i + 1) - F i ≤ net β Y u (T i) (T (i + 1)) (J - (i + 1)) := by
    have he := Finset.mem_range.mp e
    have hz := (loss_sandwich β hc (hh i he)).2
    unfold F net
    rw [show J - i = J - (i + 1) + 1 by omega,(weight_step _).1]
    linarith only [mul_le_mul_of_nonneg_left hz
      (by unfold weight6; positivity : 0 ≤ weight6 (J - (i + 1)))]
  have h := Finset.sum_le_sum hi
  rw [Finset.sum_range_sub F] at h
  unfold F at h
  rw [Nat.sub_self,Nat.sub_zero] at h
  unfold signed
  linarith only [h]


theorem five_direct (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L)
    {R D J : ℕ} (hd : 4 * D + J ≤ R / 32)
    (hh : ∀ i j, i < j → j ≤ R / 32 → Bridges β Y u (T i) (T j)) :
    let T' := fun i ↦ T (4 * D + i)
    weight6 J * allEnds β q Y u (fun i ↦ T (i * D)) ≤
      2 * (weight6 0 * amount β Y u (T' J) + signed β Y u T' J) := by
  intro T'
  have ht := telescoped β hc u T' J
    (fun i hi ↦ hh (4 * D + i) (4 * D + (i + 1)) (by omega) (by omega))
  have hf : allEnds β q Y u (fun i ↦ T (i * D)) ≤ 2 * amount β Y u (T' 0) := by
    have hz : 0 ≤ amount β Y u (T' 0) :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ wall_nonneg β t hc u _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (five_weights hq hq') hz)
    rw [Finset.sum_mul]
    unfold allEnds SignedOrderWilson4D.total
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _)
    have h := (two_sides β hc u (T (i * D))).1
    rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y u (T (i * D))),
      sub_self,sub_zero] at h
    have hle : i * D ≤ 4 * D := Nat.mul_le_mul_right D (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    refine h.trans ?_
    change amount β Y u (T (i * D)) ≤ amount β Y u (T (4 * D))
    rcases hle.eq_or_lt with e|e
    · rw [e]
    exact amount_order β hc (hh _ _ e (by omega))
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ weight6 J by
    unfold weight6; positivity),ht]


theorem physical_signed {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    (
      let Z := source β R c b σ x
      let T := joined x R
      weight6 J * allEnds β q Z blank (fun i ↦ T (i * D)) ≤ ε / 4 * n * weight6 J +
        2 * signed β Z blank (fun i ↦ T (4 * D + i)) J) ∧
    (∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let U := ∑ j, signed β (Z j) (u j) (fun i ↦ rim (x j) R (4 * D + i)) J
    weight6 J * A ≤ ε / 4 * n * weight6 J + 2 * U ∧
    weight6 J * C ≤ ε * n * weight6 J + 6 * U) := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_ends (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    terminal_share (M₁ := M₁) hℓ hδ hb hd ht hK D c (show 0 < ε / 8 by positivity),
    eventually_ge_atTop (256 + 160 * D)] with m hm hx he hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hqR : q * R ≤ 1 := hm.1
  have hq' : q ≤ 1 / 2 := by
    have ha : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
    linarith only [hqR,mul_le_mul_of_nonneg_left ha hq]
  refine ⟨hqR,by unfold J; omega,?_⟩
  have he' : weight6 0 * scalePrice β R c ≤ ε / 8 * weight6 J := he
  have hw : 0 ≤ weight6 0 := by unfold weight6; positivity
  have hw' : 0 ≤ weight6 J := by unfold weight6; positivity
  have hj : 4 * D + J ≤ R / 32 := by unfold J; omega
  have hM : R / 2 < M₂ := hx.2.2.1
  intro n b σ x sep
  constructor
  · intro Z T
    have hp : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
      fun i j e ↦ hx.2.2.2 _ _ (sep i j e)
    have hw₁ := five_direct β hq hq' (source_cont β R c b σ x) blank T hj
      (fun _ _ hl hu ↦ joint_bridge β hr c b σ x hp hl hu)
    have hm₁ := torus_top β hr hM c b σ x (T (4 * D + J))
    refine hw₁.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hm₁ hw,
      mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) n)]
  intro u v hu hv E hE Y Z A C U
  have hc : C ≤ 3 * A + ε * n / 4 := (hm.2 n b σ x sep u v hu hv E hE).1
  have hs (j) :
      weight6 J * allEnds β q (Z j) (u j) (nearPair (x j) R D) ≤
      ε / 4 * weight6 J + 2 * signed β (Z j) (u j) (fun i ↦ rim (x j) R (4 * D + i)) J := by
    have hz : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
    have h₁ := five_direct β hq hq' hz (u j) (rim (x j) R) hj
      (fun _ _ hl he ↦ held_bridge β hr c (b j) (σ j) (x j) (hu j) (hv j) hl he)
    have h₂ : nearPair (x j) R D = fun i ↦ rim (x j) R (i * D) := by
      funext i
      ext l
      simp [nearPair,rim]
    rw [h₂]
    refine h₁.trans ?_
    have h₃ := held_top β hr hM c (b j) (σ j) (x j) (hu j) (hv j) hj
    change amount β (Z j) (u j) (rim (x j) R (4 * D + J)) ≤ scalePrice β R c at h₃
    linarith only [mul_le_mul_of_nonneg_left h₃ hw,he']
  have ha : weight6 J * A ≤ ε / 4 * n * weight6 J + 2 * U := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hs j
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hsum
    exact hsum.trans_eq (by unfold U;ring)
  exact ⟨ha,by linarith only [ha,mul_le_mul_of_nonneg_left hc hw']⟩


/-- A necessary test on the actual signed correlations, also when the
color refresh is not a product of its individual links. -/
theorem one_band (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hs : FreeShell Y u T)
    (hz : Bridges β Y u T Z) {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let I := amount β Y u
    (2 * r - r^2) * I T - 2 * (I T - nextAmount β Y u T Z) ≤
      (2 * r - r^2) * μ.real {x | WilsonReturnBand4D.gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ r} := by
  intro I
  let A := {x : I₁ | (x:ℝ) ≤ r}
  let a := 2 * r - r^2
  have ha : MeasurableSet A := (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hp : 0 ≤ a := by unfold a; nlinarith only [hr,hr']
  have h (x : I₁) :
      WilsonReturnBand4D.moment x 1 ≤
        (1 - a) * WilsonReturnBand4D.moment x 0 + a * A.indicator (1 : I₁ → ℝ) x := by
    simp only [WilsonReturnBand4D.moment,mul_zero,mul_one,pow_zero]
    by_cases e : x ∈ A
    · rw [Set.indicator_of_mem e,Pi.one_apply]
      nlinarith only [x.property.1,x.property.2]
    rw [Set.indicator_of_notMem e]
    have h₁ : r < (x:ℝ) := lt_of_not_ge e
    unfold a
    nlinarith only [h₁,x.property.2,hr']
  have hu : returns β Y u T B 1 ≤ (1 - a) * returns β Y u T B 0 + a * μ.real A := by
    have hi (k : ℕ) : Integrable (fun x : I₁ ↦ WilsonReturnBand4D.moment x k) μ :=
      integrable_cont (show Continuous (fun x : I₁ ↦ WilsonReturnBand4D.moment x k) from
        (continuous_const.sub continuous_subtype_val).pow _)
    have he : Integrable (A.indicator (1 : I₁ → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator ha
    rw [hm,hm,← integral_indicator_one ha,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi 0).const_mul (1 - a)) (he.const_mul a)]
    exact integral_mono (hi 1)
      (((hi 0).const_mul (1 - a)).add (he.const_mul a)) h
  have he : A ⊆
      {x : I₁ | (x:ℝ) ≤ WilsonReturnBand4D.gap β T / 2} ∪
      {x : I₁ | WilsonReturnBand4D.gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ r} := by
    intro x hx
    exact (le_or_gt (x:ℝ) (WilsonReturnBand4D.gap β T / 2)).imp id (fun h ↦ ⟨h,hx⟩)
  have h₁ := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [excluded β hc hs hv μ hm,zero_add] at h₁
  have h₀ := (first_step β hc hz hv.1 1 zero_le_one).1
  have hl := compare_mean β hc hz hv.1
  rw [h₀] at hu
  change a * amount β Y u T - 2 * (amount β Y u T - nextAmount β Y u T Z) ≤ a * _
  linarith only [hu,hl,mul_le_mul_of_nonneg_left h₁ hp]

def width (k : ℕ) : ℝ := 12 / ((k:ℝ) + 12)

theorem width_eq (k : ℕ) :
    0 < width k ∧ width k ≤ 1 ∧ weight6 k * width k = 2 * slice5 k := by
  unfold width
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  unfold weight6 slice5
  field_simp
  ring

theorem one_width (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hs : FreeShell Y u T)
    (hz : Bridges β Y u T Z) {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ)
    (k : ℕ) :
    net β Y u T Z k ≤ slice5 k *
      μ.real {x | WilsonReturnBand4D.gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ width k} := by
  obtain ⟨hp,hu,he⟩ := width_eq k
  have ha : 0 < 2 * width k - width k^2 := by
    linarith only [hp,mul_nonneg hp.le (sub_nonneg.mpr hu)]
  have hl := (loss_sandwich β hc hz).1
  have h := one_band β hc hs hz hv μ hm hp.le hu
  have h₁ : 2 * slice5 k ≤ weight6 k * (2 * width k - width k^2) := by
    rw [← he]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold weight6; positivity)
    linarith only [mul_nonneg hp.le (sub_nonneg.mpr hu)]
  apply le_of_mul_le_mul_left _ ha
  unfold net
  linarith only [mul_le_mul_of_nonneg_left h (by unfold slice5; positivity : 0 ≤ slice5 k),
    mul_le_mul_of_nonneg_right h₁ hl]

def fixedCost : ℝ := 6 * 17^5

theorem fifth (k : ℕ) : slice5 k * width k ^ 5 ≤ fixedCost := by
  have hs : slice5 k ≤ 6 * ((k:ℝ) + 17)^5 := by
    apply sub_nonneg.mp
    unfold slice5
    ring_nf
    positivity
  have he : ((k:ℝ) + 17) * width k ≤ 17 := by
    unfold width
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hp := (width_eq k).1
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ width k ^ 5)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 5) (by norm_num)

theorem plateau_price {C : ℝ} (hC : 0 ≤ C) (R k : ℕ) :
    slice5 k * (C * (1 + ((R:ℝ) * width k)^5)) ≤
      C * slice5 k + fixedCost * C * (R:ℝ)^5 := by
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (fifth k)
    (show 0 ≤ C * (R:ℝ)^5 by positivity)]

def Allowance (β : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (J : ℕ) (C : ℝ) : Prop :=
  ∀ i < J, let k := J - (i + 1)
           net β Y u (T i) (T (i + 1)) k ≤ slice5 k * (C * (1 + ((R:ℝ) * width k)^5))

/-- A single spectral width per shell suffices. All measures in this
hypothesis must reproduce the returns of the same normalized experiment. -/
theorem from_plateau (β : ℝ) (R : ℕ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (J : ℕ) (C : ℝ)
    (hs : ∀ i < J, FreeShell Y u (T i))
    (hh : ∀ i < J, Bridges β Y u (T i) (T (i + 1)))
    (hl : ∀ i < J, ∃ (B : Fin 19 → Finset L) (μ : Measure I₁), IsFiniteMeasure μ ∧
      Covers (T i) B ∧ Represents (returns β Y u (T i) B) μ ∧
        ∀ r : ℝ, r = width (J - (i + 1)) →
          μ.real {x | WilsonReturnBand4D.gap β (T i) / 2 < (x:ℝ) ∧ (x:ℝ) ≤ r} ≤
            C * (1 + ((R:ℝ) * r)^5)) :
    Allowance β R Y u T J C := by
  intro i hi
  obtain ⟨B,μ,hμ,hv,hm,h⟩ := hl i hi
  exact (one_width β hc (hs i hi) (hh i hi) hv μ hm _).trans
    (mul_le_mul_of_nonneg_left (h _ rfl) (by unfold slice5; positivity))

def normPrice : ℝ := 1 + fixedCost * 64^5

theorem sum_allowance (β : ℝ) {R : ℕ} (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    {J : ℕ} (hr : R ≤ 64 * J) {C : ℝ} (hp : 0 ≤ C) (h : Allowance β R Y u T J C) :
    signed β Y u T J ≤ normPrice * C * weight6 J := by
  have hw : (J:ℝ)^6 ≤ weight6 J := by
    unfold weight6
    apply sub_nonneg.mp
    ring_nf
    positivity
  have h₁ : (R:ℝ)^5 * J ≤ 64^5 * weight6 J := by
    have he : (R:ℝ) ≤ 64 * J := by exact_mod_cast hr
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 5)
      (Nat.cast_nonneg J)).trans ?_
    rw [mul_pow,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  have hu (i : ℕ) (hi : i ∈ Finset.range J) :
      net β Y u (T i) (T (i + 1)) (J - (i + 1)) ≤
        slice5 (J - (i + 1)) * C + fixedCost * C * (R:ℝ)^5 := by
    refine (h i (Finset.mem_range.mp hi)).trans ?_
    simpa only [mul_comm C (slice5 _)] using plateau_price hp R (J - (i + 1))
  have hd := Finset.sum_le_sum hu
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hd
  change signed β Y u T J ≤ raw J (fun _ ↦ C) + J * (fixedCost * C * (R:ℝ)^5) at hd
  rw [raw_const] at hd
  unfold normPrice
  linarith only [hd,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ fixedCost * C by unfold fixedCost; positivity),
    mul_nonneg hp (show 0 ≤ weight6 0 by unfold weight6; positivity)]

/-- The claimed uniform price still requires the respective allowance.
The parameters D and P precede both the amplitude and the cutoff. -/
theorem physical_plateau {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    (
      let Z := source β R c b σ x
      let T := joined x R
      ∀ L₀ : ℝ, 0 ≤ L₀ → Allowance β R Z blank (fun i ↦ T (4 * D + i)) J (L₀ * n) →
        allEnds β q Z blank (fun i ↦ T (i * D)) ≤ (ε / 4 + 2 * normPrice * L₀) * n) ∧
    (∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    ∀ L₀ : ℝ, 0 ≤ L₀ →
      (∀ j, Allowance β R (Z j) (u j) (fun i ↦ rim (x j) R (4 * D + i)) J L₀) →
        A ≤ (ε / 4 + 2 * normPrice * L₀) * n ∧
        C ≤ (ε + 6 * normPrice * L₀) * n) := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_signed (M₁ := M₁) hℓ hδ hb hd ht hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 * D + 256)] with m hm hx hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : R ≤ 64 * J := by unfold J; omega
  have hw : 0 < weight6 J := by unfold weight6; positivity
  refine ⟨hm.1,hm.2.1,?_⟩
  intro n b σ x sep
  obtain ⟨h₁,h₂⟩ := hm.2.2 n b σ x sep
  constructor
  · intro Z T L₀ hp ht₁
    have hd := sum_allowance β Z blank (fun i ↦ T (4 * D + i)) hr
      (mul_nonneg hp (Nat.cast_nonneg n)) ht₁
    change weight6 J * allEnds β q Z blank (fun i ↦ T (i * D)) ≤ ε / 4 * n * weight6 J +
      2 * signed β Z blank (fun i ↦ T (4 * D + i)) J at h₁
    apply le_of_mul_le_mul_left _ hw
    linarith only [h₁,hd]
  intro u v hu hv E hE Y Z A C L₀ hp ht₁
  let U := fun j ↦ signed β (Z j) (u j) (fun i ↦ rim (x j) R (4 * D + i)) J
  have ha : weight6 J * A ≤ ε / 4 * n * weight6 J + 2 * ∑ j, U j ∧
      weight6 J * C ≤ ε * n * weight6 J + 6 * ∑ j, U j := h₂ u v hu hv E hE
  have hd (j) : U j ≤ normPrice * L₀ * weight6 J :=
    sum_allowance β (Z j) (u j) _ hr hp (ht₁ j)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hd j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  constructor
  · apply le_of_mul_le_mul_left _ hw
    linarith only [ha.1,hs]
  apply le_of_mul_le_mul_left _ hw
  linarith only [ha.2,hs]

end
end Aperanton.WilsonNextWall4D
