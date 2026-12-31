import Aperanton.TheCostLeftAfterEveryPairOfCompensatedWilsonShellAssignments4D

/-!
# Change of the signed current when the paired Wilson wall moves

Use the same outer law for both records. The effect of the other
origins on a given covariance is independent of the distance. The two
parts of the fixed-exterior clock obey the same identity, including
when their two records coincide. Only the individual conditional
mean differences are squared. No spatial decay is postulated.
-/

namespace Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonPriceTransport4D (inward outward)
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

variable {n : ℕ}

def Reads (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ)
    (T A : Finset L) : Prop :=
  (∀ t, redraw β t Y A u H = redraw β t H T u H) ∧
  ∀ U W, Y (fill (fasten A u U) W) - H (fill (fasten A u U) W) = Y U - H U

def shellCurrent (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ)
    (T : Finset L) (t : ℝ) :=
  covPath β Y u Set.univ (redraw β t H T u H) t

def foreignPart (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ) :=
  pairing β t Y u H (fun U ↦ Y U - H U) -
    average β t Y u H * (average β t Y u Y - average β t Y u H)

theorem separate (β t : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    {u : L → Option G} {T A : Finset L} (h : Reads β Y u H T A) :
    shellCurrent β Y u H T t =
      scatter β t Y u (redraw β t H T u H) + foreignPart β t Y u H := by
  let m := redraw β t H T u H
  have hm : Continuous m := redraw_cont β t hh hh T u
  have em : average β t Y u m = average β t Y u H := by
    unfold m
    rw [← h.1 t,move_through β t hy hh]
  have e₁ : pairing β t Y u m H = pairing β t Y u m m := by
    unfold m
    rw [← h.1 t,WilsonWallNeighborhood4D.flip β t Y u _ H]
    exact paired_redraw β t hy u A hh hh
  have e₂ := pull β t hy u A (hy.sub hh) hh h.2
  change pairing β t Y u (fun U ↦ Y U - H U) (redraw β t Y A u H) =
    pairing β t Y u (fun U ↦ Y U - H U) H at e₂
  rw [h.1 t,WilsonWallNeighborhood4D.flip β t Y u _ (redraw β t H T u H),
    WilsonWallNeighborhood4D.flip β t Y u _ H,sub_right β t hy u hy hh hm,e₁] at e₂
  change pairing β t Y u m Y - pairing β t Y u m m =
    pairing β t Y u H (fun U ↦ Y U - H U) at e₂
  unfold shellCurrent covPath scatter foreignPart
  simp only [Set.indicator_univ]
  change pairing β t Y u m Y - average β t Y u m * _ =
    average β t Y u (fun V ↦ m V ^ 2) - average β t Y u m ^ 2 + _
  rw [em,show average β t Y u (fun V ↦ m V ^ 2) = pairing β t Y u m m by
    simp only [pairing,sq],← e₂]
  ring

def stepSq (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ)
    (T Z : Finset L) (t : ℝ) :=
  let m := fun A ↦ redraw β t H A u H
  average β t Y u (fun U ↦ (m Z U - m T U)^2)

theorem step_eq (β t : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    {u : L → Option G} {T Z A C : Finset L} (ha : Reads β Y u H T A)
    (hc : Reads β Y u H Z C) (h : A ⊆ C) :
    shellCurrent β Y u H Z t = shellCurrent β Y u H T t + stepSq β Y u H T Z t := by
  let m := redraw β t H T u H
  let z := redraw β t H Z u H
  have hm : Continuous m := redraw_cont β t hh hh T u
  have hz : Continuous z := redraw_cont β t hh hh Z u
  have em : average β t Y u m = average β t Y u H := by
    unfold m
    rw [← ha.1 t,move_through β t hy hh]
  have ez : average β t Y u z = average β t Y u H := by
    unfold z
    rw [← hc.1 t,move_through β t hy hh]
  have hp : pairing β t Y u m z = pairing β t Y u m m := by
    unfold z
    rw [← hc.1 t]
    have fix : ∀ U V, m (fill (fasten C u U) V) = m U := by
      intro U V
      have eq : fasten A u (fill (fasten C u U) V) = fasten A u U := by
        funext l
        by_cases hl : l ∈ A
        · simp [fasten,fill,hl,h hl]
        simp [fasten,hl]
      unfold m
      rw [← ha.1 t]
      simp only [redraw,eq]
    rw [pull β t hy u C hm hh fix,WilsonWallNeighborhood4D.flip β t Y u m H]
    unfold m
    rw [← ha.1 t]
    exact paired_redraw β t hy u A hh hh
  have hs : stepSq β Y u H T Z t = pairing β t Y u z z - pairing β t Y u m m := by
    have e : stepSq β Y u H T Z t =
        pairing β t Y u (fun V ↦ z V - m V) (fun V ↦ z V - m V) := by
      simp only [stepSq,pairing,m,z,sq]
    rw [e,sub_left β t hy u (h := fun V ↦ z V - m V) hz hm (hz.sub hm),sub_right β t hy u hz hm hz,
      sub_right β t hy u hz hm hm,WilsonWallNeighborhood4D.flip β t Y u z m,hp]
    ring
  rw [separate β t hy hh hc,separate β t hy hh ha,hs]
  unfold scatter
  change average β t Y u (fun V ↦ z V ^ 2) - average β t Y u z ^ 2 + _ =
    average β t Y u (fun V ↦ m V ^ 2) - average β t Y u m ^ 2 + _ + _
  rw [em,ez]
  simp only [pairing,sq]
  ring

theorem along (β : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    (u : L → Option G) (T : Finset L) :
    IntervalIntegrable (shellCurrent β Y u H T) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  have h := regular_read β hh u T (f := fun _ ↦ H) (hh.comp continuous_snd)
  have k := fixed_parameter β hy (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ redraw β (t : ℝ) H T u H V * Y V) (h.mul (hy.comp continuous_snd))
  have l := fixed_parameter β hy (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t ↦ redraw β (t : ℝ) H T u H) h
  have r := fixed_parameter β hy (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun _ ↦ Y) (hy.comp continuous_snd)
  change Continuous (fun t : I₁ ↦ shellCurrent β Y u H T t)
  simp only [shellCurrent,covPath,Set.indicator_univ]
  exact k.sub (l.mul r)

def armCost (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ)
    (T Z : Finset L) :=
  ∫ t in (0 : ℝ)..1, stepSq β Y u H T Z t

theorem drift_nonneg (β : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    (u : L → Option G) (T Z : Finset L) :
    0 ≤ armCost β Y u H T Z := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  exact WilsonInnerRecord4D.square_pos β t hy u
    (f := fun V ↦ redraw β t H Z u H V - redraw β t H T u H V)
    ((redraw_cont β t hh hh _ _).sub (redraw_cont β t hh hh _ _))

theorem integrated (β : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    {u : L → Option G} {T Z A C : Finset L} (ha : Reads β Y u H T A)
    (hc : Reads β Y u H Z C) (h : A ⊆ C) :
    (∫ t in (0 : ℝ)..1, shellCurrent β Y u H Z t) =
      (∫ t in (0 : ℝ)..1, shellCurrent β Y u H T t) + armCost β Y u H T Z := by
  have e : stepSq β Y u H T Z = fun t ↦ shellCurrent β Y u H Z t - shellCurrent β Y u H T t := by
    funext t
    rw [step_eq β t hy hh ha hc h,add_sub_cancel_left]
  rw [armCost,e,intervalIntegral.integral_sub (along β hy hh u Z) (along β hy hh u T)]
  ring

/-- The record contains the full complement of the variable component.
Its measurable part of the exponent is removed on both sides of the ratio. -/
theorem read_of_screen (β : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    {u : L → Option G} {T A J : Finset L} (hj : screened J A) (ht : A \ J = T)
    (hi : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → H U = H V)
    (he : ∀ U V, Y (fill (fasten A u U) V) - H (fill (fasten A u U) V) = Y U - H U) :
    Reads β Y u H T A := by
  refine ⟨fun t ↦ ?_,he⟩
  rw [← ht]
  refine peel β t hy hh u hj (Finset.Subset.refl _) Finset.sdiff_subset hi ?_
  intro U
  exact ⟨Y U - H U,fun W ↦ by linarith only [he U W]⟩

theorem torus_reads (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) (j : Fin n) :
    Reads β (source β R c b σ x) blank (localHead β R c (b j) (σ j) (x j))
      (inward R d (x j)) (outer (x j) (3 * R / 5 - d)) := by
  obtain ⟨_,hi,hs,_⟩ := protected_core β hr hd c b σ x sep j
  obtain ⟨ha,he⟩ := outer_screen (x j) (3 * R / 5 - d)
  refine read_of_screen β (source_cont _ _ _ _ _ _) (source_cont _ _ _ _ _ _) ha he hi ?_
  intro U V
  obtain ⟨k,hk⟩ := hs U
  have hU : fill (fasten (outer (x j) (3 * R / 5 - d)) blank U) U = U := by
    funext l
    by_cases hl : l ∈ outer (x j) (3 * R / 5 - d) <;> simp [fill,fasten,blank,hl]
  have e := hk U
  rw [hU] at e
  rw [hk V,e]
  simp only [localHead,add_sub_cancel_left]

theorem held_reads (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    Reads β Y u (localHead β R c b σ x) (inward R d x) (outer x (3 * R / 5 - d)) ∧
    Reads β Y u (edge β u v) (outward R d x) (disk x (3 * R / 5 + d)) := by
  intro Y
  let i := 3 * R / 5 - d
  let j := 3 * R / 5 + d
  let S := localHead β R c b σ x
  let B := edge β u v
  have hi : R / 2 + 2 ≤ i := by unfold i; omega
  have hij : i ≤ j := by unfold i j; omega
  have hj : j ≤ 4 * R / 5 := by unfold j; omega
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hb : Continuous B := edge_cont β u v
  have hy : Continuous Y := mixed_cont β hs u v
  have hm (U : Ω) : Y U = S U + B U := mix β S u v U
  have miss (U W : Ω) (h : ∀ l ∉ outer x (i + 1), U l = W l) : S U = S W := by
    apply outside_fixed (· ∈ outer x (i + 1)) _ U W h
    intro l hl
    have h₀ := (Finset.mem_filter.mp hl).2
    exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
      (fun _ ↦ show R / 2 + 2 < torusInfDist M x l.1 by omega)).2
  obtain ⟨ho,hoe⟩ := outer_screen x i
  obtain ⟨hp,hpe⟩ := disk_screen x j
  constructor
  · refine read_of_screen β hy hs ho hoe miss ?_
    intro U W
    have hh : B (fill (fasten (outer x i) u U) W) = B U :=
      WilsonInnerRecord4D.edge_fixed β (hij.trans hj) hu hv U W
    rw [hm,hm U,hh,add_sub_cancel_left,add_sub_cancel_left]
  refine read_of_screen β hy hb hp hpe ?_ ?_
  · intro U W h
    have eq : fasten (outer x j) u U = fasten (outer x j) u W := by
      funext l
      by_cases hl : l ∈ outer x j
      · have h₀ := (Finset.mem_filter.mp hl).2
        have hn : l ∉ deep x j := fun hf ↦ (not_lt.mpr h₀) (Finset.mem_filter.mp hf).2
        simp [fasten,hl,h l hn]
      simp [fasten,hl]
    unfold B
    rw [← WilsonInnerRecord4D.edge_fixed β hj hu hv U 1,eq,
      WilsonInnerRecord4D.edge_fixed β hj hu hv W 1]
  intro U W
  have h : S (fill (fasten (disk x j) u U) W) = S U := by
    apply miss
    intro l hl
    have hl' : l ∈ disk x j := by
      simp only [outer,Finset.mem_filter,Finset.mem_univ,true_and] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    simp [fill,fasten,hl']
  rw [hm,hm U,h,add_sub_cancel_right,add_sub_cancel_right]

theorem nest (R : ℕ) {a d : ℕ} (had : a ≤ d) (x : Λ) :
    outer x (3 * R / 5 - a) ⊆ outer x (3 * R / 5 - d) ∧
    disk x (3 * R / 5 + a) ⊆ disk x (3 * R / 5 + d) := by
  constructor <;> intro l hl <;>
    have h := (Finset.mem_filter.mp hl).2 <;>
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

def coreMove (β : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (R a d : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) :=
  armCost β Y u (localHead β R c b σ x) (inward R a x) (inward R d x)

def rimMove (β : ℝ) (Y : Ω → ℝ) (u v : L → Option G)
    (R a d : ℕ) (x : Λ) :=
  armCost β Y u (edge β u v) (outward R a x) (outward R d x)

theorem torus_move (β : ℝ) {R a d : ℕ} (hr : 128 ≤ R) (had : a ≤ d) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    amount β Y blank (joined x R d) = amount β Y blank (joined x R a) +
      ∑ j, coreMove β Y blank R a d c (b j) (σ j) (x j) := by
  intro Y
  unfold Y
  rw [joint_current β hr hd c b σ x sep,joint_current β hr (had.trans hd) c b σ x sep,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integrated β (source_cont _ _ _ _ _ _) (source_cont _ _ _ _ _ _)
    (torus_reads β hr (had.trans hd) c b σ x sep j) (torus_reads β hr hd c b σ x sep j)
    (nest R had (x j)).1

theorem held_move (β : ℝ) {R a d : ℕ} (hr : 128 ≤ R) (had : a ≤ d) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    amount β Y u (rim x R d) = amount β Y u (rim x R a) +
      (coreMove β Y u R a d c b σ x + rimMove β Y u v R a d x) := by
  intro Y
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have h := held_reads β hr (had.trans hd) c b σ x hu hv
  have k := held_reads β hr hd c b σ x hu hv
  have h₁ := integrated β hy (source_cont _ _ _ _ _ _) h.1 k.1 (nest R had x).1
  have h₂ := integrated β hy (edge_cont _ _ _) h.2 k.2 (nest R had x).2
  unfold Y
  rw [held_current β hr hd c b σ x hu hv,held_current β hr (had.trans hd) c b σ x hu hv]
  exact (congrArg₂ (· + ·) h₁ h₂).trans (add_add_add_comm _ _ _ _)

def windowCurrent (β a b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ)
    (T : Finset L) :=
  ∫ t in a..b, shellCurrent β Y u H T t

def windowEnergy (β a b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ t in a..b, wallEnergy β t Y u T

def rise (β a b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ) :=
  average β b Y u H - average β a Y u H

theorem restrict_time {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) : IntervalIntegrable f volume a b := by
  apply h.mono_set
  rw [Set.uIcc_of_le hab,Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc ha hb

theorem account (β : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    {u : L → Option G} {T A : Finset L} (h : Reads β Y u H T A) :
    windowCurrent β a b Y u H T =
      rise β a b Y u H - ∫ t in a..b, debitAt β Y u H T t ∧
    windowCurrent β a b Y u H T ≤ rise β a b Y u H := by
  have p := (response β hy hh u h.1).1
  have e : (fun t ↦ average β t Y u (redraw β t H T u H)) =
      fun t ↦ average β t Y u H := by
    funext t
    rw [← h.1 t,move_through β t hy hh]
  rw [e] at p
  have hi := restrict_time ha hab hb (WilsonLocalDebit4D.debit_time β hy hh u T)
  have hj := restrict_time ha hab hb (along β hy hh u T)
  have hd (t : ℝ) : HasDerivAt (fun s ↦ average β s Y u H)
      (debitAt β Y u H T t + shellCurrent β Y u H T t) t := p t
  have h₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc a b) ↦ hd t) (hi.add hj)
  rw [intervalIntegral.integral_add hi hj] at h₀
  have hn : 0 ≤ ∫ t in a..b, debitAt β Y u H T t := by
    apply intervalIntegral.integral_nonneg hab
    intro t _
    have l := ordered_mean β t hy u (f := fun _ ↦ 0) continuous_const
      (vWall_cont β t hh u T) (fun V ↦ remaining_nonneg β t hh (fasten T u V))
    rwa [mean_on_fiber β t hy u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at l
  unfold windowCurrent rise
  constructor <;> linarith only [h₀,hn]

theorem total_account (β : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G) (T : Finset L) :
    windowEnergy β a b Y u T =
      rise β a b Y u Y - ∫ t in a..b, debitAt β Y u Y T t := by
  have e : debitAt β Y u Y T = fun t ↦ remaining β t Y u - wallEnergy β t Y u T :=
    funext fun t ↦ hidden β t hy u T
  have hi := (remaining_cont β hy u).intervalIntegrable (μ := volume) a b
  have hj := restrict_time ha hab hb (energy_time β hy u T)
  rw [e,intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hy t) hi]
  unfold windowEnergy rise
  ring

theorem joint_net (β : ℝ) {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    let H := fun j ↦ localHead β R c (b j) (σ j) (x j)
    windowEnergy β a w Y blank (joined x R d) =
      ∑ j, windowCurrent β a w Y blank (H j) (inward R d (x j)) := by
  intro Y H
  let A := fun j ↦ inward R d (x j)
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hh (j) : Continuous (H j) := source_cont _ _ _ _ _ _
  have hsum : Y = fun V ↦ ∑ j, H j V := by
    funext V
    simp [Y,H,localHead,source,amplitude]
  have he (t) : average β t Y blank Y = ∑ j, average β t Y blank (H j) :=
    (congrArg (average β t Y blank) hsum).trans (sum_mean β t hy blank hh Finset.univ)
  have e : debitAt β Y blank Y (joined x R d) =
      fun t ↦ ∑ j, debitAt β Y blank (H j) (A j) t := by
    funext t
    have l : vWall β t Y blank (joined x R d) =
        fun V ↦ ∑ j, vWall β t (H j) blank (A j) V :=
      funext fun V ↦ (joint_record β t hr hd c b σ x sep V).2
    unfold debitAt
    rw [l]
    exact sum_mean β t hy blank (F := fun j ↦ vWall β t (H j) blank (A j))
      (fun j ↦ vWall_cont β t (hh j) _ _) _
  rw [total_account β ha haw hw hy,e,intervalIntegral.integral_finsetSum
    (f := fun j ↦ debitAt β Y blank (H j) (A j))
    (fun j _ ↦ restrict_time ha haw hw (WilsonLocalDebit4D.debit_time β hy (hh j) blank (A j)))]
  unfold rise
  rw [he,he,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    (account β ha haw hw hy (hh j) (torus_reads β hr hd c b σ x sep j)).1.symm

theorem held_net (β : ℝ) {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    let H := localHead β R c b σ x
    let B := edge β u v
    windowEnergy β a w Y u (rim x R d) = windowCurrent β a w Y u H (inward R d x) +
      windowCurrent β a w Y u B (outward R d x) := by
  intro Y H B
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hh : Continuous H := source_cont _ _ _ _ _ _
  have he : Continuous B := edge_cont _ _ _
  have h := held_reads β hr hd c b σ x hu hv
  let A := inward R d x
  let Z := outward R d x
  have e : debitAt β Y u Y (rim x R d) =
      fun t ↦ debitAt β Y u H A t + debitAt β Y u B Z t := by
    funext t
    have l : vWall β t Y u (rim x R d) =
        fun V ↦ vWall β t H u A V + vWall β t B u Z V :=
      funext fun V ↦ held_record β t hr hd c b σ x hu hv V
    unfold debitAt
    rw [l]
    exact expectation_add β t hy u (vWall_cont β t hh _ _) (vWall_cont β t he _ _)
  rw [total_account β ha haw hw hy,e,intervalIntegral.integral_add
    (restrict_time ha haw hw (WilsonLocalDebit4D.debit_time β hy hh u A))
    (restrict_time ha haw hw (WilsonLocalDebit4D.debit_time β hy he u Z)),
    (account β ha haw hw hy hh h.1).1,(account β ha haw hw hy he h.2).1]
  have eq (t) : average β t Y u Y = average β t Y u H + average β t Y u B :=
    WilsonInnerRecord4D.center_sum β t hh u v
  unfold rise A Z
  rw [eq,eq]
  ring

/-- An endpoint estimate at a single core, with the entire complement
fixed. The comparison configuration need not be sampled from the
held law. -/
theorem pin_tube {β a : ℝ} (hb : 1 ≤ β) (ha : 0 ≤ a) (ha' : a ≤ 1)
    {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (V : Ω) :
    let H := localHead β R c b σ x
    a * (H V - average β a H u H) ≤ WilsonLateTilt4D.cost c * β * (R : ℝ)^4 := by
  intro H
  have hh : Continuous H := source_cont _ _ _ _ _ _
  have eq : H (fill u V) = H V := by
    apply outside_fixed (fun l ↦ 4 * R / 5 < torusInfDist M x l.1)
    · intro l hl
      exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
        (fun _ ↦ show R / 2 + 2 < torusInfDist M x l.1 by omega)).2
    intro l hl
    simp [fill,(hu l).mpr (le_of_not_gt hl)]
  let A := 4608 * |(c b)⁻¹| * (R : ℝ)^4
  have p := tube_pressure hb ha hu hh V (H := A)
    (fun _ hv ↦ (abs_le.mp (source_change β (by omega : 1 ≤ R) hM c b σ x hr'
      (close_fill hu (Real.exp_pos _) hv))).2)
  rw [eq] at p
  have h₂ : ((WilsonLateTilt4D.free x R).card : ℝ) ≤ 10368 * (R : ℝ)^4 :=
    by exact_mod_cast free_card x (by omega : 1 ≤ R)
  have h₃ : |(c b)⁻¹| ≤ |(c false)⁻¹| + |(c true)⁻¹| := by cases b <;> simp
  have h₄ := mul_le_mul_of_nonneg_right
    (h₃.trans (le_mul_of_one_le_right (by positivity) hb))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  apply p.trans
  have hb' := zero_le_one.trans hb
  have h₅ := mul_le_of_le_one_left (by unfold A; positivity : 0 ≤ A) ha'
  unfold A at h₅ ⊢
  unfold WilsonLateTilt4D.cost
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h₂ hb',
    mul_nonneg hb' (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)]

theorem two_means (β a w : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    (u : L → Option G) {F : Ω → ℝ} (hf : Continuous F) {K : ℝ}
    (h : ∀ V W, a * (H V - F W) ≤ K) :
    a * (average β w Y u H - average β a Y u F) ≤ K := by
  have h₁ (W : Ω) : a * (average β w Y u H - F W) ≤ K := by
    have hw := ordered_mean β w hy u (f := fun V ↦ a * (H V - F W))
      (g := fun _ ↦ K) (continuous_const.mul (hh.sub continuous_const)) continuous_const
      (fun V ↦ h V W)
    rwa [expectation_scale β w hy u (f := fun V ↦ H V - F W) (hh.sub continuous_const),
      avg_sub β w hy u hh continuous_const,mean_on_fiber β w hy u (fun _ ↦ F W) _ (fun _ ↦ rfl),
      mean_on_fiber β w hy u (fun _ ↦ K) _ (fun _ ↦ rfl)] at hw
  have hw := ordered_mean β a hy u (f := fun W ↦ a * (average β w Y u H - F W))
    (g := fun _ ↦ K) (continuous_const.mul (continuous_const.sub hf)) continuous_const h₁
  rwa [expectation_scale β a hy u (f := fun W ↦ average β w Y u H - F W) (continuous_const.sub hf),
    avg_sub β a hy u continuous_const hf,
    mean_on_fiber β a hy u (fun _ ↦ average β w Y u H) _ (fun _ ↦ rfl),
    mean_on_fiber β a hy u (fun _ ↦ K) _ (fun _ ↦ rfl)] at hw

/-- The two means can come from different joint posteriors. At the
lower endpoint average the one-head inequality against the actual
law of the complement, retaining all other signed tilts. -/
theorem simultaneous_rise {β a : ℝ} (hb : 1 ≤ β) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (w : ℝ) {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) (j : Fin n) :
    let Y := source β R c b σ x
    let H := localHead β R c (b j) (σ j) (x j)
    a * rise β a w Y blank H ≤ WilsonLateTilt4D.cost c * β * (R : ℝ)^4 := by
  intro Y H
  let A := outer (x j) (4 * R / 5 + 1)
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hh : Continuous H := source_cont _ _ _ _ _ _
  unfold rise
  rw [← move_through β a hy hh blank A]
  refine two_means β a w hy hh blank (redraw_cont β a hy hh _ _) ?_
  intro V W
  let u := fasten A blank W
  have hu : throughRadius (x j) (4 * R / 5) u := by
    intro l
    simp only [u,fasten,A,outer,Finset.mem_filter,Finset.mem_univ,true_and,blank]
    split <;> simp <;> omega
  obtain ⟨k,hk⟩ := HeldOriginWilson4D.selected β (by omega : 4 ≤ R) c b σ x sep j hu u
  have hs : shiftOn u Y H k := by
    intro U
    have h := hk U
    simp only [origin,mixed,add_sub_cancel_right] at h
    exact h
  change a * (H V - average β a Y u H) ≤ _
  rw [hs.test β a (f := H) (g := H) (fun _ ↦ rfl)]
  exact pin_tube hb ha ha' hr hM hr' c (b j) (σ j) (x j) hu V

def torusTerm (β a w : ℝ) (R d : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (j : Fin n) :=
  windowCurrent β a w (source β R c b σ x) blank (localHead β R c (b j) (σ j) (x j))
    (inward R d (x j))

def heldCore (β a w : ℝ) (R d : ℕ) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) (u v : L → Option G) :=
  windowCurrent β a w (origin β R c b σ x u v) u (localHead β R c b σ x) (inward R d x)

def heldEdge (β a w : ℝ) (R d : ℕ) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) (u v : L → Option G) :=
  windowCurrent β a w (origin β R c b σ x u v) u (edge β u v) (outward R d x)

/-- Take the absolute value *after* the signed integral, separately
for every origin. Negative entries are paid by the positive entries
of the same list, at the same two endpoints. -/
theorem torus_absolute {β a w : ℝ} (hb : 1 ≤ β) (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    let E := windowEnergy β a w Y blank (joined x R d)
    let f := torusTerm β a w R d c b σ x
    a * ((∑ j, |f j|) + E) ≤ 2 * WilsonLateTilt4D.cost c * β * (R : ℝ)^4 * n := by
  intro Y E f
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have jn : E = ∑ j, f j := joint_net β ha haw hw hr hd c b σ x sep
  have hx (j) : a * f j ≤ WilsonLateTilt4D.cost c * β * (R : ℝ)^4 := by
    have e := (account β ha haw hw hy (source_cont _ _ _ _ _ _)
      (torus_reads β hr hd c b σ x sep j)).2
    exact (mul_le_mul_of_nonneg_left e ha).trans
      (simultaneous_rise hb ha (haw.trans hw) w hr hM hr' c b σ x sep j)
  have hp : 0 ≤ WilsonLateTilt4D.cost c * β * (R : ℝ)^4 :=
    mul_nonneg (mul_nonneg (WilsonLateTilt4D.cost_pos c).le (zero_le_one.trans hb))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  have h (j) : a * (|f j| + f j) ≤ 2 * WilsonLateTilt4D.cost c * β * (R : ℝ)^4 := by
    rcases le_total 0 (f j) with he|he
    · rw [abs_of_nonneg he]
      linarith only [hx j]
    rw [abs_of_nonpos he]
    linarith only [hp]
  rw [jn,← Finset.sum_add_distrib,Finset.mul_sum]
  exact (Finset.sum_le_sum fun j _ ↦ h j).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

theorem held_absolute {β a w : ℝ} (hb : 1 ≤ β) (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    let E := windowEnergy β a w Y u (rim x R d)
    let f := heldCore β a w R d c b σ x u v
    let g := heldEdge β a w R d c b σ x u v
    a * (|f| + |g| + E) ≤ 2 * (WilsonLateTilt4D.cost c + 20736) * β * (R : ℝ)^4 := by
  intro Y E f g
  let S := localHead β R c b σ x
  let B := edge β u v
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have he : Continuous B := edge_cont _ _ _
  have h := held_reads β hr hd c b σ x hu hv
  have jn : E = f + g := held_net β ha haw hw hr hd c b σ x hu hv
  have hf : f ≤ rise β a w Y u S := (account β ha haw hw hy hs h.1).2
  have hg : g ≤ rise β a w Y u B := (account β ha haw hw hy he h.2).2
  have eq : rise β a w Y u S + rise β a w Y u B = rise β a w Y u Y := by
    have hz (t) : average β t Y u Y = average β t Y u S + average β t Y u B :=
      WilsonInnerRecord4D.center_sum β t hs u v
    unfold rise
    rw [hz,hz]
    ring
  have hfwd : a * rise β a w Y u Y ≤ WilsonLateTilt4D.cost c * β * (R : ℝ)^4 := by
    have hi := (remaining_cont β hy u).intervalIntegrable (μ := volume) a w
    have hj := (remaining_cont β hy u).intervalIntegrable (μ := volume) w 1
    have ht : 0 ≤ ∫ t in w..1, remaining β t Y u :=
      intervalIntegral.integral_nonneg hw (fun t _ ↦ remaining_nonneg β t hy u)
    have l : a * (∫ s in a..1, remaining β s Y u) ≤ WilsonLateTilt4D.cost c * β * (R : ℝ)^4 :=
      recovered hb ha (haw.trans hw) (by omega) hM hr' c b σ x hu hv
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hy t) hi] at l
    unfold rise
    linarith only [l,mul_nonneg ha ht]
  have hB (U V : Ω) : a * (B U - B V) ≤ 20736 * β * (R : ℝ)^4 := by
    have k : |B U - B V| ≤ 20736 * |β| * (R : ℝ)^3 :=
      WilsonInnerRecord4D.edge_range β hr hM hu hv U V
    rw [abs_of_nonneg (zero_le_one.trans hb)] at k
    have p := le_trans (le_abs_self _) k
    have hR : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
    refine (mul_le_mul_of_nonneg_left p ha).trans ?_
    apply le_trans (mul_le_of_le_one_left (by have := zero_le_one.trans hb; positivity)
      (haw.trans hw))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : 3 ≤ 4))
      (by have := zero_le_one.trans hb; positivity)
  have up : a * rise β a w Y u B ≤ 20736 * β * (R : ℝ)^4 :=
    two_means β a w hy he u he hB
  have lo : a * (-rise β a w Y u B) ≤ 20736 * β * (R : ℝ)^4 := by
    have k := two_means β a w hy (continuous_const.sub he) u (continuous_const.sub he)
      (H := fun U ↦ 0 - B U) (F := fun U ↦ 0 - B U) (K := 20736 * β * (R : ℝ)^4)
      (fun V W ↦ by rw [show 0 - B V - (0 - B W) = B W - B V by ring]; exact hB W V)
    rw [avg_sub β w hy u continuous_const he,avg_sub β a hy u continuous_const he,
      mean_on_fiber β a hy u (fun _ ↦ 0) 0 (fun _ ↦ rfl),
      mean_on_fiber β w hy u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at k
    exact (by unfold rise; linarith only [k])
  have hp := mul_nonneg (mul_nonneg (WilsonLateTilt4D.cost_pos c).le
    (zero_le_one.trans hb)) (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  have hq := mul_nonneg (zero_le_one.trans hb) (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  rw [jn]
  rcases le_total 0 f with hf₀|hf₀ <;> rcases le_total 0 g with hg₀|hg₀
  · rw [abs_of_nonneg hf₀,abs_of_nonneg hg₀]
    linarith only [hfwd,hq,mul_le_mul_of_nonneg_left hf ha,mul_le_mul_of_nonneg_left hg ha,
      congrArg (a * ·) eq]
  · rw [abs_of_nonneg hf₀,abs_of_nonpos hg₀]
    linarith only [hfwd,lo,mul_le_mul_of_nonneg_left hf ha,congrArg (a * ·) eq]
  · rw [abs_of_nonpos hf₀,abs_of_nonneg hg₀]
    linarith only [hp,up,mul_le_mul_of_nonneg_left hg ha]
  rw [abs_of_nonpos hf₀,abs_of_nonpos hg₀]
  linarith only [hp,hq]

/-- The same starting time for all tuples, exterior assignments,
origins and both clocks. -/
def cutoff (β q : ℝ) (R : ℕ) := β^2 * (q * R)^4

theorem early {β q ε : ℝ} {R : ℕ} (hb : 1 ≤ β) (hq : 0 < q)
    (hr : 128 ≤ R) (hp : q * R ≤ start β) (he : 0 < ε)
    (he' : 27000000000 / ε ≤ β) :
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 := by
  have hβ := zero_lt_one.trans_le hb
  have ht : β * Real.exp (-(β / 3000)) ≤ 3000 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (β / 3000)]
  have h := (start_mem hβ.le).1
  have h₁ : β^2 * start β ≤ ε := by
    apply le_of_mul_le_mul_left _ hβ
    have hpow := pow_le_pow_left₀ (by positivity) ht 3
    rw [mul_pow,← Real.exp_nat_mul,
      show (↑(3:ℕ) : ℝ) * -(β / 3000) = -(β / 1000) by norm_num;ring] at hpow
    unfold start
    linarith only [hpow,(div_le_iff₀ he).mp he']
  have hR : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  unfold cutoff
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ β^2 * (start β)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 4) (sq_nonneg _)
    _ = β^2 * start β * (start β)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)

theorem discount {β q a X ε : ℝ} {R : ℕ} (hβ : 0 < β) (hr : 0 < R)
    (ha : cutoff β q R ≤ a) (hx : 0 ≤ X) {K : ℝ}
    (he : K ≤ ε * β) (hp : a * X ≤ K * β * (R : ℝ) ^ 4) : q^4 * X ≤ ε := by
  have h : β^2 * (R : ℝ)^4 > 0 := by positivity
  apply le_of_mul_le_mul_left _ h
  calc
    _ = cutoff β q R * X := by unfold cutoff; ring
    _ ≤ K * β * (R : ℝ)^4 := (mul_le_mul_of_nonneg_right ha hx).trans hp
    _ ≤ ε * β * β * (R : ℝ)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hβ.le) (by positivity)
    _ = _ := by ring

def jointAbs (β a w : ℝ) (R d : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (x : Fin n → Λ) :=
  ∑ j, |torusTerm β a w R d c b σ x j|

def mixedAbs (β a w : ℝ) (R d : ℕ) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) (u v : L → Option G) :=
  |heldCore β a w R d c b σ x u v| + |heldEdge β a w R d c b σ x u v|

theorem late_torus {β q ε a w : ℝ} (hb : 1 ≤ β) (hq : 0 < q)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (ha : cutoff β q R ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    (c : Bool → ℝ) (he : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    let E := windowEnergy β a w Y blank (joined x R d)
    q^4 * E ≤ q^4 * jointAbs β a w R d c b σ x ∧
    q^4 * jointAbs β a w R d c b σ x ≤ ε * n := by
  intro Y E
  have ha₀ : 0 ≤ a := (by unfold cutoff; positivity : 0 ≤ cutoff β q R).trans ha
  have ht : E = ∑ j, torusTerm β a w R d c b σ x j := joint_net β ha₀ haw hw hr hd c b σ x sep
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg haw
    (fun t _ ↦ wall_nonneg β t (source_cont _ _ _ _ _ _) blank _)
  refine ⟨mul_le_mul_of_nonneg_left (ht.le.trans
    (Finset.sum_le_sum fun j _ ↦ le_abs_self _)) (by positivity),?_⟩
  have k := torus_absolute hb ha₀ haw hw hr hd hM hr' c b σ x sep
  apply discount (zero_lt_one.trans_le hb) (by omega : 0 < R) ha
    (by unfold jointAbs; positivity) (K := 2 * WilsonLateTilt4D.cost c * n)
  · linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) ha₀).trans
  exact le_trans k (le_of_eq (by ring))

theorem late_held {β q ε a w : ℝ} (hb : 1 ≤ β) (hq : 0 < q)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (ha : cutoff β q R ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    (c : Bool → ℝ) (he : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    let E := windowEnergy β a w Y u (rim x R d)
    q^4 * E ≤ q^4 * mixedAbs β a w R d c b σ x u v ∧
    q^4 * mixedAbs β a w R d c b σ x u v ≤ ε := by
  intro Y E
  have ha₀ : 0 ≤ a := (by unfold cutoff; positivity : 0 ≤ cutoff β q R).trans ha
  have ht : E = heldCore β a w R d c b σ x u v + heldEdge β a w R d c b σ x u v :=
    held_net β ha₀ haw hw hr hd c b σ x hu hv
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg haw (fun t _ ↦ wall_nonneg β t hy u _)
  refine ⟨mul_le_mul_of_nonneg_left (ht.le.trans
    (add_le_add (le_abs_self _) (le_abs_self _))) (by positivity),?_⟩
  exact discount (zero_lt_one.trans_le hb) (by omega : 0 < R) ha
    (by unfold mixedAbs; positivity) he
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) ha₀).trans
      (held_absolute hb ha₀ haw hw hr hd hM hr' c b σ x hu hv))

/-- The remainder on the original five weights. The first four terms
use the complete interval. On the last one retain every time from
zero through the indicated cutoff. -/
def outstanding (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) :=
  wallPrice β q Y u 4 T +
    q^4 * windowEnergy β 0 (cutoff β q R) Y u (T 4)

theorem first_four (β q : ℝ) {Y : Ω → ℝ} (u : L → Option G)
    (T : ℕ → Finset L) (F : ℕ → ℝ)
    (h : ∀ i < 4, amount β Y u (T i) = amount β Y u (T 0) + F i) :
    wallPrice β q Y u 4 T =
      (∑ i ∈ Finset.range 4, q^i) * amount β Y u (T 0) +
        SignedOrderWilson4D.total 4 q F := by
  unfold wallPrice SignedOrderWilson4D.total
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y u (T i)),
    sub_zero,sub_self,← mul_add]
  exact congrArg (q^i * ·) (h i (Finset.mem_range.mp hi))

theorem torus_four (β q : ℝ) {R D : ℕ} (hr : 128 ≤ R) (hD : 4 * D ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    wallPrice β q Y blank 4 T =
      (∑ i ∈ Finset.range 4, q^i) * (∑ j, torusTerm β 0 1 R 0 c b σ x j) +
      SignedOrderWilson4D.total 4 q
        (fun i ↦ ∑ j, coreMove β Y blank R 0 (i * D) c (b j) (σ j) (x j)) := by
  intro Y T
  have eq : amount β Y blank (T 0) = ∑ j, torusTerm β 0 1 R 0 c b σ x j := by
    unfold T
    rw [zero_mul]
    exact joint_current β hr (Nat.zero_le _) c b σ x sep
  rw [← eq]
  refine first_four β q blank T _ ?_
  intro i hi
  have h := (Nat.mul_le_mul_right D hi.le).trans hD
  unfold T
  rw [zero_mul]
  exact torus_move β hr (Nat.zero_le _) h c b σ x sep

theorem held_four (β q : ℝ) {R D : ℕ} (hr : 128 ≤ R) (hD : 4 * D ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    wallPrice β q Y u 4 (nearPair x R D) =
      (∑ i ∈ Finset.range 4, q^i) *
        (heldCore β 0 1 R 0 c b σ x u v + heldEdge β 0 1 R 0 c b σ x u v) +
      SignedOrderWilson4D.total 4 q (fun i ↦
        coreMove β Y u R 0 (i * D) c b σ x + rimMove β Y u v R 0 (i * D) x) := by
  intro Y
  have eq (i) : nearPair x R D i = rim x R (i * D) := by
    ext l
    simp [rim_mem,nearPair]
  have e : amount β Y u (nearPair x R D 0) =
      heldCore β 0 1 R 0 c b σ x u v + heldEdge β 0 1 R 0 c b σ x u v := by
    rw [eq,zero_mul]
    exact held_current β hr (Nat.zero_le _) c b σ x hu hv
  rw [← e]
  refine first_four β q u _ _ ?_
  intro i hi
  rw [eq,eq 0,zero_mul]
  exact held_move β hr (Nat.zero_le _) ((Nat.mul_le_mul_right D hi.le).trans hD)
    c b σ x hu hv

theorem close_five (β q : ℝ) {R : ℕ} (h₀ : 0 ≤ cutoff β q R)
    (h₁ : cutoff β q R ≤ 1) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) :
    wallPrice β q Y u 5 T = outstanding β q R Y u T +
      q^4 * windowEnergy β (cutoff β q R) 1 Y u (T 4) ∧
    outstanding β q R Y u T ≤ wallPrice β q Y u 5 T := by
  let a := cutoff β q R
  let f := fun t ↦ wallEnergy β t Y u (T 4)
  have hl := restrict_time le_rfl h₀ h₁ (energy_time β hy u (T 4))
  have hr := restrict_time h₀ h₁ le_rfl (energy_time β hy u (T 4))
  have e : wallPrice β q Y u 5 T = wallPrice β q Y u 4 T +
      q^4 * (∫ s in (0 : ℝ)..1, f (1 - s)) := Finset.sum_range_succ _ _
  rw [e,intervalIntegral.integral_comp_sub_left (f := f),sub_self,sub_zero]
  have ee : (∫ t in (0 : ℝ)..1, f t) =
      windowEnergy β 0 a Y u (T 4) + windowEnergy β a 1 Y u (T 4) :=
    (intervalIntegral.integral_add_adjacent_intervals hl hr).symm
  rw [ee,mul_add,← add_assoc]
  have hp : 0 ≤ windowEnergy β a 1 Y u (T 4) :=
    intervalIntegral.integral_nonneg h₁ (fun t _ ↦ wall_nonneg β t hy u _)
  exact ⟨rfl,le_add_of_nonneg_right (mul_nonneg (by positivity) hp)⟩

theorem ordinary_one {β : ℝ} (hb : 1 ≤ β) {R : ℕ}
    (hr : 128 ≤ R) (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (V : Ω) (Y : Ω → ℝ) :
    let H := localHead β R c b σ x
    Real.exp (H V - WilsonLateTilt4D.cost c * β * (R : ℝ)^4) ≤
      average β 0 Y u (fun W ↦ Real.exp (H W)) := by
  intro H
  have hh : Continuous H := source_cont _ _ _ _ _ _
  have eq : H (fill u V) = H V := by
    apply outside_fixed (fun l ↦ 4 * R / 5 < torusInfDist M x l.1)
    · intro l hl
      exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
        (fun _ ↦ show R / 2 + 2 < torusInfDist M x l.1 by omega)).2
    intro l hl
    simp [fill,(hu l).mpr (le_of_not_gt hl)]
  let J := 4608 * |(c b)⁻¹| * (R : ℝ)^4
  let w := fun W ↦ base β u W * PinnedHeadTest4D.tilt H 1 (fill u W)
  have hw : Integrable w π₀ :=
    integrable_cont ((base_cont β u).mul ((PinnedHeadTest4D.tilt_cont 1 hh).comp (pin_field u)))
  have p := (tilted_tube_lower hb zero_le_one hu hh V (H := J)
    (fun _ hv ↦ (abs_le.mp (source_change β (by omega : 1 ≤ R) hM c b σ x hr'
      (close_fill hu (Real.exp_pos _) hv))).2)).trans
    (setIntegral_le_integral hw (ae_of_all _ fun W ↦
      (mul_pos (wilsonBoltzmann4D_pos χ β (fill u W)) (Real.exp_pos (1 * H (fill u W)))).le))
  rw [eq] at p
  have h₂ : ((WilsonLateTilt4D.free x R).card : ℝ) ≤ 10368 * (R : ℝ)^4 :=
    by exact_mod_cast free_card x (by omega : 1 ≤ R)
  have h₃ : |(c b)⁻¹| ≤ |(c false)⁻¹| + |(c true)⁻¹| := by cases b <;> simp
  have h₄ := mul_le_mul_of_nonneg_right
    (h₃.trans (le_mul_of_one_le_right (by positivity) hb))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  rw [show average β 0 Y u (fun W ↦ Real.exp (H W)) =
      (∫ W, w W ∂π₀) / (∫ W, base β u W ∂π₀) by
    simp only [w,average,meanAt,parent,PinnedHeadTest4D.tilt,zero_mul,one_mul,
      Real.exp_zero,mul_one]; rfl, le_div_iff₀ (base_pos β u),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (base_pos β u).le) p
  unfold WilsonLateTilt4D.cost J
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hb),
    mul_nonneg (zero_le_one.trans hb) (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)]

/-- Integrate out one source at a time under the ordinary conditional
law. The other factors are fixed on that filling. No independence
between the unconditional source values is needed. -/
theorem product_floor {β : ℝ} (hb : 1 ≤ β) {R : ℕ}
    (hr : 128 ≤ R) (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (U : Ω) (s : Finset (Fin n)) :
    let Y := source β R c b σ x
    let H := fun j ↦ localHead β R c (b j) (σ j) (x j)
    let F := fun (r : Finset (Fin n)) (V : Ω) ↦ Real.exp (∑ j ∈ r, H j V)
    Real.exp ((∑ j ∈ s, H j U) - s.card * (WilsonLateTilt4D.cost c * β * (R : ℝ)^4)) ≤
      average β 0 Y blank (F s) := by
  intro Y H F
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hh (j) : Continuous (H j) := source_cont _ _ _ _ _ _
  let k := WilsonLateTilt4D.cost c * β * (R : ℝ)^4
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul,sub_zero,
      Real.exp_zero,F]
    exact (mean_on_fiber β 0 hy blank (fun _ ↦ 1) 1 (fun _ ↦ rfl)).symm.le
  | @insert j s hj ih =>
    let A := outer (x j) (4 * R / 5 + 1)
    let f := fun V ↦ Real.exp (H j V)
    have hf : Continuous f := (hh j).rexp
    have hc : Continuous (F s) := (continuous_finsetSum _ fun i _ ↦ hh i).rexp
    have hm (W : Ω) : Real.exp (H j U - k) ≤ redraw β 0 Y A blank f W := by
      have hu : throughRadius (x j) (4 * R / 5) (fasten A blank W) := by
        intro l
        simp only [fasten,A,outer,Finset.mem_filter,Finset.mem_univ,true_and,blank]
        split <;> simp <;> omega
      exact ordinary_one hb hr hM hr' c (b j) (σ j) (x j) hu U Y
    have fix (W V : Ω) : F s (fill (fasten A blank W) V) = F s W := by
      refine congrArg Real.exp (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hn : i ≠ j := fun e ↦ hj (e ▸ hi)
      apply outside_fixed (fun l ↦ l ∉ A)
      · intro l hl
        have ht := torusInfDist_triangle (x i) l.1 (x j)
        rw [torusInfDist_symm M l.1 (x j)] at ht
        have hd : torusInfDist M (x j) l.1 < 4 * R / 5 + 1 :=
          lt_of_not_ge fun h ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        have hs := sep i j hn
        exact (both_miss β R c (fun _ : Fin 1 ↦ b i) (fun _ ↦ σ i)
          (fun _ ↦ x i) l (fun _ ↦ show R / 2 + 2 < torusInfDist M (x i) l.1 by omega)).2
      intro l hl
      simp [fasten,fill,not_not.mp hl]
    have g := ordered_mean β 0 hy blank
      (f := fun W ↦ Real.exp (H j U - k) * F s W)
      (g := fun W ↦ F s W * redraw β 0 Y A blank f W)
      (continuous_const.mul hc) (hc.mul (redraw_cont β 0 hy hf _ _))
      (fun W ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm W) (Real.exp_pos _).le)
    rw [expectation_scale β 0 hy blank hc] at g
    change _ ≤ pairing β 0 Y blank (F s) (redraw β 0 Y A blank f) at g
    rw [pull β 0 hy blank A hc hf fix] at g
    have eq : F (insert j s) = fun W ↦ F s W * f W := by
      funext W
      simp only [F,f,Finset.sum_insert hj,Real.exp_add,mul_comm]
    rw [eq,Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    exact le_trans (le_of_eq (show _ = Real.exp (H j U - k) *
      Real.exp ((∑ i ∈ s, H i U) - s.card * k) by
        rw [← Real.exp_add]; unfold k; congr 1; ring))
      ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans g)

theorem torus_entropy {β : ℝ} (hb : 1 ≤ β) {R : ℕ}
    (hr : 128 ≤ R) (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    (∫ t in (0 : ℝ)..1, t * remaining β t Y blank) ≤
      n * (WilsonLateTilt4D.cost c * β * (R : ℝ)^4) := by
  intro Y
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  rw [entropy_integral β hy blank]
  let K := n * (WilsonLateTilt4D.cost c * β * (R : ℝ)^4)
  let logRatio := Real.log (parent β blank (PinnedHeadTest4D.tilt Y 1)) -
    Real.log (∫ V, base β blank V ∂π₀)
  have h (U : Ω) : Y U ≤ K + logRatio := by
    have eq : Y = fun V ↦ ∑ j, localHead β R c (b j) (σ j) (x j) V := by
      funext W
      simp [Y,localHead,source,amplitude]
    have he : Real.exp (Y U - K) ≤ average β 0 Y blank (fun V ↦ Real.exp (Y V)) := by
      have h₀ := product_floor hb hr hM hr' c b σ x sep U Finset.univ
      have hv (V : Ω) : ∑ j, localHead β R c (b j) (σ j) (x j) V = Y V := congrFun eq.symm V
      simp only [Finset.card_univ,Fintype.card_fin,hv] at h₀
      exact h₀
    have hz : average β 0 Y blank (fun V ↦ Real.exp (Y V)) =
        parent β blank (PinnedHeadTest4D.tilt Y 1) / (∫ V, base β blank V ∂π₀) := by
      simp only [average,meanAt,PinnedHeadTest4D.tilt,parent,zero_mul,one_mul,
        Real.exp_zero,mul_one]; rfl
    rw [hz] at he
    have hlog := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp,Real.log_div (denominator_pos β 1 hy blank).ne' (base_pos β blank).ne'] at hlog
    unfold logRatio
    linarith only [hlog]
  have hp := ordered_mean β 1 hy blank hy continuous_const h
  rw [mean_on_fiber β 1 hy blank (fun _ ↦ K + logRatio) _ (fun _ ↦ rfl)] at hp
  unfold relative
  unfold K logRatio at hp
  linarith only [hp]

/-- Positive tilt weight from zero, for every observation set.
The wall projection uses the original tilted law. -/
def forwardPart (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ t in (0 : ℝ)..1, t * wallEnergy β t Y u T

theorem forward_le (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G) (T : Finset L) :
    forwardPart β Y u T ≤ ∫ t in (0 : ℝ)..1, t * remaining β t Y u := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((energy_time β hy u T).continuousOn_mul continuous_id'.continuousOn)
    ((continuous_id'.mul (remaining_cont β hy u)).intervalIntegrable _ _)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ ht.1
  have h := ordered_mean β t hy u (f := fun _ ↦ 0) continuous_const
    (vWall_cont β t hy u T) (fun V ↦ remaining_nonneg β t hy (fasten T u V))
  rw [mean_on_fiber β t hy u (fun _ ↦ 0) _ (fun _ ↦ rfl),hidden β t hy] at h
  exact sub_nonneg.mp h

theorem forward_scale {β q ε : ℝ} (hb : 1 ≤ β) {R : ℕ}
    (hr : 128 ≤ R) (h : cutoff β q R ≤ 1)
    (c : Bool → ℝ) (hc : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β) :
    q^4 * (WilsonLateTilt4D.cost c * β * (R : ℝ)^4) ≤ ε := by
  have hβ := zero_lt_one.trans_le hb
  apply discount hβ (by omega : 0 < R) h
    (by have := WilsonLateTilt4D.cost_pos c; positivity)
    (K := WilsonLateTilt4D.cost c)
  · linarith only [hc,WilsonLateTilt4D.cost_pos c]
  rw [one_mul]

set_option maxHeartbeats 2400000 in
-- Elaborate both volume choices, the arrays of exteriors and the switched run together.
/-- Price all five passes, explicitly retaining the initial part
of the fifth. The two-sided estimates also compare to the actual
inside-flagged costs in the order of the supplied raw pins. -/
theorem physical_currents {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let a₀ := cutoff β q R
    0 < a₀ ∧ a₀ ≤ 1 ∧ a₀ ≤ ε * (start β)^3 ∧ 4 * D < R / 32 ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let S := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    let A := allEnds β q S blank T
    let F := outstanding β q R S blank T
    (∀ d ≤ R / 32, ∀ a w : ℝ, a₀ ≤ a → a ≤ w → w ≤ 1 →
      q^4 * jointAbs β a w R d c b σ x ≤ ε * n) ∧
    (∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β S blank T ≤ ε * n) ∧
    F ≤ 2 * A ∧ A ≤ F + ε * n ∧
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
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, a₀ ≤ a → a ≤ w → w ≤ 1 →
      q^4 * mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j) ≤ ε) ∧
    (∀ j, ∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β (Z j) (u j) T ≤ ε) ∧
    U ≤ 2 * B ∧ B ≤ U + ε * n ∧ U ≤ 3 / 2 * C + ε * n ∧ C ≤ 3 / 2 * U + ε * n := by
  obtain ⟨D,P,hD,hP,h⟩ := orders (1 / 5) (by norm_num) (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  let e := min 1 (ε / 4)
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have he₁ : e ≤ 1 := min_le_left _ _
  have he₂ : e ≤ ε / 4 := min_le_right _ _
  have he₃ : e ≤ ε := by linarith only [he₂,hε]
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c e he, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hβ.eventually (eventually_ge_atTop 1),
    hβ.eventually (eventually_ge_atTop (27000000000 / e)),
    hβ.eventually (eventually_ge_atTop (2 * (WilsonLateTilt4D.cost c + 20736) / e)),
    eventually_ge_atTop (256 + 160 * D)] with m hm hz h₁ h₂ h₃ h₄ h₅ hm'
  intro R β M₂ q a₀
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have hM : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hD' : 4 * D < R / 32 := by omega
  have hb' : 1 ≤ β := h₃
  have hb₀ := zero_le_one.trans hb'
  have hp : q * R ≤ start β := pair_slack hP.le (by positivity) hb₀
    (h₁ _ (by positivity) le_rfl)
  have hq : 0 < q := by
    have h' : 0 < R := by omega
    unfold q
    positivity
  have hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1 := small_arc hb₀ (h₂ _ (by positivity) le_rfl)
  have hc : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ e * β := by
    rw [mul_comm e β]
    exact (div_le_iff₀ he).mp h₅
  obtain ⟨ha,hstart⟩ := early hb' hq hR hp he h₄
  have hst := (start_mem hb₀).1
  have ha' : a₀ ≤ 1 := hstart.trans ((mul_le_of_le_one_left
    (pow_nonneg hst.le 3) he₁).trans (pow_le_one₀ hst.le (start_mem hb₀).2))
  refine ⟨ha,ha',hstart.trans (mul_le_mul_of_nonneg_right he₃
    (pow_nonneg hst.le 3)),hD',?_⟩
  intro n b σ x sep S T A F
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hz.2.2.2 _ _ (sep i j h')
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hS : Continuous S := source_cont _ _ _ _ _ _
  have f := five_walls β hq.le hS blank T
  have g := close_five β q ha.le ha' hS blank T
  have hscale := (forward_scale hb' hR ha' c hc).trans he₃
  have htf (T : Finset (Link4D (cube4 M₂))) : q^4 * forwardPart β S blank T ≤ ε * n := by
    have z := (forward_le β hS blank T).trans (torus_entropy hb' hR hM hcap c b σ x hs)
    exact (mul_le_mul_of_nonneg_left z (pow_nonneg hq.le 4)).trans
      (by rw [mul_left_comm,mul_comm (n : ℝ)]; exact mul_le_mul_of_nonneg_right hscale hn)
  have hx := late_torus hb' hq hR hD'.le hM hcap (le_refl a₀) ha' le_rfl c hc b σ x hs
  refine ⟨fun d hd a w h₆ h₇ h₈ ↦
    (late_torus hb' hq hR hd hM hcap h₆ h₇ h₈ c hc b σ x hs).2.trans
      (mul_le_mul_of_nonneg_right he₃ hn),htf,g.2.trans f.2,?_,?_⟩
  · exact f.1.trans (g.1.le.trans (add_le_add le_rfl
      (hx.1.trans (hx.2.trans (mul_le_mul_of_nonneg_right he₃ hn)))))
  intro u v hu hv E hE Y Z Ls U B C
  let W := ∑ j, wallPrice β q (Z j) (u j) 5 (Ls j)
  have k (j : Fin n) : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hhf (j) (T : Finset (Link4D (cube4 M₂))) : q^4 * forwardPart β (Z j) (u j) T ≤ ε := by
    have z := (forward_le β (k j) (u j) T).trans
      (full_entropy hb' (by omega : 1 ≤ R) hM hcap c (b j) (σ j) (x j) (hu j) (hv j))
    exact (mul_le_mul_of_nonneg_left z (pow_nonneg hq.le 4)).trans hscale
  have ww : B ≤ W ∧ W ≤ 2 * B := by
    unfold B W
    rw [Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ ↦ (five_walls β hq.le (k j) (u j) (Ls j)).1,
      Finset.sum_le_sum fun j _ ↦ (five_walls β hq.le (k j) (u j) (Ls j)).2⟩
  have lo : U ≤ W := Finset.sum_le_sum fun j _ ↦ (close_five β q ha.le ha'
    (k j) (u j) (Ls j)).2
  have up : W ≤ U + e * n := by
    have hx (j : Fin n) : wallPrice β q (Z j) (u j) 5 (Ls j) ≤
        outstanding β q R (Z j) (u j) (Ls j) + e := by
      have l := late_held hb' hq hR hD'.le hM hcap (le_refl a₀) ha' le_rfl
        c hc (b j) (σ j) (x j) (hu j) (hv j)
      have eq : Ls j 4 = rim (x j) R (4 * D) := by ext; simp [Ls,nearPair,rim]
      rw [(close_five β q ha.le ha' (k j) (u j) (Ls j)).1,eq]
      exact add_le_add le_rfl (l.1.trans l.2)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hx j
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_comm (n : ℝ)] at hsum
    exact hsum
  obtain ⟨l,r⟩ := hm.2 n b σ x sep u v hu hv E hE
  have habs : |W-C| ≤ 1 / 5 * (C + W + e * n) := l.trans r
  have hn' := mul_le_mul_of_nonneg_right he₂ hn
  have hn'' := mul_nonneg hε.le hn
  refine ⟨fun j d hd a w h₆ h₇ h₈ ↦
    (late_held hb' hq hR hd hM hcap h₆ h₇ h₈ c hc (b j) (σ j) (x j)
      (hu j) (hv j)).2.trans he₃,hhf,lo.trans ww.2,
    ww.1.trans (up.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he₃ hn))),?_,?_⟩
  · linarith only [lo,(abs_le.mp habs).2,hn',hn'']
  linarith only [up,(abs_le.mp habs).1,hn',hn'']


end
end Aperanton.WilsonDirectCurrent4D
