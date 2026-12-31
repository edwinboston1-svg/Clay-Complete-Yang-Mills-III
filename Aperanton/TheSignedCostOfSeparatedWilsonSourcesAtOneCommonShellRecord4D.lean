import Aperanton.OneSlowWilsonShellSelectedByTheSignedPredictionOfBothElectricHeads4D

/-!
# Separated electric heads at a common Wilson shell record

The conditional variance splits before the outer expectation. The latter
still uses the simultaneous signed tilt. This keeps every correlation
between heads, including in the end point charges.
-/

namespace Aperanton.WilsonLocalDebit4D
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

theorem sum_mean (β t : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    {F : Fin n → Ω → ℝ} (hf : ∀ j, Continuous (F j)) (s : Finset (Fin n)) :
    average β t Y u (fun V ↦ ∑ j ∈ s, F j V) = ∑ j ∈ s, average β t Y u (F j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mean_on_fiber β t hy u _ _ (fun _ ↦ rfl)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (expectation_add β t hy u (hf i) (continuous_finsetSum _ (fun j _ ↦ hf j))).trans
      (congrArg (_ + ·) ih)

/-- An exterior observable g can enter both the integrand and the
exponent. This comparison takes place inside the law conditioned on
the whole T record. -/
theorem factor (β t θ : ℝ) {Y f g : Ω → ℝ}
    (hy : Continuous Y) (hf : Continuous f) (hg : Continuous g)
    (u : L → Option G) {T J A : Finset L} (ha : screened J A) (ht : T ⊆ A)
    (hj : A \ J ⊆ T)
    (hfix : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → f U = f V)
    (hs : ∀ V : Ω, ∃ k, shiftOn (fasten A u V) Y f k)
    (ho : ∀ U V, g (fill (fasten A u U) V) = g U) (U : Ω) :
    let Z := fun W ↦ Y W + θ * g W
    let h := fasten T u U
    average β t Z h f = redraw β t f (A \ J) u f U ∧
    average β t Z h (fun W ↦ g W * f W) =
      average β t Z h f * average β t Z h g := by
  intro Z h
  have hz : Continuous Z := hy.add (continuous_const.mul hg)
  have sh (V : Ω) : ∃ k, shiftOn (fasten A u V) Z f k := by
    obtain ⟨k,hk⟩ := hs V
    refine ⟨k + θ * g V,fun W ↦ ?_⟩
    unfold Z
    rw [hk,ho,add_assoc]
  have h₁ := peel β t hz hf u ha ht hj hfix sh
  have h₂ := peel β t hz hf u ha (Finset.Subset.refl A) Finset.sdiff_subset hfix sh
  have hp (W : Ω) : fasten A h W = fasten A u W := by
    funext l
    by_cases hl : l ∈ A
    · simp [fasten,hl]
    simp [fasten,hl,h,show l ∉ T from fun k ↦ hl (ht k)]
  have eq (V : Ω) : redraw β t Z A h f (fill h V) = average β t Z h f := by
    rw [show redraw β t Z A h f (fill h V) = redraw β t Z A u f (fill h V)
      by simp only [redraw,hp],h₂,← h₁]
    exact fixed_read β t Z u T f U V
  refine ⟨congrFun h₁ U,?_⟩
  have p := pull β t hz h A hg hf (fun W V ↦ by rw [hp];exact ho W V)
  unfold pairing at p
  rw [← p,← expectation_scale β t hz h hg]
  have zero : shiftOn h Z Z 0 := fun _ ↦ by rw [add_zero]
  exact zero.test β t fun V ↦ by rw [eq,mul_comm]


theorem protected_core (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) (j : Fin n) :
    let k := 3*R/5-d
    let H := localHead β R c (b j) (σ j) (x j)
    let A := outer (x j) k
    joined x R d ⊆ A ∧
    (∀ U V : Ω, (∀ l ∉ outer (x j) (k+1), U l = V l) → H U = H V) ∧
    (∀ V : Ω, ∃ z, shiftOn (fasten A blank V) (source β R c b σ x) H z) ∧
    ∀ i, i ≠ j → ∀ U V : Ω, localHead β R c (b i) (σ i) (x i) (fill (fasten A blank U) V)
      = localHead β R c (b i) (σ i) (x i) U := by
  intro k H A
  let F := fun i ↦ localHead β R c (b i) (σ i) (x i)
  have hw (i : Fin n) (hi : i ≠ j) (y : Λ) (he : torusInfDist M (x i) y ≤ R) :
      R < torusInfDist M (x j) y := by
    have h := torusInfDist_triangle (x i) y (x j)
    rw [torusInfDist_symm M y (x j)] at h
    have h' := sep i j hi
    omega
  have ht : joined x R d ⊆ outer (x j) k := by
    intro l hl
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hl
    by_cases he : i = j
    · subst i
      exact inside_rim (x j) R d hi
    have h₀ := (Finset.mem_filter.mp ((actual_shells hd (x i)).2.2 hi)).2
    have h₁ := hw i he l.1 (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold k;omega⟩
  have hx (i : Fin n) (hi : i ≠ j) (U V : Ω) :
      F i (fill (fasten A blank U) V) = F i U := by
    apply outside_fixed (fun l ↦ l ∉ outer (x j) k)
    · intro l hl
      have h : R/2+2 < torusInfDist M (x i) l.1 := by
        by_contra! h'
        have e := hw i hi l.1 (by omega)
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold k;omega⟩)
      exact (both_miss β R c (fun _ : Fin 1 ↦ b i) (fun _ ↦ σ i)
        (fun _ ↦ x i) l (fun _ ↦ h)).2
    intro l hl
    simp [A,fasten,fill,not_not.mp hl]
  refine ⟨ht,?_,?_,hx⟩
  · intro U V h
    apply outside_fixed (· ∈ outer (x j) (k+1)) _ U V h
    intro l hl
    have ho := (Finset.mem_filter.mp hl).2
    exact (both_miss β R c (fun _ : Fin 1 ↦ b j) (fun _ ↦ σ j) (fun _ ↦ x j)
      l (fun _ ↦ show R/2+2 < torusInfDist M (x j) l.1 by unfold k at ho;omega)).2
  intro V
  let u := fasten (outer (x j) k) blank V
  have frozen (i : Fin n) (hi : i ≠ j) (U : Ω) : F i (fill u U) = F i (fill u 1) := by
    exact (hx i hi V U).trans (hx i hi V 1).symm
  refine ⟨∑ i ∈ Finset.univ.erase j, F i (fill u 1),?_⟩
  intro U
  have hsum (W : Ω) : source β R c b σ x W = ∑ i, F i W := by
    simp [F,localHead,source,amplitude]
  have eq : ∑ i ∈ Finset.univ.erase j, F i (fill u U) =
      ∑ i ∈ Finset.univ.erase j, F i (fill u 1) :=
    Finset.sum_congr rfl (fun i hi ↦ frozen i (Finset.mem_erase.mp hi).1 U)
  change source β R c b σ x (fill u U) = H (fill u U) + _
  rw [hsum,← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  exact (congrArg (· + H (fill u U)) eq).trans (add_comm _ _)

/-- Disclose all other walls as well. On the remaining inner ball the other
electric heads add exactly one constant to the exponent before normalization. -/
theorem one_inside (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) (j : Fin n) :
    let H := localHead β R c (b j) (σ j) (x j)
    redraw β t (source β R c b σ x) (joined x R d) blank H =
      redraw β t H (shell (x j) (3*R/5-d)) blank H := by
  intro H
  let k := 3*R/5-d
  obtain ⟨ht,hfix,hs,_⟩ := protected_core β hr hd c b σ x sep j
  obtain ⟨ha,he⟩ := outer_screen (x j) k
  change _ = redraw β t H (shell (x j) k) blank H
  rw [← he]
  refine peel β t (source_cont _ _ _ _ _ _) (source_cont _ _ _ _ _ _) blank ha ht ?_ hfix hs
  rw [he]
  exact fun l h ↦ Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,(actual_shells hd (x j)).1 h⟩

theorem joint_cross (β t θ : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (i j : Fin n) (hi : i ≠ j) (U : Ω) :
    let F := fun a ↦ localHead β R c (b a) (σ a) (x a)
    let Z := fun W ↦ source β R c b σ x W + θ * F i W
    let h := fasten (joined x R d) blank U
    average β t Z h (F j) = redraw β t (F j) (shell (x j) (3*R/5-d)) blank (F j) U ∧
    average β t Z h (fun W ↦ F i W * F j W) = average β t Z h (F j) * average β t Z h (F i) := by
  intro F Z h
  obtain ⟨ht,hfix,hs,ho⟩ := protected_core β hr hd c b σ x sep j
  obtain ⟨ha,he⟩ := outer_screen (x j) (3*R/5-d)
  rw [← he]
  refine factor β t θ (source_cont _ _ _ _ _ _) (source_cont _ _ _ _ _ _)
    (source_cont _ _ _ _ _ _) blank ha ht ?_ hfix hs (ho i hi) U
  rw [he]
  exact fun l h ↦ Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,(actual_shells hd (x j)).1 h⟩

theorem held_cross (β t θ : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) (U : Ω) :
    let S := localHead β R c b σ x
    let B := edge β u v
    let Z := fun W ↦ origin β R c b σ x u v W + θ * B W
    let h := fasten (rim x R d) u U
    average β t Z h S = redraw β t S (shell x (3*R/5-d)) u S U ∧
    average β t Z h (fun W ↦ B W * S W) = average β t Z h S * average β t Z h B := by
  intro S B Z h
  let k := 3*R/5-d
  have hk : k ≤ 4 * R / 5 := by unfold k; omega
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hy : Continuous (origin β R c b σ x u v) := mixed_cont β hs u v
  have ho := WilsonInnerRecord4D.edge_fixed β hk hu hv
  obtain ⟨ha,he⟩ := outer_screen x (3*R/5-d)
  rw [← he]
  refine factor β t θ hy hs (edge_cont β u v) u ha (inside_rim x R d) ?_ ?_ ?_ ho U
  · rw [he]
    exact (actual_shells hd x).1
  · intro V W e
    apply outside_fixed (· ∈ outer x (3*R/5-d+1)) _ V W e
    intro l hl
    have h₀ := (Finset.mem_filter.mp hl).2
    exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
      (fun _ ↦ show R/2+2 < torusInfDist M x l.1 by omega)).2
  intro V
  refine ⟨B V,fun W ↦ ?_⟩
  exact (mix β S u v _).trans (congrArg (_ + ·) (ho V W))

theorem joint_record (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) (U : Ω) :
    let Y := source β R c b σ x
    let F := fun i ↦ localHead β R c (b i) (σ i) (x i)
    let T := joined x R d
    let A := fun i ↦ shell (x i) (3*R/5-d)
    redraw β t Y T blank Y U = ∑ i, redraw β t (F i) (A i) blank (F i) U ∧
    vWall β t Y blank T U = ∑ i, vWall β t (F i) blank (A i) U := by
  intro Y F T A
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hf (i) : Continuous (F i) := source_cont _ _ _ _ _ _
  have hsum : Y = fun W ↦ ∑ i, F i W := by
    funext W
    simp [Y,F,localHead,source,amplitude]
  have hm : (fun r ↦ redraw β r Y T blank Y U) =
      fun r ↦ ∑ i, redraw β r (F i) (A i) blank (F i) U := by
    funext r
    calc
      _ = ∑ i, redraw β r Y T blank (F i) U := by
        exact (congrArg (fun f ↦ average β r Y (fasten T blank U) f) hsum).trans
          (sum_mean β r hy _ hf Finset.univ)
      _ = _ := Finset.sum_congr rfl fun i _ ↦
        congrFun (one_inside β r hr hd c b σ x sep i) U
  refine ⟨congrFun hm t,?_⟩
  have h : HasDerivAt (fun r ↦ redraw β r Y T blank Y U) (vWall β t Y blank T U) t :=
    mean_deriv β _ hy t
  rw [hm] at h
  exact h.unique (HasDerivAt.fun_sum fun i _ ↦ mean_deriv β (fasten (A i) blank U) (hf i) t)

theorem held_record (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) (U : Ω) :
    vWall β t (origin β R c b σ x u v) u (rim x R d) U =
      vWall β t (localHead β R c b σ x) u (shell x (3*R/5-d)) U +
      vWall β t (edge β u v) u (shell x (3*R/5+d)) U := by
  let S := localHead β R c b σ x
  let B := edge β u v
  let Y := origin β R c b σ x u v
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hy : Continuous Y := mixed_cont β hs u v
  have h : HasDerivAt (fun r ↦ redraw β r Y (rim x R d) u Y U)
      (vWall β t Y u (rim x R d) U) t := mean_deriv β _ hy t
  have he : (fun r ↦ redraw β r Y (rim x R d) u Y U) =
      fun r ↦ redraw β r S (shell x (3*R/5-d)) u S U +
        redraw β r B (shell x (3*R/5+d)) u B U :=
    funext fun r ↦ rim_mean β r hr hd c b σ x hu hv U
  rw [he] at h
  exact h.unique ((mean_deriv β (fasten (shell x (3*R/5-d)) u U) hs t).add
    (mean_deriv β (fasten (shell x (3*R/5+d)) u U) (edge_cont β u v) t))

/-- The inner mean and variance use just H and its own partition function.
The outer expectation uses Y and the original pins, including at 0 and 1. -/
def debitAt (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ)
    (A : Finset L) (t : ℝ) :=
  average β t Y u (vWall β t H u A)

def share (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (H : Ω → ℝ) (A : Finset L) :=
  average β 1 Y u (redraw β 1 H A u H) -
    average β 0 Y u (redraw β 0 H A u H) - ∫ t in (0:ℝ)..1, debitAt β Y u H A t

theorem smooth_record (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (A : Finset L) :
    regular (fun t ↦ vWall β t H u A) := by
  have h₁ := regular_read β hh u A (f := fun _ ↦ H) (hh.comp continuous_snd)
  have h₂ := regular_read β hh u A (f := fun _ U ↦ H U ^ 2)
    (by unfold regular; fun_prop)
  unfold regular at h₁ h₂ ⊢
  exact h₂.sub (h₁.pow 2)

theorem debit_time (β : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    (u : L → Option G) (A : Finset L) :
    IntervalIntegrable (debitAt β Y u H A) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  exact fixed_parameter β hy (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t ↦ vWall β (t:ℝ) H u A) (smooth_record β hh u A)

theorem whole (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    amount β Y u T = share β Y u Y T := by
  have hi := (remaining_cont β hy u).intervalIntegrable (μ := volume) 0 1
  have h : debitAt β Y u Y T =
      fun t ↦ remaining β t Y u - wallEnergy β t Y u T :=
    funext fun t ↦ hidden β t hy u T
  rw [share,h,intervalIntegral.integral_sub hi (energy_time β hy u T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hy t) hi,
    move_through β 1 hy hy u T,move_through β 0 hy hy u T]
  unfold amount
  ring

theorem joint_share (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    amount β Y blank (joined x R d) =
      ∑ i, share β Y blank (localHead β R c (b i) (σ i) (x i)) (shell (x i) (3*R/5-d)) := by
  intro Y
  let F := fun i ↦ localHead β R c (b i) (σ i) (x i)
  let A := fun i ↦ shell (x i) (3*R/5-d)
  let T := joined x R d
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hf (i) : Continuous (F i) := source_cont _ _ _ _ _ _
  have hm (t : ℝ) : average β t Y blank (redraw β t Y T blank Y) =
      ∑ i, average β t Y blank (redraw β t (F i) (A i) blank (F i)) := by
    have h : redraw β t Y T blank Y = fun U ↦
        ∑ i, redraw β t (F i) (A i) blank (F i) U :=
      funext fun U ↦ (joint_record β t hr hd c b σ x sep U).1
    rw [h]
    exact sum_mean β t hy blank
      (F := fun i ↦ redraw β t (F i) (A i) blank (F i))
      (fun i ↦ redraw_cont β t (hf i) (hf i) _ _) _
  have hv : debitAt β Y blank Y T = fun t ↦ ∑ i, debitAt β Y blank (F i) (A i) t := by
    funext t
    have h : vWall β t Y blank T = fun U ↦ ∑ i, vWall β t (F i) blank (A i) U :=
      funext fun U ↦ (joint_record β t hr hd c b σ x sep U).2
    unfold debitAt
    rw [h]
    exact sum_mean β t hy blank (F := fun i ↦ vWall β t (F i) blank (A i))
      (fun i ↦ vWall_cont β t (hf i) _ _) _
  change amount β Y blank T = ∑ i, share β Y blank (F i) (A i)
  rw [whole β hy]
  simp only [share,hm,hv,Finset.sum_sub_distrib]
  rw [intervalIntegral.integral_finsetSum (f := fun i ↦ debitAt β Y blank (F i) (A i))
    (fun i _ ↦ debit_time β hy (hf i) blank (A i))]

theorem held_share (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    amount β Y u (rim x R d) =
      share β Y u (localHead β R c b σ x) (shell x (3*R/5-d)) +
      share β Y u (edge β u v) (shell x (3*R/5+d)) := by
  intro Y
  let S := localHead β R c b σ x
  let B := edge β u v
  let T := rim x R d
  let A := shell x (3*R/5-d)
  let Z := shell x (3*R/5+d)
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hb : Continuous B := edge_cont β u v
  have hy : Continuous Y := mixed_cont β hs u v
  have hm (t : ℝ) : average β t Y u (redraw β t Y T u Y) =
      average β t Y u (redraw β t S A u S) + average β t Y u (redraw β t B Z u B) := by
    have h : redraw β t Y T u Y =
        fun U ↦ redraw β t S A u S U + redraw β t B Z u B U :=
      funext fun U ↦ rim_mean β t hr hd c b σ x hu hv U
    rw [h]
    exact expectation_add β t hy u (redraw_cont β t hs hs A u) (redraw_cont β t hb hb Z u)
  have he : debitAt β Y u Y T = fun t ↦ debitAt β Y u S A t + debitAt β Y u B Z t := by
    funext t
    have h : vWall β t Y u T = fun U ↦ vWall β t S u A U + vWall β t B u Z U :=
      funext fun U ↦ held_record β t hr hd c b σ x hu hv U
    unfold debitAt
    rw [h]
    exact expectation_add β t hy u (vWall_cont β t hs u A) (vWall_cont β t hb u Z)
  change amount β Y u T = share β Y u S A + share β Y u B Z
  rw [whole β hy,share,share,share,hm,hm,he,intervalIntegral.integral_add
    (debit_time β hy hs u A) (debit_time β hy hb u Z)]
  ring

/-- The outside law changes along the clock. After the local subtraction
each term is its covariance with the entire original score. -/
theorem response (β : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    (u : L → Option G) {T A : Finset L}
    (hr : ∀ t, redraw β t Y T u H = redraw β t H A u H) :
    let m := fun t ↦ redraw β t H A u H
    (∀ t : ℝ, HasDerivAt (fun r ↦ average β r Y u (m r))
      (debitAt β Y u H A t + covPath β Y u Set.univ (m t) t) t) ∧
    share β Y u H A = ∫ t in (0:ℝ)..1, covPath β Y u Set.univ (m t) t := by
  intro m
  have he (t) : average β t Y u (m t) = average β t Y u H := by
    unfold m
    rw [← hr,move_through β t hy hh]
  have hc (t) : covPath β Y u Set.univ H t =
      debitAt β Y u H A t + covPath β Y u Set.univ (m t) t := by
    have h₁ (V : Ω) : covPath β Y (fasten T u V) Set.univ H t = vWall β t H u A V := by
      have h := average_deriv β (fasten T u V) hy hh MeasurableSet.univ t
      rw [Set.indicator_univ] at h
      have hm : (fun r ↦ average β r Y (fasten T u V) H) =
          fun r ↦ average β r H (fasten A u V) H := funext fun r ↦ congrFun (hr r) V
      rw [hm] at h
      exact h.unique (mean_deriv β _ hh t)
    have h₂ : vWall β t H u A = fun V ↦ redraw β t Y T u (fun W ↦ H W * Y W) V -
        m t V * redraw β t Y T u Y V := by
      funext V
      unfold m
      rw [← h₁,← hr]
      simp only [covPath,Set.indicator_univ,redraw]
    have hm : Continuous (m t) := redraw_cont β t hh hh _ _
    have hp := pull β t hy u T hm hy (by unfold m; rw [← hr]; exact fixed_read β t Y u T H)
    unfold pairing at hp
    have hp₁ : Continuous (fun W ↦ H W * Y W) := hh.mul hy
    have hp₂ : Continuous (fun V ↦ m t V * redraw β t Y T u Y V) :=
      hm.mul (redraw_cont β t hy hy T u)
    unfold debitAt
    rw [h₂,avg_sub β t hy u (redraw_cont β t hy hp₁ T u) hp₂,hp,move_through β t hy hp₁]
    simp only [covPath,Set.indicator_univ,he]
    ring
  have hd (t) : HasDerivAt (fun r ↦ average β r Y u H) (covPath β Y u Set.univ H t) t := by
    simpa only [Set.indicator_univ] using average_deriv β u hy hh MeasurableSet.univ t
  constructor
  · intro t
    simp_rw [he]
    rw [← hc]
    exact hd t
  have he' : (fun t ↦ covPath β Y u Set.univ (m t) t) =
      fun t ↦ covPath β Y u Set.univ H t - debitAt β Y u H A t := by
    funext t
    linarith only [hc t]
  have hi := (cov_cont β u hy hh MeasurableSet.univ).intervalIntegrable (μ := volume) 0 1
  change average β 1 Y u (m 1) - average β 0 Y u (m 0) - _ = _
  rw [he,he,he',intervalIntegral.integral_sub hi (debit_time β hy hh u A),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi]

theorem joint_current (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    let F := fun j ↦ localHead β R c (b j) (σ j) (x j)
    amount β Y blank (joined x R d) =
      ∑ j, ∫ t in (0:ℝ)..1, covPath β Y blank Set.univ
        (redraw β t (F j) (shell (x j) (3*R/5-d)) blank (F j)) t := by
  intro Y F
  refine (joint_share β hr hd c b σ x sep).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (response β (source_cont _ _ _ _ _ _) (source_cont _ _ _ _ _ _) blank
    (T := joined x R d) (fun t ↦ one_inside β t hr hd c b σ x sep j)).2

theorem held_current (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    let S := localHead β R c b σ x
    let B := edge β u v
    amount β Y u (rim x R d) =
      (∫ t in (0:ℝ)..1, covPath β Y u Set.univ (redraw β t S (shell x (3*R/5-d)) u S) t) +
      ∫ t in (0:ℝ)..1, covPath β Y u Set.univ (redraw β t B (shell x (3*R/5+d)) u B) t := by
  intro Y S B
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hb : Continuous B := edge_cont β u v
  have hy : Continuous Y := mixed_cont β hs u v
  let T := rim x R d
  have h₁ (t : ℝ) : redraw β t Y T u S = redraw β t S (shell x (3*R/5-d)) u S := by
    funext U
    simpa only [zero_mul,add_zero,redraw,Y,T,S] using (held_cross β t 0 hr hd c b σ x hu hv U).1
  have h₂ (t : ℝ) : redraw β t Y T u B = redraw β t B (shell x (3*R/5+d)) u B := by
    funext U
    have he : redraw β t Y T u Y U = redraw β t Y T u S U + redraw β t Y T u B U := by
      exact (congrArg (average β t Y (fasten T u U)) (show Y = fun V ↦ S V + B V from
        funext (mix β S u v))).trans (expectation_add β t hy _ hs hb)
    rw [h₁] at he
    exact add_left_cancel (he.symm.trans (rim_mean β t hr hd c b σ x hu hv U))
  exact (held_share β hr hd c b σ x hu hv).trans
    (congrArg₂ (· + ·) (response β hy hs u h₁).2 (response β hy hb u h₂).2)

/-- A local upper price. The same normalized single-source variance is
subtracted throughout, even if the two endpoint expectations are taken
under different simultaneous tilts. -/
def floorV (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (A : Finset L) (t : ℝ) :=
  sInf (vWall β t H u A '' Set.univ)

def localPrice (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (A : Finset L) :=
  sSup (redraw β 1 H A u H '' Set.univ) -
    sInf (redraw β 0 H A u H '' Set.univ) - ∫ t in (0:ℝ)..1, floorV β H u A t

theorem local_floor (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (A : Finset L) :
    IntervalIntegrable (floorV β H u A) volume 0 1 ∧
      ∀ (t : ℝ) (V : Ω), floorV β H u A t ≤ vWall β t H u A V := by
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact isCompact_univ.continuous_sInf
      (f := fun t : I₁ ↦ vWall β (t:ℝ) H u A) (smooth_record β hh u A)
  intro t V
  exact csInf_le (isCompact_univ.image (vWall_cont β t hh u A)).bddBelow
    (Set.mem_image_of_mem _ (Set.mem_univ V))

theorem paid (β : ℝ) {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    (u : L → Option G) (A : Finset L) :
    share β Y u H A ≤ localPrice β H u A := by
  have lo (t : ℝ) {f : Ω → ℝ} (hf : Continuous f) {a : ℝ} (h : ∀ U, a ≤ f U) :
      a ≤ average β t Y u f := by
    simpa only [mean_on_fiber β t hy u (fun _ ↦ a) a (fun _ ↦ rfl)] using
      ordered_mean β t hy u (f := fun _ ↦ a) continuous_const hf h
  apply sub_le_sub
  · apply sub_le_sub
    · let f := redraw β 1 H A u H
      let z := sSup (f '' Set.univ)
      have hf : Continuous f := redraw_cont β 1 hh hh A u
      have hz (V : Ω) : f V ≤ z := le_csSup (isCompact_univ.image hf).bddAbove
        (Set.mem_image_of_mem f (Set.mem_univ V))
      exact (ordered_mean β 1 hy u hf (g := fun _ ↦ z) continuous_const hz).trans_eq
        (mean_on_fiber β 1 hy u (fun _ ↦ z) z (fun _ ↦ rfl))
    · have hf := redraw_cont β 0 hh hh A u
      exact lo 0 hf fun V ↦ csInf_le (isCompact_univ.image hf).bddBelow
        (Set.mem_image_of_mem _ (Set.mem_univ V))
  obtain ⟨hi,h⟩ := local_floor β hh u A
  exact intervalIntegral.integral_mono_on zero_le_one hi (debit_time β hy hh u A)
    fun t _ ↦ lo t (vWall_cont β t hh u A) (h t)

/-- Express the local price at any one reference record. In particular
a common, possibly extensive, variance profile disappears exactly. -/
theorem compensated (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (A : Finset L) (V : Ω) :
    localPrice β H u A =
      (sSup (redraw β 1 H A u H '' Set.univ) - redraw β 1 H A u H V) +
      (redraw β 0 H A u H V - sInf (redraw β 0 H A u H '' Set.univ)) +
      ∫ t in (0:ℝ)..1, (vWall β t H u A V - floorV β H u A t) := by
  have hi : IntervalIntegrable (fun t ↦ vWall β t H u A V) volume 0 1 :=
    (remaining_cont β hh (fasten A u V)).intervalIntegrable _ _
  have he : (∫ t in (0:ℝ)..1, vWall β t H u A V) =
      redraw β 1 H A u H V - redraw β 0 H A u H V :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ mean_deriv β (fasten A u V) hh t) hi
  rw [intervalIntegral.integral_sub hi (local_floor β hh u A).1,he,localPrice]
  ring

theorem common_core (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) :
    let H := localHead β R c b σ x
    let A := shell x (3*R/5-d)
    localPrice β H u A = localPrice β H blank A := by
  intro H A
  let k := 3*R/5-d
  have hh : Continuous H := source_cont _ _ _ _ _ _
  have he (t : ℝ) : redraw β t H A u H = redraw β t H A blank H := by
    have hk : R/2+2 ≤ k := by unfold k;omega
    change redraw β t H (shell x k) u H = redraw β t H (shell x k) blank H
    rw [← WilsonInnerRecord4D.head_shield β t hk c b σ x u,
      ← WilsonInnerRecord4D.head_shield β t hk c b σ x blank]
    funext U
    have hp : fasten (outer x k) u U = fasten (outer x k) blank U := by
      funext l
      by_cases hl : l ∈ outer x k
      · simp [fasten,hl]
      have hd' : torusInfDist M x l.1 < k := by
        by_contra! hg
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
      simp [fasten,hl,(hu l).mpr (by unfold k at hd';omega),blank]
    simp only [redraw,hp]
  have hf : floorV β H u A = floorV β H blank A := by
    funext t
    have h : vWall β t H u A = vWall β t H blank A := by
      funext V
      have e : HasDerivAt (fun r ↦ redraw β r H A u H V) (vWall β t H u A V) t :=
        mean_deriv β _ hh t
      simp_rw [he] at e
      exact e.unique (mean_deriv β (fasten A blank V) hh t)
    rw [floorV,floorV,h]
  simp only [localPrice,he,hf]

def innerPrice (β : ℝ) (R d : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) :=
  localPrice β (localHead β R c b σ x) blank (shell x (3*R/5-d))

def outerPrice (β : ℝ) (R d : ℕ) (x : Λ) (u v : L → Option G) :=
  localPrice β (edge β u v) u (shell x (3*R/5+d))

theorem joint_price (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    amount β (source β R c b σ x) blank (joined x R d) ≤
      ∑ j, innerPrice β R d c (b j) (σ j) (x j) := by
  refine (joint_share β hr hd c b σ x sep).trans_le (Finset.sum_le_sum fun j _ ↦ ?_)
  exact paid β (source_cont _ _ _ _ _ _) (source_cont _ _ _ _ _ _) blank _

theorem held_price (β : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    amount β (origin β R c b σ x u v) u (rim x R d) ≤
      innerPrice β R d c b σ x + outerPrice β R d x u v := by
  have hs : Continuous (localHead β R c b σ x) := source_cont _ _ _ _ _ _
  have hy : Continuous (origin β R c b σ x u v) := mixed_cont β hs u v
  refine (held_share β hr hd c b σ x hu hv).trans_le (add_le_add ?_ ?_)
  · exact (paid β hy hs u _).trans_eq (common_core β hr hd c b σ x hu)
  exact paid β hy (edge_cont β u v) u _

/-- The signed loss remaining in the collar can be subtracted at the
actual peak. Both independent extensions in the second square are
drawn at the original tilt. -/
theorem collar (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    {T Z : Finset L} (hz : Bridges β Y u T Z) {B : ℝ}
    (hp : amount β Y u T ≤ B) :
    nextAmount β Y u T Z - amount β Y u T / 6 ≤ 5 / 6 * B -
      ∫ t in (0:ℝ)..1, cost2 β t Y u (fun U ↦ wallSignal β t Y u T U -
        redraw β t Y Z u (wallSignal β t Y u T) U) := by
  have h (t : ℝ) := (WilsonNextWall4D.signed_balance β t hy hz).1
  have e : (fun t ↦ cost2 β t Y u (fun U ↦ wallSignal β t Y u T U -
      redraw β t Y Z u (wallSignal β t Y u T) U)) =
      fun t ↦ wallEnergy β t Y u T - nextAt β t Y u T Z := funext h
  rw [e,intervalIntegral.integral_sub (energy_time β hy u T) (next_time β hy u T Z)]
  unfold amount nextAmount at *
  linarith only [hp]

/-- The only pinned row that a crossing plaquette can read lies at r+1.
The other pinned faces contribute an arbitrary additive constant. -/
theorem remote_constant (β : ℝ) {r : ℕ} {x : Λ} {u v : L → Option G}
    (hu : throughRadius x r u) (hv : throughRadius x r v)
    (he : ∀ l : L, torusInfDist M x l.1 = r+1 → u l = v l) (U : Ω) :
    edge β u v U = edge β u v 1 := by
  unfold edge
  rw [face_sum,face_sum]
  apply congrArg (fun y : ℝ ↦ 0 + β * y)
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ∃ e ∈ plaqBoundary p, torusInfDist M x e.1 ≤ r
  · obtain ⟨e,he',hd⟩ := h
    have h₀ (W : Ω) :
        plaquetteHolonomy4D (fill v W) p = plaquetteHolonomy4D (fill u W) p := by
      apply face_local
      intro l hl
      have h₁ := face_dist p he' hl
      have h₂ := torusInfDist_triangle x e.1 l.1
      by_cases hd' : torusInfDist M x l.1 ≤ r
      · simp [fill,(hu l).mpr hd',(hv l).mpr hd']
      simp [fill,he l (by omega)]
    simp only [edgeTerm,h₀,sub_self]
  have eq (w : L → Option G) (hw : throughRadius x r w) :
      plaquetteHolonomy4D (fill w U) p = plaquetteHolonomy4D (fill w 1) p := by
    apply face_local
    intro l hl
    cases e : w l with
    | none => exact (h ⟨l,hl,(hw l).mp e⟩).elim
    | some z => simp [fill,e]
  rw [edgeTerm,edgeTerm,eq u hu,eq v hv]

theorem remote_zero (β : ℝ) (R d : ℕ) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (he : ∀ l : L, torusInfDist M x l.1 = 4 * R / 5 + 1 → u l = v l) :
    outerPrice β R d x u v = 0 := by
  let B := edge β u v
  let T := shell x (3*R/5+d)
  have hb : Continuous B := edge_cont β u v
  have hm (t : ℝ) : redraw β t B T u B = fun _ ↦ B 1 :=
    funext fun _ ↦ mean_on_fiber β t hb _ B _ (fun _ ↦ remote_constant β hu hv he _)
  have hv' (t : ℝ) : vWall β t B u T = fun _ ↦ 0 := by
    funext V
    have h : HasDerivAt (fun s ↦ redraw β s B T u B V) (vWall β t B u T V) t :=
      mean_deriv β _ hb t
    simp_rw [hm] at h
    exact h.unique (hasDerivAt_const t (B 1))
  change localPrice β B u T = 0
  simp [localPrice,hm,floorV,hv']

/- The comparison holds simultaneously at every allowed distance, with
no condition on either local price. A uniform bound for the signed price
at a suitable distance is still required. -/
set_option maxHeartbeats 1800000 in
-- Instantiate all five pass comparisons for both experiments under one eventual quantifier.
theorem physical_local {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    let B' := ∑ j, outerPrice β R d (x j) (u j) (v j)
    A ≤ 2*(B + B') ∧ C ≤ 6*(B + B') + ε*n/4 := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_ends (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 * D + 256)] with m hm hx hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hqR : q * R ≤ 1 := hm.1
  have hq' : q ≤ 1 / 2 := by
    have ha : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
    linarith only [hqR,mul_le_mul_of_nonneg_left ha hq]
  refine ⟨hqR,by unfold J;omega,?_⟩
  intro n b σ x sep d hl hu B
  have hp : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j e ↦ hx.2.2.2 _ _ (sep i j e)
  have pay {Y : (Link4D (cube4 M₂) → G) → ℝ} (hc : Continuous Y)
      (u : Link4D (cube4 M₂) → Option G) (T : ℕ → Finset (Link4D (cube4 M₂)))
      (hw : ∀ i j, i < j → j ≤ R / 32 → Bridges β Y u (T i) (T j))
      {H : ℝ} (hh : amount β Y u (T d) ≤ H) :
      allEnds β q Y u (fun i ↦ T (i * D)) ≤ 2*H := by
    apply (five_peak β hq hq' hc u T (R := R) (le_trans hl hu) hw).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ hh
    rcases hl.eq_or_lt with he|he
    · rw [he]
    exact amount_order β hc (hw _ _ he hu)
  refine ⟨pay (source_cont _ _ _ _ _ _) blank (joined x R)
    (fun _ _ h₁ h₂ ↦ joint_bridge β hr c b σ x hp h₁ h₂)
    (joint_price β hr hu c b σ x hp),?_⟩
  intro u v h₁ h₂ E he Y Z A C B'
  have ha : A ≤ 2*(B+B') := by
    unfold A B B'
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hw : nearPair (x j) R D = fun i ↦ rim (x j) R (i * D) := by
      funext i
      ext l
      simp [nearPair,rim]
    rw [hw]
    exact pay (mixed_cont _ (source_cont _ _ _ _ _ _) _ _) (u j) (rim (x j) R)
      (fun _ _ h₃ h₄ ↦ held_bridge β hr c (b j) (σ j) (x j) (h₁ j) (h₂ j) h₃ h₄)
      (held_price β hr hu c (b j) (σ j) (x j) (h₁ j) (h₂ j))
  have hclean : C ≤ 3*A + ε*n/4 := (hm.2 n b σ x sep u v h₁ h₂ E he).1
  exact ⟨ha,by linarith only [ha,hclean]⟩

end
end Aperanton.WilsonLocalDebit4D
