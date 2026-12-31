/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConditionalCorrelationContractionOnWholeLayersOfTheSU2WilsonStrip4D
import Aperanton.MixedWilsonSweepsOnTheTwoLoopIntervals4D

/-!
# One complete sweep of interacting Wilson columns

For a sequence of conditional projections let U denote their composition.
The loss D(f,g) is the initial pairing less the pairing after U. Comparing
this signed form with the sum of the individual losses requires no
commutation between the six spatial colours. Multiplying by the square
root of an endpoint density transfers the comparison to the cyclic weight.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (pairing pairing_comm square_cost)
open Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D (colour row)
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
  (excess factor)
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D (Reads)
open Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D
  (residual_nonneg residual_comm residual_minus residual_self pairing_minus)
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D renaming residual → localEnergy

namespace Aperanton.WilsonSweepContraction

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep
variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ}
local notation "Z" => Link3D S
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N

variable {β : ℝ} {m : ℕ} {q : Modes S m} (ht : 0 ≤ β)
    (hq : gramEig G S R β m q = gramTopEig G S R β m) (x : Config S)

local notation "Q" => cylinder ht hq x N
local notation "hc" => cylinder_cont ht hq x N
local notation "hp" => cylinder_pos ht hq x N
local notation "P" => layer ht hq x
local notation "E" => localEnergy ht hq x
local notation "Plan" => List (List Z)

/-- Apply layers from right to left, as an ordered product of projections. -/
def pass (A : Plan) (f : Y) : Y := A.foldr P f

/-- Signed difference of the two pairings before and after a sweep. -/
def dropForm (A : Plan) (f g : Y) :=
  pairing Q f g - pairing Q (pass ht hq x A f) (pass ht hq x A g)

/-- Sum of the losses when each projection acts on the original test. -/
def total (A : Plan) (f : Y) := (A.map fun L ↦ E L f f).sum

local notation "U" => pass ht hq x
local notation "D" => dropForm ht hq x
local notation "B" => total ht hq x

private lemma cost_nonneg (f g : Y) : 0 ≤ cost πN Q f g :=
  integral_nonneg fun a ↦ mul_nonneg (hp a).le (sq_nonneg _)

private lemma step_loss {L : List Z} (hl : L.Pairwise Separate) (A : Plan) (f : Y) :
    D (L :: A) f f = D A f f + E L (U A f) (U A f) := by
  have he := layer_test ht hq x L (U A f) _ (layer_omits ht hq x hl (U A f))
  rw [pairing_comm Q _ (U A f)] at he
  unfold dropForm localEnergy
  rw [show U (L :: A) f = P L (U A f) from rfl, he]
  ring

private lemma step_total (L : List Z) (A : Plan) (f : Y) :
    B (L :: A) f = E L f f + B A f := by simp [total]

private lemma step_bound {L : List Z} (hl : L.Pairwise Separate) (f v : Y) :
    E L v v + 2 * cost πN Q f (P L v) ≤ 4 * E L f f + 2 * cost πN Q f v := by
  have hn := residual_nonneg ht hq x hl ((v - f) - f)
  have hh (u w : Y) : E L u (w - f) = E L u w - E L u f := by
    rw [residual_comm ht hq x hl u (w - f), residual_minus,
      residual_comm ht hq x hl w, residual_comm ht hq x hl f]
  simp only [residual_minus, hh] at hn
  rw [residual_comm ht hq x hl v f] at hn
  have he := layer_test ht hq x L v _ (layer_omits ht hq x hl v)
  rw [pairing_comm Q _ v] at he
  rw [square_cost hc, square_cost hc, he]
  unfold localEnergy at hn ⊢
  linarith only [hn]

/-- A sweep can lose at most four times the sum of the separate projection losses. -/
theorem pass_le (A : Plan) (ha : ∀ L ∈ A, L.Pairwise Separate) (f : Y) :
    D A f f + 2 * cost πN Q f (U A f) ≤ 4 * B A f := by
  induction A with
  | nil => simp [dropForm, pass, cost, total]
  | cons L A ih =>
    have hl := ha L List.mem_cons_self
    have ht' := ih fun e he ↦ ha e (List.mem_cons_of_mem _ he)
    rw [step_loss ht hq x hl, step_total, show U (L :: A) f = P L (U A f) from rfl]
    linarith only [ht', step_bound ht hq x hl f (U A f)]

private lemma path_step (f v z : Y) (n : ℝ) :
    n * cost πN Q f z ≤
      (n + 1) * cost πN Q f v + n * (n + 1) * cost πN Q v z := by
  have h (u w : Y) : Integrable (fun a ↦ Q a * (u a - w a) ^ 2) πN :=
    ((hc).mul ((u.continuous.sub w.continuous).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold cost
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h f v).const_mul _) ((h v z).const_mul _)]
  refine integral_mono ((h f z).const_mul _)
    (((h f v).const_mul _).add ((h v z).const_mul _)) fun a ↦ ?_
  dsimp only
  linarith only [mul_nonneg (hp a).le (sq_nonneg ((f a - v a) - n * (v a - z a)))]

private lemma path_bound (A : Plan) (ha : ∀ L ∈ A, L.Pairwise Separate) (f : Y) :
    cost πN Q f (U A f) ≤ (A.length : ℝ) * D A f f := by
  induction A with
  | nil => simp [pass, cost]
  | cons L A ih =>
    have hl := ha L List.mem_cons_self
    have h := ih fun e he ↦ ha e (List.mem_cons_of_mem _ he)
    rw [step_loss ht hq x hl, residual_self ht hq x hl, List.length_cons, Nat.cast_succ,
      show U (L :: A) f = P L (U A f) from rfl]
    by_cases he : A = []
    · subst A
      simp [dropForm, pass]
    have hn : 0 < (A.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr he
    apply le_of_mul_le_mul_left _ hn
    linarith only [path_step ht hq x f (U A f) (P L (U A f)) A.length,
      mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (A.length : ℝ) + 1)]

/-- The reverse estimate keeps every colour even if consecutive projections
do not commute. Its constant depends only on the number of layers. -/
theorem total_le (A : Plan) (ha : ∀ L ∈ A, L.Pairwise Separate) (f : Y) :
    2 * B A f ≤ (A.length : ℝ) * (A.length + 1 : ℝ) * D A f f := by
  induction A with
  | nil => simp [total]
  | cons L A ih =>
    have hl := ha L List.mem_cons_self
    have h := ih fun e he ↦ ha e (List.mem_cons_of_mem _ he)
    have hu := path_bound ht hq x (L :: A) ha f
    have hp' := layer_best ht hq x hl f _ (layer_omits ht hq x hl (U A f))
    have he : E L f f ≤ cost πN Q f (U (L :: A) f) := by
      rw [residual_self ht hq x hl, show U (L :: A) f = P L (U A f) from rfl, ← hp']
      exact le_add_of_nonneg_right (cost_nonneg ht hq x _ _)
    have hd : D A f f ≤ D (L :: A) f f := by
      rw [step_loss ht hq x hl]
      exact le_add_of_nonneg_right (residual_nonneg ht hq x hl _)
    rw [step_total]
    rw [List.length_cons, Nat.cast_succ] at hu ⊢
    linarith only [he, hu, h, mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ (A.length : ℝ) * (A.length + 1 : ℝ))]

private lemma affine_pair (a : ℝ) (f g v : Y) :
    pairing Q (a • f - g) v = a * pairing Q f v - pairing Q g v := by
  rw [pairing_minus hc]
  unfold pairing
  rw [← integral_const_mul]
  refine congrArg (· - _) (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

private lemma pass_affine (A : Plan) (ha : ∀ L ∈ A, L.Pairwise Separate)
    (a : ℝ) (f g v : Y) :
    pairing Q (U A (a • f - g)) v = a * pairing Q (U A f) v - pairing Q (U A g) v := by
  induction A generalizing v with
  | nil => exact affine_pair ht hq x a f g v
  | cons L A ih =>
    have he (z : Y) : pairing Q (U (L :: A) z) v = pairing Q (U A z) (P L v) := by
      rw [pairing_comm Q]
      exact layer_symm ht hq x (ha _ List.mem_cons_self) v (U A z)
    rw [he, he, he]
    exact ih (fun e he ↦ ha e (List.mem_cons_of_mem _ he)) _

theorem drop_swap (A : Plan) (f g : Y) : D A f g = D A g f := by
  unfold dropForm
  rw [pairing_comm Q f, pairing_comm Q (U A f)]

private lemma drop_affine (A : Plan) (ha : ∀ L ∈ A, L.Pairwise Separate)
    (a : ℝ) (f g v : Y) :
    D A (a • f - g) v = a * D A f v - D A g v := by
  unfold dropForm
  rw [affine_pair, pass_affine ht hq x A ha]
  ring

private lemma drop_scale (A : Plan) (ha : ∀ L ∈ A, L.Pairwise Separate)
    (a : ℝ) (f v : Y) : D A (a • f) v = a * D A f v := by
  have h := drop_affine ht hq x A ha 0 f 0 v
  simp only [zero_smul, sub_zero, zero_mul, zero_sub] at h
  have h0 : D A 0 v = 0 := by linarith
  simpa only [sub_zero, h0] using drop_affine ht hq x A ha a f 0 v

/-- Every directed spatial bond occurs in one of these six layers. -/
def colours (hS : ∀ i, 2 ∣ S i) : Plan :=
  (Finset.univ : Finset (Fin 3 × ZMod 2)).toList.map fun c ↦ (row hS c).toList

theorem colours_length (hS : ∀ i, 2 ∣ S i) : (colours hS).length = 6 := by
  simp [colours]

theorem colours_cover (hS : ∀ i, 2 ∣ S i) (e : Z) :
    ∃ L ∈ colours hS, e ∈ L := by
  refine ⟨(row hS (colour hS e)).toList, List.mem_map.mpr
    ⟨colour hS e, by simp, rfl⟩, ?_⟩
  simp [row]

theorem colours_valid (hS : ∀ i, 2 ∣ S i) :
    ∀ L ∈ colours hS, L.Pairwise Separate := by
  intro L hL
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hL
  apply List.pairwise_of_forall_sublist
  intro a b h
  have he := h.subset
  have hn := (Finset.nodup_toList _).sublist h
  have ha : colour hS a = c := (Finset.mem_filter.mp
    (Finset.mem_toList.mp (he (by simp : a ∈ [a,b])))).2
  have hb : colour hS b = c := (Finset.mem_filter.mp
    (Finset.mem_toList.mp (he (by simp : b ∈ [a,b])))).2
  exact separate_colour hS (by simpa using hn) (ha.trans hb.symm)


private lemma joint_total (hS : ∀ i, 2 ≤ S i) (n : ℕ)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hs : i + 4 * (n + 1) ≤ j ∨ j + 4 * (n + 1) ≤ i)
    {f g : Y} (hf : ∀ e, Reads e N i f) (hg : ∀ e, Reads e N j g)
    (A : Plan) (ha : ∀ L ∈ A, L.Pairwise Separate) :
    B A f + B A g ≤ (1 + excess (factor β) n) * B A (f - g) := by
  induction A with
  | nil => simp [total]
  | cons L A ih =>
    have hv := (WilsonLayerContraction.wilson_contraction ht hq x hS n hi hj hs
      (ha L List.mem_cons_self) (fun e _ ↦ hf e) (fun e _ ↦ hg e)).2
    have hu := ih (fun e he ↦ ha e (List.mem_cons_of_mem _ he))
    rw [step_total, step_total, step_total]
    linarith only [hu, hv]

/-- A full sweep updates all spatial links. Only the six-layer count enters the price
of passing between a sum of conditional variances and a sequential sweep. -/
theorem sweep_variance (hS : ∀ i, 2 ∣ S i) (n : ℕ)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hs : i + 4 * (n + 1) ≤ j ∨ j + 4 * (n + 1) ≤ i)
    {f g : Y} (hf : ∀ e, Reads e N i f) (hg : ∀ e, Reads e N j g) :
    let A := colours hS
    D A f f + D A g g ≤ 84 * (1 + excess (factor β) n) * D A (f - g) (f - g) := by
  dsimp only
  have h2 : ∀ i, 2 ≤ S i := fun i ↦ Nat.le_of_dvd (NeZero.pos _) (hS i)
  have ha := colours_valid hS
  have hu := joint_total ht hq x h2 n hi hj hs hf hg _ ha
  have hv := total_le ht hq x _ ha (f - g)
  rw [colours_length] at hv
  norm_num at hv
  have he : 0 ≤ 1 + excess (factor β) n := by unfold excess; positivity
  linarith only [hu, mul_le_mul_of_nonneg_left hv he, pass_le ht hq x _ ha f,
    pass_le ht hq x _ ha g, cost_nonneg ht hq x f (U (colours hS) f),
    cost_nonneg ht hq x g (U (colours hS) g)]

/-- Correlation of the lost components of two time slices on the interacting strip.
The factor (K−1)/K is strictly below one for every finite nonnegative coupling.
No side length enters K. -/
theorem sweep_contraction (hS : ∀ i, 2 ∣ S i) (n : ℕ)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hs : i + 4 * (n + 1) ≤ j ∨ j + 4 * (n + 1) ≤ i)
    {f g : Y} (hf : ∀ e, Reads e N i f) (hg : ∀ e, Reads e N j g) :
    let A := colours hS
    let K := 84 * (1 + excess (factor β) n)
    1 < K ∧ K ^ 2 * D A f g ^ 2 ≤ (K - 1) ^ 2 * D A f f * D A g g := by
  intro A K
  constructor
  · have h : 0 ≤ excess (factor β) n := by unfold excess; positivity
    unfold K
    linarith
  have ha := colours_valid hS
  have pol (a : ℝ) : 0 ≤ (K - 1) * D A f f * (a * a) +
      (-(2 * K * D A f g)) * a + (K - 1) * D A g g := by
    have hf' : ∀ e, Reads e N i (a • f) :=
      fun e t hu hv y z ↦ congrArg (a * ·) (hf e t hu hv y z)
    have h := sweep_variance ht hq x hS n hi hj hs hf' hg
    dsimp only at h
    rw [drop_scale ht hq x _ ha, drop_swap ht hq x _ f (a • f),
      drop_scale ht hq x _ ha, drop_affine ht hq x _ ha,
      drop_swap ht hq x _ f (a • f - g), drop_swap ht hq x _ g (a • f - g),
      drop_affine ht hq x _ ha, drop_affine ht hq x _ ha, drop_swap ht hq x _ g f] at h
    unfold K A
    linarith only [h]
  have hu := discrim_le_zero pol
  unfold discrim at hu
  linarith only [hu]

open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D renaming norm → marginal
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D (Ignores)
open Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D (ignore_less)

local notation "I" => Ioo 0 N

/-- Close the time interval by the missing Wilson edge. -/
def periodic (β : ℝ) (a : Ω) :=
  edge (wilson β) (coord N a) (coord 0 a) * body (wilson β) N a

omit [∀ i, NeZero (S i)] in
private lemma endpoint_change (z b : Ω → ℝ) (hz : Continuous z) (hb : Continuous b)
    (hp₁ : ∀ a, 0 < z a) (hp₂ : ∀ a, 0 < b a)
    (hi : ∀ e : Z, Ignores (straight e) I z ∧ Ignores (straight e) I b)
    (f : Ω → ℝ) :
    ∃ r : Y, (∀ e : Z, Ignores (straight e) I r) ∧
      ∀ a, b a * f a * (r a) ^ 2 = z a * f a := by
  refine ⟨⟨fun a ↦ Real.sqrt (z a / b a), (hz.div hb fun a ↦ (hp₂ a).ne').sqrt⟩, ?_, ?_⟩
  · intro e a c
    exact congrArg Real.sqrt (congrArg₂ HDiv.hDiv ((hi e).1 a c) ((hi e).2 a c))
  · intro a
    simp only [ContinuousMap.coe_mk]
    rw [Real.sq_sqrt (div_pos (hp₁ a) (hp₂ a)).le]
    field_simp [(hp₂ a).ne']

private lemma periodic_factor :
    ∃ r : Y, (∀ e : Z, Ignores (straight e) I r) ∧
      ∀ a, Q a * (r a) ^ 2 = periodic β a := by
  let z (a : Ω) := edge (wilson β) (coord N a) (coord 0 a)
  let b (a : Ω) := ends ht hq x N (coord 0 a).1 (coord N a).1
  have h₁ : Continuous (fun a : Ω ↦ (coord N a, coord 0 a)) :=
    (coord_cont N).prodMk (coord_cont 0)
  have h₂ : Continuous (fun a : Ω ↦ ((coord 0 a).1, (coord N a).1)) :=
    (continuous_fst.comp (coord_cont 0)).prodMk (continuous_fst.comp (coord_cont N))
  have hz := (edge_cont (S := S) (wilson_cont β)).comp h₁
  have hb := (ends_cont ht hq x N).comp h₂
  have hp' (a : Ω) := ends_pos ht hq x N (coord 0 a).1 (coord N a).1
  have hz' (a : Ω) := factor_pos (w := wilson β) (fun _ ↦ Real.exp_pos _)
    (gauge3D (coord N a).2 (coord N a).1) (coord 0 a).1
  refine endpoint_change z b hz hb hz' hp' ?_ (body (wilson β) N)
  intro e
  constructor <;> intro a c
  · have hh := (Same.refl e a).patch_right (show I ⊆ I from Subset.rfl) c
    unfold z
    rw [← hh.1, ← hh.2.1]
  · have hh := (Same.refl e a).patch_right (show I ⊆ I from Subset.rfl) c
    unfold b
    rw [← hh.1, ← hh.2.1]

private lemma layer_mul (r : Y) (hr : ∀ e : Z, Ignores (straight e) I r)
    (L : List Z) (f : Y) : P L (r * f) = r * P L f := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [layer_cons, ih, layer_cons]
    ext a
    let g := P L f
    let A := straight e
    change marginal A I (fun b ↦ Q b * (r b * g b)) a / marginal A I Q a =
      r a * (marginal A I (fun b ↦ Q b * g b) a / marginal A I Q a)
    rw [← mul_div_assoc]
    unfold marginal
    rw [← integral_const_mul]
    refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun b ↦ ?_))
    dsimp only [A]
    rw [hr e a b, mul_left_comm]

/-- The signed change of pairing after one sweep under the closed Wilson weight. -/
def periodicDrop (A : Plan) (f g : Y) :=
  pairing (periodic β) f g - pairing (periodic β) (U A f) (U A g)

/-- Under the cyclic product of Wilson transfer weights, a full sweep has
the same correlation bound for its lost components as on the open strip. -/
theorem periodic_sweep_contraction (hS : ∀ i, 2 ∣ S i) (n : ℕ)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hs : i + 4 * (n + 1) ≤ j ∨ j + 4 * (n + 1) ≤ i)
    {f g : Y} (hf : ∀ e, Reads e N i f) (hg : ∀ e, Reads e N j g) :
    let A := colours hS
    let K := 84 * (1 + excess (factor β) n)
    1 < K ∧ K ^ 2 * periodicDrop ht hq x A f g ^ 2 ≤ (K - 1) ^ 2 *
      periodicDrop ht hq x A f f * periodicDrop ht hq x A g g := by
  obtain ⟨r,hr,he⟩ := periodic_factor (N := N) ht hq x
  have hread {l : ℕ} {u : Y} (hu : ∀ e, Reads e N l u) : ∀ e, Reads e N l (r * u) :=
    fun e s hs hi a b ↦ congrArg₂ (· * ·) (ignore_less _ (hr e) hs a b) (hu e s hs hi a b)
  have hpair (u v : Y) : pairing Q (r * u) (r * v) = pairing (periodic β) u v := by
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    simp only [ContinuousMap.mul_apply, ← he a]
    ring
  have hm (A : Plan) (u : Y) : U A (r * u) = r * U A u := by
    induction A with
    | nil => rfl
    | cons L A ih =>
      change P L (U A (r * u)) = r * P L (U A u)
      rw [ih, layer_mul ht hq x r hr]
  have heq (A : Plan) (u v : Y) : D A (r * u) (r * v) = periodicDrop ht hq x A u v := by
    rw [dropForm, periodicDrop, hm, hm, hpair, hpair]
  have hu := sweep_contraction ht hq x hS n hi hj hs (hread hf) (hread hg)
  simpa only [heq] using hu

end Aperanton.WilsonSweepContraction
