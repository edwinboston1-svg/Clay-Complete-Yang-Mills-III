import Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D

/-!
# Resample separated columns of the Wilson strip

Two different spatial bonds that share no spatial plaquette have
commuting conditional expectations along their full time columns.
For any family of such bonds, the product is the joint conditional
expectation. No independence of the exterior fields is required.

To compare tests at different times, telescope over the columns.
An earlier update preserves which times a test reads on every
remaining column. This allows the same covariance estimate at each
step without increasing the required time separation.
-/

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (Route patch norm_pos)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D renaming norm → marginal
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (Ignores pairing pairing_comm renew renewed renew_test square_cost)
open Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D
  (Incident colour parallel_face)
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D
open Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D (Uniform)
open Aperanton.DistantTestsOfAConditionallyResampledWilsonLine4D
  (Reads Bounded renew_bounded separated)

namespace Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep
variable {S : Fin 3 → ℕ} {N : ℕ}
local notation "Z" => Link3D S
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "I" => Ioo 0 N

def Separate (e d : Z) : Prop := e ≠ d ∧ ∀ p, Incident p e → ¬ Incident p d

theorem Separate.symm {e d : Z} (h : Separate e d) : Separate d e :=
  ⟨h.1.symm, fun p hd he ↦ h.2 p he hd⟩

theorem separate_colour (hS : ∀ i, 2 ∣ S i) {e d : Z} (hne : e ≠ d)
    (h : colour hS e = colour hS d) : Separate e d :=
  ⟨hne, parallel_face hS (congrArg Prod.fst h) (congrArg Prod.snd h) hne⟩

theorem swap_lines {e d : Z} (he : e ≠ d) (s u : Finset ℕ) (a b c : Ω) :
    patch (straight d) u (patch (straight e) s a b) c =
      patch (straight e) s (patch (straight d) u a c) b := by
  funext i
  by_cases hi : i.val ∈ s <;> by_cases hj : i.val ∈ u <;>
    simp [patch, hi, hj, straight, replaceField, Function.update_comm he]

theorem other_face {e : Z} {a b : Ω} (h : Same e a b)
    {p : Plaquette3D S} (he : ¬ Incident p e) (i : ℕ) :
    plaquetteHolonomy3D (coord i a).1 p = plaquetteHolonomy3D (coord i b).1 p := by
  unfold Incident at he
  push Not at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  have hh := (h.2.2 i).2
  dsimp only [plaquetteHolonomy3D]
  rw [hh _ h₁.symm, hh _ h₂.symm, hh _ h₃.symm, hh _ h₄.symm]

def temporal (a : Ω) (i : ℕ) (d : Z) :=
  gauge3D (coord i a).2 (coord i a).1 d * ((coord (i + 1) a).1 d)⁻¹

theorem other_link {e : Z} {a b : Ω} (h : Same e a b)
    {d : Z} (he : d ≠ e) (i : ℕ) : temporal a i d = temporal b i d := by
  unfold temporal gauge3D
  rw [(h.2.2 i).1, (h.2.2 i).2 d he, (h.2.2 (i + 1)).2 d he]

variable [∀ i, NeZero (S i)]
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N

section Factor
variable {e d : Link3D S} {a b c z : History S N}
    (h : Separate e d) (hb : Same e a b) (hc : Same d a c)
    (hz : Same e c z) (hw : Same d b z)

def faceWeight (t : ℝ) (i : ℕ) (a : Ω) (p : Plaquette3D S) :=
  wilson t (plaquetteHolonomy3D (coord i a).1 p)

include h hb hc hz hw in
omit [∀ i, NeZero (S i)] in
theorem face_product (t : ℝ) (i : ℕ) (p : Plaquette3D S) :
    faceWeight t i a p * faceWeight t i z p = faceWeight t i b p * faceWeight t i c p := by
  unfold faceWeight
  by_cases he : Incident p e
  · have hd := h.2 p he
    rw [other_face hc hd, other_face hw hd, mul_comm]
  · rw [other_face hb he, other_face hz he]

include h hb hc hz hw in
omit [∀ i, NeZero (S i)] in
theorem temporal_product (t : ℝ) (i : ℕ) (f : Z) :
    wilson t (temporal a i f) * wilson t (temporal z i f) =
      wilson t (temporal b i f) * wilson t (temporal c i f) := by
  by_cases he : f = e
  · subst f
    rw [other_link hc h.1, other_link hw h.1, mul_comm]
  · rw [other_link hb he, other_link hz he]

def slice (t : ℝ) (i : ℕ) (a : Ω) := full t (coord i a) (coord (i + 1) a)

include h hb hc hz hw in
theorem slice_product (t : ℝ) (i : ℕ) :
    slice t i a * slice t i z = slice t i b * slice t i c := by
  have hp : (∏ p, faceWeight t i a p * faceWeight t i z p) =
      ∏ p, faceWeight t i b p * faceWeight t i c p :=
    prod_congr rfl fun p _ ↦ face_product h hb hc hz hw t i p
  have ht : (∏ f, wilson t (temporal a i f) * wilson t (temporal z i f)) =
      ∏ f, wilson t (temporal b i f) * wilson t (temporal c i f) :=
    prod_congr rfl fun f _ ↦ temporal_product h hb hc hz hw t i f
  simp only [prod_mul_distrib] at hp ht
  unfold slice full
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ _ (∏ f, wilson t (plaquetteHolonomy3D
    (coord i c).1 f))]
  exact congrArg₂ (· * ·) hp ht

def bulk (t : ℝ) (a : Ω) := ∏ i ∈ range N, slice t i a

include h hb hc hz hw in
theorem bulk_product (t : ℝ) : bulk t a * bulk t z = bulk t b * bulk t c := by
  unfold bulk
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ slice_product h hb hc hz hw t i

end Factor

variable {β : ℝ} {m : ℕ} {q : Modes S m} (ht : 0 ≤ β)
    (hq : gramEig G S R β m q = gramTopEig G S R β m) (x : Config S)

local notation "Q" => cylinder ht hq x N
local notation "hc" => cylinder_cont ht hq x N
local notation "hp" => cylinder_pos ht hq x N

theorem common_ends (a : Ω) :
    ∃ K : ℝ, ∀ b, coord 0 a = coord 0 b → coord N a = coord N b →
      Q b = K * bulk β b := by
  let h (i : ℕ) := half (wilson β) (coord i a).1
  let E := ends ht hq x N (coord 0 a).1 (coord N a).1
  refine ⟨E * (h N / h 0), ?_⟩
  intro b hl hr
  have hz : 0 < h 0 := Real.sqrt_pos.2 (prod_pos fun _ _ ↦ Real.exp_pos _)
  have ha := move_all β b N
  rw [← hl, ← hr] at ha
  change body (wilson β) N b * h 0 = bulk β b * h N at ha
  have he : body (wilson β) N b = h N / h 0 * bulk β b := by
    apply mul_right_cancel₀ hz.ne'
    rw [ha, mul_right_comm _ (bulk _ _), div_mul_cancel₀ _ hz.ne', mul_comm]
  unfold Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D.cylinder
  rw [← hl, ← hr, he, mul_assoc]

theorem cylinder_product {e d : Z} {a b c z : Ω}
    (h : Separate e d) (hb : Same e a b) (hd : Same d a c) (hz : Same e c z) (hw : Same d b z) :
    Q a * Q z = Q b * Q c := by
  obtain ⟨K,hK⟩ := common_ends ht hq x a
  rw [hK a rfl rfl, hK z (hd.1.trans hz.1) (hd.2.1.trans hz.2.1),
    hK b hb.1 hb.2.1, hK c hd.1 hd.2.1, mul_mul_mul_comm,
    mul_mul_mul_comm K (bulk β b), bulk_product h hb hd hz hw]

def updateLine (e : Z) (f : Y) := renew hc hp (straight e) I f

theorem marginal_swap {e d : Z} (h : Separate e d) {s : Finset ℕ} (hs : s ⊆ I)
    (a b : Ω) {f : Ω → ℝ} (hf : Ignores (straight e) s f) :
    Q a * marginal (straight d) I (fun y ↦ Q y * f y) (patch (straight e) s a b) =
      Q (patch (straight e) s a b) * marginal (straight d) I (fun y ↦ Q y * f y) a := by
  unfold marginal
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  dsimp only
  have h₁ := (Same.refl e a).patch_right hs b
  have h₂ := (Same.refl d a).patch_right (show I ⊆ I from Subset.rfl) c
  have h₃ := (Same.refl e (patch (straight d) I a c)).patch_right hs b
  have h₄ := (Same.refl d (patch (straight e) s a b)).patch_right (show I ⊆ I from Subset.rfl) c
  rw [swap_lines h.1] at h₄
  rw [swap_lines h.1, hf _ _, ← mul_assoc, ← mul_assoc, cylinder_product ht hq x h h₁ h₂ h₃ h₄]

theorem ignores_update {e d : Z} (h : Separate e d) {s : Finset ℕ} (hs : s ⊆ I)
    {f : Y} (hf : Ignores (straight e) s f) :
    Ignores (straight e) s (updateLine ht hq x d f) := by
  intro a b
  have he := marginal_swap ht hq x h hs a b hf
  have hd := marginal_swap ht hq x h hs a b (f := fun _ ↦ 1) (fun _ _ ↦ rfl)
  simp only [mul_one] at hd
  change marginal (straight d) I (fun y ↦ Q y * f y) (patch (straight e) s a b) /
      marginal (straight d) I Q (patch (straight e) s a b) =
    marginal (straight d) I (fun y ↦ Q y * f y) a / marginal (straight d) I Q a
  rw [← mul_div_mul_left _ _ (hp a).ne', he, hd, mul_div_mul_left _ _ (hp _).ne']

theorem reads_update {e d : Z} (h : Separate e d) {i : ℕ} {f : Y} (hf : Reads e N i f) :
    Reads e N i (updateLine ht hq x d f) :=
  fun s hs hi ↦ ignores_update ht hq x h hs (hf s hs hi)

def layer (L : List Z) (f : Y) : Y :=
  L.foldr (updateLine ht hq x) f

def Omits (L : List Z) (f : Y) := ∀ e ∈ L, Ignores (straight e) I f

def LocalAt (L : List Z) (i : ℕ) (f : Y) := ∀ e ∈ L, Reads e N i f

theorem layer_nil (f : Y) : layer ht hq x [] f = f := rfl

theorem layer_cons (e : Z) (L : List Z) (f : Y) :
    layer ht hq x (e :: L) f = updateLine ht hq x e (layer ht hq x L f) := rfl

theorem layer_bounded (L : List Z) {f : Y} (h : Bounded f) : Bounded (layer ht hq x L f) := by
  induction L with
  | nil => exact h
  | cons e L ih => exact renew_bounded hc hp (straight e) I ih

theorem layer_omits {L : List Z} (h : L.Pairwise Separate) (f : Y) :
    Omits L (layer ht hq x L f) := by
  induction L with
  | nil => exact fun _ hi ↦ False.elim (List.not_mem_nil hi)
  | cons e L ih =>
    obtain ⟨hd,hl⟩ := List.pairwise_cons.mp h
    intro d he
    rcases List.mem_cons.mp he with rfl|he
    · exact renewed hc hp _ _ _
    · exact ignores_update ht hq x (hd d he).symm Subset.rfl (ih hl d he)

theorem layer_reads {L : List Z} {e : Z} (h : ∀ d ∈ L, Separate e d)
    {i : ℕ} {f : Y} (hf : Reads e N i f) :
    Reads e N i (layer ht hq x L f) := by
  induction L with
  | nil => exact hf
  | cons d L ih =>
    exact reads_update ht hq x (h d List.mem_cons_self)
      (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

theorem layer_test (L : List Z) (f g : Y) (h : Omits L g) :
    pairing Q g (layer ht hq x L f) = pairing Q g f := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [layer_cons, updateLine, renew_test hc hp _ _ _ g (h e List.mem_cons_self)]
    exact ih fun d hd ↦ h d (List.mem_cons_of_mem _ hd)

theorem layer_symm {L : List Z} (h : L.Pairwise Separate) (f g : Y) :
    pairing Q f (layer ht hq x L g) = pairing Q g (layer ht hq x L f) := by
  rw [pairing_comm, ← layer_test ht hq x L f _ (layer_omits ht hq x h g),
    pairing_comm, layer_test ht hq x L g _ (layer_omits ht hq x h f), pairing_comm]

theorem layer_best {L : List Z} (h : L.Pairwise Separate) (f g : Y) (hg : Omits L g) :
    cost πN Q f (layer ht hq x L f) + cost πN Q (layer ht hq x L f) g = cost πN Q f g := by
  have he := layer_test ht hq x L f _ (layer_omits ht hq x h f)
  have hh := layer_test ht hq x L f g hg
  rw [pairing_comm Q _ f] at he
  rw [pairing_comm Q g, pairing_comm Q g] at hh
  rw [square_cost hc, square_cost hc, square_cost hc, he, hh]
  ring

theorem layer_unique {L K : List Z} (h : L.Pairwise Separate) (h' : K.Pairwise Separate)
    (he : ∀ i, i ∈ L ↔ i ∈ K) (f : Y) :
    layer ht hq x L f = layer ht hq x K f := by
  let g := layer ht hq x L f
  let q' := layer ht hq x K f
  have hg : Omits K g := fun i hi ↦ layer_omits ht hq x h f i ((he i).mpr hi)
  have hk : Omits L q' := fun i hi ↦ layer_omits ht hq x h' f i ((he i).mp hi)
  have ha : cost πN Q f g + cost πN Q g q' = cost πN Q f q' := layer_best ht hq x h f q' hk
  have hb : cost πN Q f q' + cost πN Q q' g = cost πN Q f g := layer_best ht hq x h' f g hg
  have hn : 0 ≤ cost πN Q q' g :=
    integral_nonneg fun _ ↦ mul_nonneg (hp _).le (sq_nonneg _)
  let _ : (πN).IsOpenPosMeasure := by
    unfold product sliceHaar3D siteHaar3D
    infer_instance
  have ht' : Continuous (fun y ↦ Q y * (g y - q' y) ^ 2) :=
    (hc).mul ((g.continuous.sub q'.continuous).pow 2)
  ext a
  change g a = q' a
  by_contra hne
  have hz : 0 < cost πN Q g q' := integral_pos_of_integrable_nonneg_nonzero ht'
    (ht'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y ↦ mul_nonneg (hp y).le (sq_nonneg _))
    (mul_pos (hp a) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).ne'
  linarith only [ha,hb,hn,hz]

theorem layer_cross (hS : ∀ i, 2 ≤ S i) {ε : ℝ} (hε : 0 ≤ ε) {n d : ℕ} (h : Uniform β (1 + ε) n)
    (hd : d = 4 * (n + 1)) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hs : i + d ≤ j ∨ j + d ≤ i)
    {L : List Z} (hl : L.Pairwise Separate) {f g : Y} (hf : Bounded f) (hg : Bounded g)
    (hf' : LocalAt L i f) (hg' : LocalAt L j g) :
    |pairing Q f g - pairing Q f (layer ht hq x L g)| ≤
      L.length * (2 * ε * weight πN Q) := by
  induction L with
  | nil => simp [layer_nil]
  | cons e L ih =>
    obtain ⟨he,hl⟩ := List.pairwise_cons.mp hl
    have hu := ih hl (fun a ha ↦ hf' a (List.mem_cons_of_mem _ ha))
      (fun a ha ↦ hg' a (List.mem_cons_of_mem _ ha))
    have hv := separated e ht hq x hS hε h hd hi hj hs hf (layer_bounded ht hq x L hg)
      (hf' e List.mem_cons_self) (layer_reads ht hq x he (hg' e List.mem_cons_self))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_sub_le _ (pairing Q f (layer ht hq x L g)) _).trans (add_le_add hu hv)

end Aperanton.ConditionalResamplingOfSeparatedColumnsOfTheWilsonStrip4D
