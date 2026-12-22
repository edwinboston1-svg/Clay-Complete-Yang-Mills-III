import Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D

/-!
# The untruncated Wilson law and a pair of draws at the same retained field

The first experiment reads two opposite cuts of the same Wilson field.
The second draws one retained field from its full Wilson marginal, then
makes two independent conditional draws, one for each cut. On spaced
observations of the first cut and the full second cut, compare these
two distributions in integral absolute difference. The estimate
includes all retained fields and every value of the observed links.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (viewed viewed_cont viewed_pos viewed_total ratio ratio_pos)
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D (total total_pos)
open Aperanton.RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D
  (separated ratio_le)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
  (independent independent_pos independent_cont independent_total divided
    mix mix_view mix_total mix_cont fixing joint_view joint_independent washed
    fixed fixed_total fixed_cont fixed_pos recover)
open Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D
  (spaced one_patch margin count_patches decay)
open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D
  (strength side fine doubled regular every_late_band pick portion integral_portion
    exact_discard mass_retained)
open Aperanton.CovariantStapledBlockGauge4D (integral_stapledBlockKer)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (retainedWeight)
open Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
  (pinned density_eq)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

namespace Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

local notation "G" => SU2Group

section Density

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS

variable {w : Config S × Config S → ℝ} (hw : Continuous w) (hp : ∀ p, 0 < w p)
  {b : Finset (Link3D S)} {ε : ℝ}

include hw hp in
theorem chain (a b c : E) (p : Ω) :
    ratio w ∅ ∅ c b p = ratio w a ∅ c b p * ratio w ∅ ∅ a b p := by
  have ht := (viewed_pos hw hp a b p).ne'
  have hx := (viewed_pos hw hp a ∅ p).ne'
  unfold ratio
  rw [div_mul_div_comm]
  rw [show viewed c b w p * viewed a ∅ w p * (viewed a b w p * viewed ∅ ∅ w p) =
    (viewed c b w p * viewed ∅ ∅ w p) * (viewed a ∅ w p * viewed a b w p) by ring,
    show viewed c ∅ w p * viewed a b w p * (viewed a ∅ w p * viewed ∅ b w p) =
    (viewed c ∅ w p * viewed ∅ b w p) * (viewed a ∅ w p * viewed a b w p) by ring]
  exact (mul_div_mul_right _ _ (mul_ne_zero hx ht)).symm

private theorem add_error {x y d n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : 0 ≤ n) (he : x ≤ 1 + d) (hf : (1 - n * d) * y ≤ 1) :
    (1 - (n + 1) * d) * (x * y) ≤ 1 := by
  by_cases hp : 0 ≤ 1 - (n + 1) * d
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ hy).trans hf
    refine (mul_le_mul_of_nonneg_left he hp).trans ?_
    nlinarith only [mul_nonneg (add_nonneg hn zero_le_one) (sq_nonneg d)]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (mul_nonneg hx hy)).trans zero_le_one

include hw hp in
theorem one_sided (l : List E) (ht : separated w b ε l)
    (hε : 0 ≤ ε) (he : ε ≤ 1 / 2) (p : Ω) :
    (1 - l.length * (4 * ε)) * ratio w ∅ ∅ (l.foldr (· ∪ ·) ∅) b p ≤ 1 := by
  induction l with
  | nil =>
    simp only [List.length_nil,List.foldr_nil,Nat.cast_zero,zero_mul,sub_zero,one_mul,ratio]
    rw [mul_comm,div_self (by
      exact mul_ne_zero (viewed_pos hw hp _ _ p).ne' (viewed_pos hw hp _ _ p).ne')]
  | cons t ts ih =>
    obtain ⟨hd,hm,hk⟩ := ht
    simp only [List.foldr_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [chain hw hp (ts.foldr (· ∪ ·) ∅)]
    exact add_error (ratio_pos hw hp _ _ _ _ p).le (ratio_pos hw hp _ _ _ _ p).le
      (by positivity) (ratio_le hw hp hd hm hε he p) (ih hk)

def difference (a b : E) (w : Ω → ℝ) :=
  ∫ p, |viewed a b w p - independent w ∅ ∅ a b p| ∂π₂

include hw hp in
theorem deficit (a b : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p, (1 - δ) * ratio w ∅ ∅ a b p ≤ 1) :
    difference a b w ≤ 2 * δ * total w := by
  let f := viewed a b w
  let g := independent w ∅ ∅ a b
  have h₁ : Integrable f π₂ := cInt (viewed_cont hw a b)
  have h₂ : Integrable g π₂ := cInt (independent_cont hw hp ∅ ∅ a b)
  have hx : ∀ p, |f p - g p| ≤ 2 * δ * f p + (g p - f p) := by
    intro p
    have hf : 0 < f p := viewed_pos hw hp _ _ p
    have hg : 0 < g p := independent_pos hw hp _ _ _ _ p
    have hr := h p
    rw [← divided,← mul_div_assoc,div_le_iff₀ hg,one_mul] at hr
    change (1 - δ) * f p ≤ g p at hr
    exact abs_le.mpr ⟨by linarith only [mul_nonneg hδ hf.le],by linarith only [hr]⟩
  refine (integral_mono (h₁.sub h₂).abs ((h₁.const_mul _).add (h₂.sub h₁)) hx).trans_eq ?_
  change (∫ p, 2 * δ * f p + (g p - f p) ∂π₂) = _
  rw [integral_add (h₁.const_mul _) (h₂.sub' h₁),integral_sub h₂ h₁,integral_const_mul]
  unfold f g
  rw [independent_total hw hp (empty_subset a) (empty_subset b),viewed_total hw,
    sub_self,add_zero]
  rfl

include hw hp in
theorem complete (a b : E) : difference a b w ≤ 2 * total w := by
  simpa only [mul_one] using deficit hw hp a b zero_le_one
    (fun p ↦ by rw [sub_self,zero_mul]; exact zero_le_one)

end Density

section Average

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
  {w : Y → Config S × Config S → ℝ} (hw : Continuous (Function.uncurry w))
  (hp : ∀ v p, 0 < w v p)

def error (w : Y → Ω → ℝ) (a b : E) :=
  ∫ p, |viewed a b (mix ν w) p - washed ν w ∅ ∅ a b p| ∂π₂

include hw hp in
theorem average (a b : E) : error ν w a b ≤ ∫ v, difference a b (w v) ∂ν := by
  let r (v : Y) (p : Ω) := viewed a b (w v) p - independent (w v) ∅ ∅ a b p
  have hr : Continuous (Function.uncurry r) :=
    (joint_view hw a b).sub (joint_independent hw hp ∅ ∅ a b)
  have hx : (fun p ↦ viewed a b (mix ν w) p - washed ν w ∅ ∅ a b p) = mix ν r := by
    funext p
    have he : Continuous (fun v : Y ↦ (v,p)) := continuous_id.prodMk continuous_const
    rw [← mix_view ν hw,washed,mix,mix]
    exact (integral_sub (cInt ((joint_view hw a b).comp he))
      (cInt ((joint_independent hw hp ∅ ∅ a b).comp he))).symm
  unfold error
  simp_rw [show ∀ p, viewed a b (mix ν w) p - washed ν w ∅ ∅ a b p = mix ν r p from
    fun p ↦ congrFun hx p]
  let t (v : Y) (p : Ω) := |r v p|
  have ht : Continuous (Function.uncurry t) := hr.abs
  refine (integral_mono (cInt (mix_cont ν hr).abs) (cInt (mix_cont ν ht)) ?_).trans_eq
    (mix_total ν ht)
  intro p
  change |∫ v, r v p ∂ν| ≤ ∫ v, |r v p| ∂ν
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun v ↦ r v p)

include hw hp in
theorem full_average (a b : E) {D : Set Y} (hD : MeasurableSet D)
    {δ τ : ℝ} (hd : 0 ≤ δ)
    (ht : (∫ v in D, total (w v) ∂ν) ≤ τ * (∫ v, total (w v) ∂ν))
    (hs : ∀ v ∉ D, difference a b (w v) ≤ 2 * δ * total (w v)) :
    error ν w a b ≤ 2 * (δ + τ) * (∫ v, total (w v) ∂ν) := by
  let r (v : Y) := total (w v)
  let f (v : Y) := difference a b (w v)
  have hr : Integrable r ν := cInt (continuous_integral_compact π₂ w hw)
  have hf : Integrable f ν :=
    cInt (continuous_integral_compact π₂
      (fun v p ↦ |viewed a b (w v) p - independent (w v) ∅ ∅ a b p|)
      ((joint_view hw a b).sub (joint_independent hw hp ∅ ∅ a b)).abs)
  have h₁ : ∫ v in D, f v ∂ν ≤ 2 * ∫ v in D, r v ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono hf.integrableOn (hr.integrableOn.const_mul _)
      fun v ↦ complete (fixing hw v) (hp v) a b
  have h₂ : ∫ v in Dᶜ, f v ∂ν ≤ 2 * δ * ∫ v in Dᶜ, r v ∂ν := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hf.integrableOn (hr.integrableOn.const_mul _) hD.compl hs
  have h₃ : (∫ v in Dᶜ, r v ∂ν) ≤ ∫ v, r v ∂ν :=
    setIntegral_le_integral hr (ae_of_all ν fun v ↦ (total_pos (fixing hw v) (hp v)).le)
  apply (average ν hw hp a b).trans
  change (∫ v, f v ∂ν) ≤ 2 * (δ + τ) * (∫ v, r v ∂ν)
  rw [← integral_add_compl hD hf]
  change (∫ v in D, r v ∂ν) ≤ τ * (∫ v, r v ∂ν) at ht
  linarith only [h₁,h₂,ht,mul_le_mul_of_nonneg_left h₃ hd]

end Average


section Original

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D (density)

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (m : ℕ)
  {C : Fin 4 → ℕ} [∀ i, NeZero (C i)] (a β : ℝ)

local notation "ν₀" => linkHaar4D G C
local notation "F" => (fixed S m (M := C) a β)
local notation "N₀" => cons4 (m + m + 1 + 1) S
local notation "R₀" => (retainedWeight (M := C) a β N₀)
local notation "Z₀" => wilsonPartition4D G chi β N₀

theorem original :
    mix ν₀ F = density (wilsonSlab su2GaugeCarrier β S m) := by
  have hp : portion (N := N₀) a β (Set.univ : Set (Link4D C → G)) =
      wilsonBoltzmann4D chi β := by
    funext U
    rw [portion,pick,Measure.restrict_univ,integral_stapledBlockKer G
      (show Continuous chi from continuous_charPlaq G su2FundRep),one_mul]
  have he := recover S m a β (Set.univ : Set (Link4D C → G))
  rw [Measure.restrict_univ,hp] at he
  exact he.trans (density_eq S m β)

theorem lost {D : Set (Link4D C → G)} (hD : MeasurableSet D) :
    (∫ V in D, total (F V) ∂ν₀) =
      Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.discarded
        R₀ (fun _ ↦ 1) D * Z₀ := by
  have he := exact_discard (N := N₀) a β D hD
  have hc : Continuous R₀ := by
    simp_rw [show R₀ = fun V ↦ total (F V) from
      funext fun V ↦ (fixed_total S m a β V).symm]
    exact continuous_integral_compact _ F (fixed_cont S m a β)
  have hs : (∫ V in D, R₀ V ∂ν₀) + (∫ V in Dᶜ, R₀ V ∂ν₀) = Z₀ :=
    (integral_add_compl hD (cInt hc)).trans (mass_retained a β)
  simp_rw [fixed_total]
  rw [integral_portion] at he
  exact (eq_sub_of_add_eq hs).trans he

end Original

section Slab

open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D (density)

variable (l : ℕ) [NeZero l]
local notation "T" => space l
local notation "E" => Finset (Link3D (space l))
local notation "d" => (l / 64 - 1)
local notation "Y" => (Link4D (side l) → SU2Group)
local notation "ν₀" => linkHaar4D G (side l)
local notation "π₂" => Measure.prod (sliceHaar3D G T) (sliceHaar3D G T)

def twoDraws (β : ℝ) (a b : E) :=
  washed ν₀ (fixed T d strength β) ∅ ∅ a b

def originalDifference (β : ℝ) (a b : E) :=
  ∫ p, |viewed a b (density (wilsonSlab su2GaugeCarrier β T d)) p -
    twoDraws l β a b p| ∂π₂

theorem on_regular {β : ℝ} {j : ℕ} {V : Y} (hj : 2 ≤ j)
    (ht : 2 * j ^ 4 < d) (hv : regular l j β V)
    (hd : (Fintype.card (Link3D T) : ℝ) * (4 * (1 / 4 : ℝ) ^ (j ^ 2)) ≤
      (1 / 2 : ℝ) ^ (j ^ 2))
    {ts : List E} (hs : spaced l j ts) (hn : ∀ t ∈ ts, t.Nonempty) (b : E) :
    difference (ts.foldr (· ∪ ·) ∅) b (fixed T d strength β V) ≤
      2 * (1 / 2 : ℝ) ^ (j ^ 2) * total (fixed T d strength β V) := by
  have hc := fixing (fixed_cont T d (M := side l) strength β) V
  have hp := fixed_pos T d strength β V
  let ε := (1 / 4 : ℝ) ^ (j ^ 2)
  have he : ε ≤ 1 / 2 := by
    have hx : 1 ≤ j ^ 2 := one_le_pow₀ (by omega)
    exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hx).trans
      (by norm_num)
  have hσ : separated (fixed T d strength β V) b ε ts := by
    clear hn
    induction ts with
    | nil => exact True.intro
    | cons s t ih =>
      obtain ⟨⟨i,hi,hu⟩,hs'⟩ := hs
      have h := one_patch l hj ht hv hi hu b
      exact ⟨h.1,h.2,ih hs'⟩
  have hδ : (ts.length : ℝ) * (4 * ε) ≤ (1 / 2 : ℝ) ^ (j ^ 2) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_patches hj hs hn))
      (by unfold ε; positivity)).trans hd
  apply deficit hc hp _ _ (by positivity)
  intro p
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hδ 1)
    (ratio_pos hc hp _ _ _ _ p).le).trans
    (one_sided hc hp ts hσ (by unfold ε; positivity) he p)

theorem on_band {β : ℝ} {j : ℕ}
    (hE : ∃ D, Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D.admissible l j β D)
    (hj : 2 ≤ j) (ht : 2 * j ^ 4 < d)
    (hd : (Fintype.card (Link3D T) : ℝ) * (4 * (1 / 4 : ℝ) ^ (j ^ 2)) ≤
      (1 / 2 : ℝ) ^ (j ^ 2))
    {ts : List E} (hs : spaced l j ts) (hn : ∀ t ∈ ts, t.Nonempty) (b : E) :
    originalDifference l β (ts.foldr (· ∪ ·) ∅) b ≤
      2 * ((1 / 2 : ℝ) ^ (j ^ 2) + Real.exp (- (j : ℝ) ^ 2)) *
        wilsonPartition4D G chi β (fine l) := by
  obtain ⟨D,hD⟩ := hE
  let F := fixed T d (M := side l) strength β
  have hc := fixed_cont T d (M := side l) strength β
  have hp := fixed_pos T d (M := side l) strength β
  have hm : (∫ V, total (F V) ∂ν₀) = wilsonPartition4D G chi β (fine l) := by
    simp_rw [F,fixed_total]
    exact mass_retained strength β
  have hx : (∫ V in D, total (F V) ∂ν₀) ≤ Real.exp (- (j : ℝ) ^ 2) *
      (∫ V, total (F V) ∂ν₀) := by
    rw [hm,lost T d strength β hD.1.measurableSet]
    exact mul_le_mul_of_nonneg_right hD.2.1
      (wilsonPartition4D_pos G (continuous_charPlaq G su2FundRep) β (fine l)).le
  have hr := full_average ν₀ hc hp (ts.foldr (· ∪ ·) ∅) b hD.1.measurableSet
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (j ^ 2)) hx
    (fun V hv ↦ on_regular l hj ht (hD.2.2.2 V hv) hd hs hn b)
  rw [error,original,hm] at hr
  exact hr

end Slab

theorem unrestricted (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j,
      let l := 2 ^ j * M
      ∀ ts : List (Finset (Link3D (space l))), spaced l j ts →
      (∀ t ∈ ts, t.Nonempty) →
      ∀ b, originalDifference l β (ts.foldr (· ∪ ·) ∅) b ≤
        2 * ((1 / 2 : ℝ) ^ (j ^ 2) + Real.exp (- (j : ℝ) ^ 2)) *
          wilsonPartition4D G chi β (fine l) := by
  filter_upwards [eventually_ge_atTop 2,every_late_band M,margin M,decay M]
    with j hj ha ht hd β hb
  dsimp only
  intro ts hs hn b
  exact on_band _ (ha β hb) hj ht hd hs hn b

end Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D
