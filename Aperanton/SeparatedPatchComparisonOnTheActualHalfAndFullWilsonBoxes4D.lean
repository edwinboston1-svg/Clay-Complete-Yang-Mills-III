import Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D
import Aperanton.CancellationOfTheSignedWilsonDensityUnderPartialObservation4D

/-!
# The complete signed comparison at the Wilson aspect ratio

Take the time side L and each space side 2 L, so that the length of the
open slab is L / 2. The comparison with the doubled box uses
these dimensions. A set of observed first-cut links may
contain many patches. Choose a separated set of centres covering
the first cut at radius 2 j^4. Keep every link within j^4 / 4 of a
centre. The second cut is fully observed.

For the same coupling and base multiplier, across all such partial
observations, bound the discrepancy between twice total variation
and the sum of the unseen sign cancellation and the absolute
retained-field covariance. The bound tends to zero uniformly.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
  (spatial wilsonSlab mass)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D (density)
open Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D (location partition)
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D (total)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
  (fixed fixed_cont fixed_total fixed_pos fixing mix)
open Aperanton.RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D
  (separated)
open Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D
  (patch_test distant_cut decay margin)
open Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D
  (difference error one_sided deficit full_average original lost)
open Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D
  (variation difference_eq)
open Aperanton.CancellationOfTheSignedWilsonDensityUnderPartialObservation4D
  (visible hidden two_terms hidden_nonneg visible_nonneg)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_self
    siteInfDist_symm siteInfDist_triangle)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (Relative)
open Aperanton.RelativeWilsonMixingWithAnExceptionalPriceInTheRadius4D (radius_mixing)
open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D
  (strength strength_pos fourth_root_count radius_window mass_retained side_bounds volume side)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D (discarded)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (retainedWeight)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (band_bound)
open Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D (card_space)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)

namespace Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

abbrev length (m : ℕ) := 2 * (m + 1)
abbrev upper (m : ℕ) := cons4 (m + 1) (fun _ ↦ length m)
abbrev lower (m : ℕ) := cons4 (m + m + 1 + 1) (spatial m)

theorem twice (m : ℕ) (i : Fin 4) : lower m i = 2 * upper m i := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [lower,upper,cons4_zero]
    omega
  · rfl

theorem even {m j M : ℕ} (hj : 2 ≤ j) (hm : length m = 2 ^ j * M) (i : Fin 4) :
    upper m i = 2 * (upper m i / 2) := by
  have hd : 4 ∣ length m := by
    rw [hm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) M
  unfold length at hd
  refine Fin.cases ?_ (fun k ↦ ?_) i <;>
    simp only [upper,cons4_zero,cons4_succ,length] <;> omega

theorem dimensions {m j M : ℕ} [NeZero M] (hj : 120 ≤ j) (hm : length m = 2 ^ j * M)
    (i : Fin 4) : j ≤ lower m i ∧ upper m i ≤ side (2 ^ j * (32 * M)) i := by
  have h : j ≤ length m := by
    rw [hm]
    exact (Nat.lt_two_pow_self (n := j)).le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  have h₁ : 2 ^ j * (32 * M) = 32 * length m := by rw [hm]; ring
  rw [h₁]
  unfold length at h
  refine Fin.cases ?_ (fun k ↦ ?_) i <;>
    simp only [lower,upper,side,spatial,cons4_zero,cons4_succ,length] <;> omega

theorem volume_bound {m j M : ℕ} [NeZero M] (hj : 120 ≤ j)
    (hb : 32 * M ≤ j) (hm : length m = 2 ^ j * M) {β : ℝ} (hβ : β ∈ band j) :
    (Fintype.card (Site4D (upper m)) : ℝ) ≤ Real.exp (8 / speed * β) := by
  have he : Fintype.card (Site4D (upper m)) ≤
      Fintype.card (Site4D (side (2 ^ j * (32 * M)))) := by
    rw [card_site4D,card_site4D]
    exact Finset.prod_le_prod fun i _ ↦ (dimensions hj hm i).2
  exact (Nat.cast_le.mpr he).trans (volume hj hb hβ)

def appropriate (m j : ℕ) (β : ℝ) (V : Link4D (upper m) → G) :=
  ∀ (z : Site4D (upper m)) (I R : ℕ), R ≤ j ^ 4 → 8 * I + j ^ 4 ≤ 8 * R →
    Relative L₂ strength β (twice m) z I R (2 * j ^ 2 + 3) V

def works (m j : ℕ) (β : ℝ) : Prop :=
  ∃ D, IsClosed D ∧
    discarded (retainedWeight (M := upper m) strength β (lower m)) (fun _ ↦ 1) D ≤
      Real.exp (- (j : ℝ) ^ 2) ∧
    ∀ V ∉ D, appropriate m j β V

theorem every_band (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∀ m, length m = 2 ^ j * M → works m j β := by
  have hs : 0 < speed :=
    mul_pos (faithfulOneLoopSlope_pos su2F) (Real.log_pos (by norm_num))
  obtain ⟨δ,H,d,hδ,hH,hd,hfit⟩ := radius_mixing strength_pos (le_refl _)
    (8 / speed) (q := 8) (by decide)
  obtain ⟨b,hb⟩ := eventually_atTop.1 hfit
  filter_upwards [eventually_ge_atTop (32 * M),eventually_ge_atTop 120,
    (Aperanton.SparseWilson.grows hs).eventually (eventually_ge_atTop b),
    radius_window hδ hd hH] with j hM hj hspeed hw β hβ m hm
  obtain ⟨h₁,h₂,h₃,_⟩ := hw β hβ
  have hn (i : Fin 4) : β ≤ lower m i := by
    have hj' : (j : ℝ) ≤ lower m i := by exact_mod_cast (dimensions hj hm i).1
    linarith only [hj',(band_bound hj hβ).2,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨D,hD,hex,hr⟩ := hb β (hspeed.trans (band_floor hβ)) _ h₁ h₂ (twice m)
    (fun i ↦ upper m i / 2) (even (by omega) hm) hn (volume_bound hj hM hm hβ)
  refine ⟨D,hD,hex.trans h₃,?_⟩
  intro V hv z I R hR hI
  simpa only [fourth_root_count] using (hr V hv z I R hR hI).1

section Patches

variable (m : ℕ)
local notation "T" => spatial m
local notation "I" => Link3D (spatial m)
local notation "E" => Finset (Link3D (spatial m))
local notation "Y" => (Link4D (upper m) → SU2Group)
local notation "ν" => linkHaar4D G (upper m)
local notation "J" => (fixed (spatial m) m (M := upper m) strength)

def cell (i : I) := fineBlock4D (twice m) (location T m (.inl i)).1

def gapped (j : ℕ) (s : E) : Prop :=
  ∀ i ∈ s, ∀ k ∈ s, siteInfDist (cell m i) (cell m k) ≤ j ^ 4 / 2 + 3 ∨
    j ^ 4 < siteInfDist (cell m i) (cell m k)

def dispersed (j : ℕ) (q : E) : Prop :=
  ∀ x ∈ q, ∀ y ∈ q, x ≠ y → 2 * j ^ 4 < siteInfDist (cell m x) (cell m y)

def covers (j : ℕ) (q : E) : Prop :=
  ∀ i : I, ∃ x ∈ q, siteInfDist (cell m x) (cell m i) ≤ 2 * j ^ 4

def patches (j : ℕ) (q : E) : E := by
  classical
  exact univ.filter fun i ↦ ∃ x ∈ q, siteInfDist (cell m x) (cell m i) ≤ j ^ 4 / 4

theorem exists_centres (j : ℕ) : ∃ q, dispersed m j q ∧ covers m j q := by
  classical
  let D := univ.filter (dispersed m j)
  have he : ∅ ∈ D := mem_filter.mpr ⟨mem_univ _,by simp [dispersed]⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image D Finset.card ⟨_,he⟩
  have hq' := (mem_filter.mp hq).2
  refine ⟨q,hq',?_⟩
  intro i
  by_contra! h
  have hi : i ∉ q := by
    intro hh
    have hx := h i hh
    rw [siteInfDist_self] at hx
    omega
  have hin : insert i q ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx y hy hne
    rcases mem_insert.mp hx with hxi | hxq
    · subst x
      rcases mem_insert.mp hy with hyi | hyq
      · exact (hne hyi.symm).elim
      rw [siteInfDist_symm]
      exact h y hyq
    · rcases mem_insert.mp hy with hyi | hyq
      · subst y
        exact h x hxq
      exact hq' _ hxq _ hyq hne
  have hc := hmax _ hin
  rw [card_insert_of_notMem hi] at hc
  omega

theorem patches_gapped (j : ℕ) {q : E} (hq : dispersed m j q) :
    gapped m j (patches m j q) := by
  intro i hi k hk
  obtain ⟨x,hx,h₁⟩ := (mem_filter.mp hi).2
  obtain ⟨y,hy,h₂⟩ := (mem_filter.mp hk).2
  by_cases he : x = y
  · subst y
    left
    rw [siteInfDist_symm] at h₁
    have := siteInfDist_triangle (cell m i) (cell m x) (cell m k)
    omega
  · right
    have h₃ := hq x hx y hy he
    rw [siteInfDist_symm] at h₂
    have h₄ := siteInfDist_triangle (cell m x) (cell m i) (cell m y)
    have h₅ := siteInfDist_triangle (cell m i) (cell m k) (cell m y)
    omega

theorem patches_cover (j : ℕ) {q : E} (hq : covers m j q) (i : I) :
    ∃ x ∈ patches m j q, siteInfDist (cell m x) (cell m i) ≤ 2 * j ^ 4 ∧
      ∀ k, siteInfDist (cell m x) (cell m k) ≤ j ^ 4 / 4 → k ∈ patches m j q := by
  obtain ⟨x,hx,hi⟩ := hq i
  have h (k : I) (hk : siteInfDist (cell m x) (cell m k) ≤ j ^ 4 / 4) :
      k ∈ patches m j q := mem_filter.mpr ⟨mem_univ _,x,hx,hk⟩
  exact ⟨x,h x (by rw [siteInfDist_self]; omega),hi,h⟩

variable {j : ℕ} {β : ℝ} {V : Link4D (upper m) → SU2Group}

theorem selection (hj : 2 ≤ j) (ht : 2 * j ^ 4 < m) (hv : appropriate m j β V)
    (s : E) (hs : gapped m j s) :
    ∃ ts : List E, ts.foldr (· ∪ ·) ∅ = s ∧ ts.length ≤ s.card ∧
      separated (J β V) univ ((1 / 4 : ℝ) ^ (j ^ 2)) ts := by
  classical
  have hj' : 16 ≤ j ^ 4 := Nat.pow_le_pow_left hj 4
  have heq : 8 * (1 / 2 : ℝ) ^ (2 * j ^ 2 + 3) = (1 / 4 : ℝ) ^ (j ^ 2) := by
    rw [pow_add,pow_mul]
    norm_num
    ring
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨[],rfl,by simp,True.intro⟩
    let a := s.filter fun k ↦ siteInfDist (cell m i) (cell m k) ≤ j ^ 4 / 2 + 3
    let b := s \ a
    have ha : i ∈ a := mem_filter.mpr ⟨hi,by rw [siteInfDist_self]; omega⟩
    have he : b ⊂ s := ⟨sdiff_subset,fun hh ↦ (mem_sdiff.mp (hh hi)).2 ha⟩
    have hb : gapped m j b := fun u hu v hv' ↦ hs u (he.1 hu) v (he.1 hv')
    obtain ⟨ts,he',hl,hσ⟩ := ih b he hb
    refine ⟨a :: ts,?_,?_,?_⟩
    · rw [List.foldr_cons,he']
      exact union_sdiff_of_subset (filter_subset _ _)
    · rw [List.length_cons]
      exact Nat.succ_le_of_lt (hl.trans_lt (card_lt_card he))
    · rw [separated,he']
      refine ⟨Finset.disjoint_left.mpr fun k hk h ↦ (mem_sdiff.mp h).2 hk,?_,hσ⟩
      rw [← heq]
      apply patch_test T m strength β V (twice m) (by omega : j ^ 4 / 2 + 5 ≤ j ^ 4)
        (hv (cell m i) _ _ le_rfl (by omega))
      · rintro e (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩)
        · exact (mem_filter.mp hk).2
        · simp at hk
      · rintro e (⟨k,hk,rfl⟩ | ⟨k,_,rfl⟩)
        · obtain ⟨hk',hk''⟩ := mem_sdiff.mp hk
          exact (hs i hi k hk').resolve_left (fun h ↦ hk'' (mem_filter.mpr ⟨hk',h⟩))
        · exact distant_cut T m (twice m) i k ht

theorem within (hj : 2 ≤ j) (ht : 2 * j ^ 4 < m) (hv : appropriate m j β V)
    (hd : (Fintype.card I : ℝ) * (4 * (1 / 4 : ℝ) ^ (j ^ 2)) ≤
      (1 / 2 : ℝ) ^ (j ^ 2)) (s : E) (hs : gapped m j s) :
    difference s univ (J β V) ≤ 2 * (1 / 2 : ℝ) ^ (j ^ 2) * total (J β V) := by
  have hc := fixing (fixed_cont T m (M := upper m) strength β) V
  have hp := fixed_pos T m strength β V
  obtain ⟨ts,he,hl,hσ⟩ := selection m hj ht hv s hs
  have hδ : (1 / 4 : ℝ) ^ (j ^ 2) ≤ 1 / 2 := by
    have hx : 1 ≤ j ^ 2 := one_le_pow₀ (by omega)
    exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hx).trans
      (by norm_num)
  have hn : (ts.length : ℝ) * (4 * (1 / 4 : ℝ) ^ (j ^ 2)) ≤ (1 / 2 : ℝ) ^ (j ^ 2) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl.trans (card_le_univ _)))
      (by positivity)).trans hd
  rw [← he]
  apply deficit hc hp _ _ (by positivity)
  intro p
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hn 1) ?_).trans
    (one_sided hc hp ts hσ (by positivity) hδ p)
  exact (Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D.ratio_pos
    hc hp _ _ _ _ p).le

local notation "W" => (density (wilsonSlab su2GaugeCarrier β T m))
local notation "Z" => mass (sliceHaar3D G T) (wilsonSlab su2GaugeCarrier β T m)

def unseen (β : ℝ) (s : E) : ℝ :=
  hidden (density (wilsonSlab su2GaugeCarrier β T m)) s /
    mass (sliceHaar3D G T) (wilsonSlab su2GaugeCarrier β T m)

def retained (β : ℝ) (s : E) : ℝ :=
  visible ν (J β) s / mass (sliceHaar3D G T) (wilsonSlab su2GaugeCarrier β T m)

def rate (j : ℕ) : ℝ := 2 * ((1 / 2 : ℝ) ^ (j ^ 2) + Real.exp (- (j : ℝ) ^ 2))

theorem nonneg (s : E) : 0 ≤ unseen m β s ∧ 0 ≤ retained m β s := by
  have hz := (Aperanton.ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D.normalization_pos β m).le
  exact ⟨div_nonneg (hidden_nonneg _ _) hz,div_nonneg (visible_nonneg _ _ _) hz⟩

theorem comparison (hw : works m j β) (hj : 2 ≤ j) (ht : 2 * j ^ 4 < m)
    (hd : (Fintype.card I : ℝ) * (4 * (1 / 4 : ℝ) ^ (j ^ 2)) ≤
      (1 / 2 : ℝ) ^ (j ^ 2)) (s : E) (hs : gapped m j s) :
    |variation β m - (unseen m β s + retained m β s)| ≤ rate j := by
  obtain ⟨D,hD,hE,hV⟩ := hw
  have hc := fixed_cont T m (M := upper m) strength β
  have hp := fixed_pos T m (M := upper m) strength β
  have hz := Aperanton.ColdPinProbabilityAndTheMeanWilsonBoundaryWave4D.normalization_pos β m
  have he : wilsonPartition4D G chi β (lower m) = Z := partition T m β
  have hm : (∫ V, total (J β V) ∂ν) = Z := by
    simp_rw [fixed_total]
    exact (mass_retained strength β).trans he
  have hx : (∫ V in D, total (J β V) ∂ν) ≤ Real.exp (- (j : ℝ) ^ 2) *
      (∫ V, total (J β V) ∂ν) := by
    rw [hm,lost T m strength β hD.measurableSet]
    rw [← he] at hz ⊢
    exact mul_le_mul_of_nonneg_right hE hz.le
  have hr := full_average ν hc hp s univ hD.measurableSet
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (j ^ 2)) hx
    (fun V hv ↦ within m hj ht (hV V hv) hd s hs)
  have hn : ν ≠ 0 := IsProbabilityMeasure.ne_zero ν
  have hh := (two_terms ν hc hp hn s).trans hr
  rw [original,difference_eq,hm] at hh
  rw [unseen,retained,← add_div,
    show variation β m - (hidden W s + visible ν (J β) s) / Z =
      (variation β m * Z - (hidden W s + visible ν (J β) s)) / Z by
        rw [sub_div,mul_div_cancel_right₀ _ hz.ne'],
    abs_div,abs_of_pos hz,div_le_iff₀ hz]
  exact hh

end Patches

theorem uniform_comparison (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∀ m, length m = 2 ^ j * M →
      ∀ s, gapped m j s →
        |variation β m - (unseen m β s + retained m β s)| ≤ rate j := by
  filter_upwards [eventually_ge_atTop 2,every_band M,margin M,decay M]
    with j hj ha ht hd β hb m hm s hs
  rw [← hm] at ht
  rw [card_space,← hm,← card_space (length m)] at hd
  have hx : 2 * j ^ 4 < m := by unfold length at ht; omega
  exact comparison m (ha β hb m hm) hj hx hd s hs

open Aperanton.AbsoluteDifferenceOfOppositeWilsonCutsAndTheExactColdCriterion4D
  (failure small low_of_variation all_precisions)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace fixedBoxes_iff_low wall1_of_low)

theorem rate_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, rate j < ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h' := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / 4 by positivity)),h'.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / 4 by positivity))] with j hj h₁ h₂
  have hj' : j ≤ j ^ 2 := by nlinarith
  have h₃ : (1 / 2 : ℝ) ^ (j ^ 2) ≤ (1 / 2 : ℝ) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj'
  have h₄ : Real.exp (- (j : ℝ) ^ 2) ≤ Real.exp (-(j : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hj'))
  change Real.exp (-(j : ℝ)) < ε / 4 at h₂
  unfold rate
  linarith only [h₁,h₂,h₃,h₄]

/-- The bound requires just one choice of the observed set at each scale. -/
def criterion (M : ℕ) : Prop :=
  ∀ᶠ j in atTop, ∃ β ∈ band j, ∃ m, length m = 2 ^ j * M ∧
    ∃ q, dispersed m j q ∧ covers m j q ∧
      unseen m β (patches m j q) + retained m β (patches m j q) ≤ 1 / 101

theorem low_of_criterion (M : ℕ) [NeZero M] (h : criterion M) :
    ∀ᶠ j in atTop, ∃ β ∈ band j, lowTrace M j β ≤ 1 + 1 / 94 := by
  apply low_of_variation M
  filter_upwards [h,uniform_comparison M,rate_small
    (by norm_num : (0 : ℝ) < 1 / 100 - 1 / 101)] with j hj hu hr
  obtain ⟨β,hβ,m,hm,q,hq,_,hc⟩ := hj
  have he := (abs_le.mp (hu β hβ m hm _ (patches_gapped m j hq))).2
  exact ⟨β,hβ,m,hm,by linarith only [he,hr,hc]⟩

theorem all_choices
    (h : ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ β ∈ band j,
      lowTrace M j β ≤ 1 + 1 / 94) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ β ∈ band j, ∃ m,
      length m = 2 ^ j * M ∧ ∀ s, gapped m j s → unseen m β s + retained m β s ≤ ε := by
  obtain ⟨M,hM,hx⟩ := all_precisions (fixedBoxes_iff_low.mpr h) (half_pos hε)
  refine ⟨M,hM,?_⟩
  filter_upwards [hx,uniform_comparison M,rate_small (half_pos hε)] with j hj hu hr
  obtain ⟨β,hβ,m,hm,hv⟩ := hj
  refine ⟨β,hβ,m,hm,?_⟩
  intro s hs
  linarith only [(abs_le.mp (hu β hβ m hm s hs)).1,hv,hr]

theorem exact_criterion :
    (∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ β ∈ band j,
      lowTrace M j β ≤ 1 + 1 / 94) ↔ ∃ M : ℕ, ∃ _hM : NeZero M, criterion M := by
  constructor
  · intro h
    obtain ⟨M,hM,hh⟩ := all_choices h (by norm_num : (0 : ℝ) < 1 / 101)
    refine ⟨M,hM,?_⟩
    filter_upwards [hh] with j hj
    obtain ⟨β,hβ,m,hm,hs⟩ := hj
    obtain ⟨q,hq,hc⟩ := exists_centres m j
    exact ⟨β,hβ,m,hm,q,hq,hc,hs _ (patches_gapped m j hq)⟩
  · rintro ⟨M,hM,hc⟩
    exact ⟨M,hM,low_of_criterion M hc⟩

theorem simultaneous_obstruction (h : ¬ TwoWallsToClayMillennium4D.Wall1ColdRoute4D
    (swapDefect4D G su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)) (M : ℕ) [NeZero M] (K : ℕ) :
    ∃ j ≥ K, ∀ β ∈ band j, ∀ m, length m = 2 ^ j * M →
      ∀ s, gapped m j s → 1 / 101 < unseen m β s + retained m β s := by
  have he := (uniform_comparison M).and (rate_small
    (by norm_num : (0 : ℝ) < 1 / 100 - 1 / 101))
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  obtain ⟨j,hj,hf⟩ := failure h M (max n K)
  refine ⟨j,by omega,?_⟩
  obtain ⟨hu,hr⟩ := hn j (by omega)
  intro β hβ m hm s hs
  linarith only [hf β hβ m hm.le,(abs_le.mp (hu β hβ m hm s hs)).2,hr]

theorem wall1_of_criterion (M : ℕ) [NeZero M] (h : criterion M) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) :=
  wall1_of_low M (low_of_criterion M h)

end Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
