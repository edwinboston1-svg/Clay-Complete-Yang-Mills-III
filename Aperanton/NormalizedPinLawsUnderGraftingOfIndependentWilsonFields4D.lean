import Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
import Aperanton.StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D

/-!
# Normalized Wilson pins after replacing separated neighbourhoods

For a family of patches on the first cut, take the nearby retained
links from one field and the exterior links from a second field.
At regular input fields the normalized joint pin density on the
resulting field dominates the product of the two original pin laws
up to an explicit relative loss. No regularity of the resulting
field is used. The estimate holds simultaneously at every pin.
The expected L¹ error for two independent input fields counts all
exceptional inputs and tends to zero uniformly on late bands.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (oppositeCuts)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D (total total_pos)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
  (fixed fixed_total fixed_cont fixed_pos fixing joint_view)
open Aperanton.RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D
  (sees sees_mul factor detect)
open Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D
  (knows_links observe_mean observed distant_cut margin decay)
open Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
  (location read_cont)
open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D (strength)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (pickup)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
  (Relative retained_positive)
open Aperanton.LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D (reads)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_symm siteInfDist_triangle)
open Aperanton.StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D
  (inside outside after_exterior many_replacements replaceOn)
open Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
  (upper lower twice appropriate cell dispersed patches works every_band)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (spatial)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D (mass_retained)
open Aperanton.ReplicaDecouplingOfSeparatedPatchesUnderTheUnrestrictedWilsonLaw4D (lost)
open Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D (card_space)
open Aperanton.SU2StapledNormalizer4D (chi)

namespace Aperanton.NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

section Density

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS

variable {s a b : Finset (Link3D S)} {f g w u v : Config S × Config S → ℝ}

def law (w : Ω → ℝ) (a b : E) (p : Ω) := viewed a b w p / total w

theorem law_sees (hw : Continuous w) (hp : ∀ p, 0 < w p) (a b : E) :
    sees a b (law w a b) := by
  refine ⟨(viewed_cont hw _ _).div_const _,fun p ↦
    (div_pos (viewed_pos hw hp _ _ _) (total_pos hw hp)).le,?_⟩
  intro p q
  exact congrArg (· / total w) (known w (Subset.rfl : a ⊆ a) (Subset.rfl : b ⊆ b) p q)

theorem law_unit (hw : Continuous w) (hp : ∀ p, 0 < w p) (p : Ω) :
    law w ∅ ∅ p = 1 := by
  rw [law,viewed_empty]
  exact div_self (total_pos hw hp).ne'

theorem law_integral (hw : Continuous w) (hp : ∀ p, 0 < w p) (a b : E) :
    (∫ p, law w a b p ∂π₂) = 1 := by
  simp only [law,integral_div,viewed_total hw]
  exact div_self (total_pos hw hp).ne'

omit [∀ i, NeZero (S i)] in
theorem same_product (hf : sees a b f) (hg : sees a b g) :
    sees a b (fun p ↦ f p * g p) :=
  ⟨hf.1.mul hg.1,fun p ↦ mul_nonneg (hf.2.1 p) (hg.2.1 p),fun p q ↦
    congrArg₂ (· * ·) (hf.2.2 p q) (hg.2.2 p q)⟩

theorem separate (hd : Disjoint s a) (hu : sees s ∅ u) (hv : sees a b v)
    (hf : sees s ∅ f) (hg : sees a b g) :
    (∫ p, u p * v p * (f p * g p) ∂π₂) =
      (∫ p, u p * f p ∂π₂) * (∫ p, v p * g p ∂π₂) := by
  refine Eq.trans ?_ (factor hd (same_product hu hf) (same_product hv hg))
  apply integral_congr_ae
  exact ae_of_all _ fun p ↦ mul_mul_mul_comm _ _ _ _

theorem test_order {c d : ℝ} (hu : sees (s ∪ a) b u) (hv : sees (s ∪ a) b v)
    (he : ∀ f g, sees s ∅ f → sees a b g →
      c * (∫ p, u p * (f p * g p) ∂π₂) ≤ d * ∫ p, v p * (f p * g p) ∂π₂)
    (p : Ω) : c * u p ≤ d * v p := by
  refine sub_nonpos.mp (detect (s := s) (a := a) (b := b)
    (r := fun x ↦ c * u x - d * v x)
    ((continuous_const.mul hu.1).sub (continuous_const.mul hv.1))
    (fun x y ↦ by dsimp only; rw [hu.2.2 x y,hv.2.2 x y]) ?_ p)
  intro f g hf hg
  have hc := (sees_mul hf hg).1
  have hi : Integrable (fun x ↦ u x * (f x * g x)) π₂ := cInt (hu.1.mul hc)
  have hj : Integrable (fun x ↦ v x * (f x * g x)) π₂ := cInt (hv.1.mul hc)
  simp only [sub_mul,mul_assoc]
  rw [integral_sub (hi.const_mul c) (hj.const_mul d),integral_const_mul,integral_const_mul]
  exact sub_nonpos.mpr (he f g hf hg)

end Density

section Box

variable (m : ℕ)
local notation "S" => spatial m
local notation "I" => Link3D (spatial m)
local notation "E" => Finset (Link3D (spatial m))
local notation "Ω" => Config (spatial m) × Config (spatial m)
local notation "μS" => sliceHaar3D G (spatial m)
local notation "π₂" => Measure.prod μS μS
local notation "Q" => (Link4D (lower m) → SU2Group)
local notation "Y" => (Link4D (upper m) → SU2Group)
local notation "P" => (oppositeCuts S m : Q → Ω)
local notation "F" => (fixed S m (M := upper m) strength)

variable {β : ℝ} {V W : Link4D (upper m) → SU2Group} {j : ℕ}

def pins (β : ℝ) (V : Y) (a b : E) := law (F β V) a b

theorem pins_sees (β : ℝ) (V : Y) (a b : E) : sees a b (pins m β V a b) :=
  law_sees (fixing (fixed_cont S m strength β) V) (fixed_pos S m strength β V) a b

theorem pins_one (β : ℝ) (V : Y) (p : Ω) : pins m β V ∅ ∅ p = 1 :=
  law_unit (fixing (fixed_cont S m strength β) V) (fixed_pos S m strength β V) p

theorem pins_integral (β : ℝ) (V : Y) (a b : E) :
    (∫ p, pins m β V a b p ∂π₂) = 1 :=
  law_integral (fixing (fixed_cont S m strength β) V) (fixed_pos S m strength β V) a b

theorem pins_mean (β : ℝ) (V : Y) {a b : E} {f : Ω → ℝ} (hf : sees a b f) :
    (∫ p, pins m β V a b p * f p ∂π₂) =
      pickup strength β (fun U ↦ f (P U)) V := by
  simp only [pins,law,div_mul_eq_mul_div,integral_div]
  rw [view_test (fixing (fixed_cont S m strength β) V) hf.1 hf.2.2,fixed_total,
    observe_mean S m strength β V hf.1,mul_div_cancel_left₀ _ (retained_positive _ _ _).ne']

def cost (j : ℕ) := (1 / 4 : ℝ) ^ (j ^ 2)

theorem cost_eq (j : ℕ) : 8 * (1 / 2 : ℝ) ^ (2 * j ^ 2 + 3) = cost j := by
  rw [cost,pow_add,pow_mul]
  norm_num
  ring

theorem cost_le (hj : 2 ≤ j) : cost j ≤ 1 / 2 := by
  have hx : 1 ≤ j ^ 2 := one_le_pow₀ (by omega)
  exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hx).trans
    (by norm_num)

theorem pin_order {s a b : E} (hd : Disjoint s a) {c d : ℝ}
    (h : ∀ f g, sees s ∅ f → sees a b g →
      c * (pickup strength β (fun U ↦ f (P U)) V *
        pickup strength β (fun U ↦ g (P U)) W) ≤
        d * pickup strength β (fun U ↦ f (P U) * g (P U)) W)
    (p : Ω) :
    c * (pins m β V s ∅ p * pins m β W a b p) ≤ d * pins m β W (s ∪ a) b p := by
  have hs := pins_sees m β V s ∅
  have ha := pins_sees m β W a b
  refine test_order (sees_mul hs ha) (pins_sees m β W (s ∪ a) b) ?_ p
  intro f g hf hg
  rw [separate hd hs ha hf hg,pins_mean m β V hf,pins_mean m β W hg,
    pins_mean m β W (sees_mul hf hg)]
  exact h f g hf hg

theorem pin_reverse {s a b : E} (hd : Disjoint s a) {c d : ℝ}
    (h : ∀ f g, sees s ∅ f → sees a b g →
      c * pickup strength β (fun U ↦ f (P U) * g (P U)) W ≤
        d * (pickup strength β (fun U ↦ f (P U)) V *
          pickup strength β (fun U ↦ g (P U)) W))
    (p : Ω) :
    c * pins m β W (s ∪ a) b p ≤ d * (pins m β V s ∅ p * pins m β W a b p) := by
  have hs := pins_sees m β V s ∅
  have ha := pins_sees m β W a b
  refine test_order (pins_sees m β W (s ∪ a) b) (sees_mul hs ha) ?_ p
  intro f g hf hg
  rw [separate hd hs ha hf hg,pins_mean m β V hf,pins_mean m β W hg,
    pins_mean m β W (sees_mul hf hg)]
  exact h f g hf hg

set_option maxHeartbeats 600000 in
-- The product tests evaluate the two normalized laws at different retained fields.
theorem one_patch {s a b : E} {z : Site4D (upper m)} (hj : 3 ≤ j)
    (hv : appropriate m j β V)
    (hw : ∀ e, siteInfDist z e.1 ≤ j ^ 4 / 2 + 1 → W e = V e)
    (hd : Disjoint s a)
    (hi : ∀ e, observed S m s ∅ e → siteInfDist z (fineBlock4D (twice m) e.1) ≤ j ^ 4 / 4)
    (ho : ∀ e, observed S m a b e → j ^ 4 / 2 < siteInfDist z (fineBlock4D (twice m) e.1))
    (p : Ω) :
    |pins m β W (s ∪ a) b p - pins m β V s ∅ p * pins m β W a b p| ≤
      cost j * (pins m β V s ∅ p * pins m β W a b p) := by
  have hj' : 81 ≤ j ^ 4 := Nat.pow_le_pow_left hj 4
  have hr := hv z (j ^ 4 / 4) (j ^ 4 / 2) (by omega) (by omega)
  have ht (f g) (hf : sees s ∅ f) (hg : sees a b g) :
      |pickup strength β (fun U ↦ f (P U) * g (P U)) W -
        pickup strength β (fun U ↦ f (P U)) V * pickup strength β (fun U ↦ g (P U)) W| ≤
        cost j * (pickup strength β (fun U ↦ f (P U)) V *
          pickup strength β (fun U ↦ g (P U)) W) := by
    have h₁ : reads (inside (twice m) z (j ^ 4 / 4 + 3)) (fun U ↦ f (P U)) :=
      fun U U' hu ↦ knows_links S m hf.2.2 U U' fun e he ↦
        hu e ((hi e he).trans (Nat.le_add_right _ _))
    have h₂ : reads (outside (twice m) z (j ^ 4 / 2)) (fun U ↦ g (P U)) :=
      fun U U' hu ↦ knows_links S m hg.2.2 U U' fun e he ↦ hu e (ho e he)
    rw [← cost_eq,← mul_assoc]
    exact after_exterior (twice m) (by omega) hr hw (hf.1.comp (read_cont S m))
      (hg.1.comp (read_cont S m)) (fun U ↦ hf.2.1 (P U)) (fun U ↦ hg.2.1 (P U)) h₁ h₂
  have hl := pin_order (β := β) (V := V) (W := W) (b := b) (c := 1 - cost j) (d := 1)
    m hd (fun f g hf hg ↦ by
      rw [sub_mul,one_mul,one_mul]
      linarith only [(abs_le.mp (ht f g hf hg)).1]) p
  have hu := pin_reverse (β := β) (V := V) (W := W) (b := b) (c := 1) (d := 1 + cost j)
    m hd (fun f g hf hg ↦ by
      rw [add_mul,one_mul,one_mul]
      linarith only [(abs_le.mp (ht f g hf hg)).2]) p
  rw [sub_mul,one_mul,one_mul] at hl
  rw [add_mul,one_mul,one_mul] at hu
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

private theorem add_patch {x y u v z t n d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hz : 0 ≤ z) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (hd : d ≤ 1 / 2) (h₁ : |x - z * u| ≤ d * (z * u))
    (h₂ : |y - z * v| ≤ d * (z * v)) (hb : (1 - n * (2 * d)) * (u * t) ≤ v) :
    (1 - (n + 1) * (2 * d)) * (x * t) ≤ y := by
  by_cases h : 0 ≤ 1 - (n + 1) * (2 * d)
  · have h₃ : x ≤ (1 + d) * (z * u) := by linarith only [(abs_le.mp h₁).2]
    have h₄ : (1 - (n + 1) * (2 * d)) * (1 + d) ≤ (1 - d) * (1 - n * (2 * d)) := by
      linarith only [mul_nonneg hn (sq_nonneg d),sq_nonneg d]
    calc
      _ ≤ (1 - (n + 1) * (2 * d)) * ((1 + d) * (z * u) * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ ht) h
      _ = (1 - (n + 1) * (2 * d)) * (1 + d) * (z * u * t) := by ring
      _ ≤ (1 - d) * (1 - n * (2 * d)) * (z * u * t) :=
        mul_le_mul_of_nonneg_right h₄ (mul_nonneg (mul_nonneg hz hu) ht)
      _ = (1 - d) * z * ((1 - n * (2 * d)) * (u * t)) := by ring
      _ ≤ (1 - d) * z * v := mul_le_mul_of_nonneg_left hb (mul_nonneg (by linarith) hz)
      _ ≤ y := by linarith only [(abs_le.mp h₂).1]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (mul_nonneg hx ht)).trans hy

theorem patches_empty (j : ℕ) : patches m j ∅ = ∅ := by
  ext i
  simp [patches]

theorem patches_insert (j : ℕ) (i : I) (q : E) :
    patches m j (insert i q) = patches m j {i} ∪ patches m j q := by
  ext k
  simp [patches]

theorem other_patches {q : E} {i : I} (hi : i ∉ q)
    (hd : dispersed m j (insert i q)) (k : I) (hk : k ∈ patches m j q) :
    j ^ 4 < siteInfDist (cell m i) (cell m k) := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hk).2
  have h₁ := hd i (mem_insert_self _ _) x (mem_insert_of_mem hx)
    (fun e ↦ hi (e.symm ▸ hx))
  have h₂ := siteInfDist_triangle (cell m i) (cell m k) (cell m x)
  rw [siteInfDist_symm] at he
  omega

def agrees (j : ℕ) (q : E) (V W : Y) :=
  ∀ i ∈ q, ∀ e : Link4D (upper m),
    siteInfDist (cell m i) e.1 ≤ j ^ 4 / 2 + 1 → W e = V e

theorem nearby {q : E} (hj : 3 ≤ j) (ht : 2 * j ^ 4 < m)
    (hd : dispersed m j q) (hv : appropriate m j β V) (hw : agrees m j q V W)
    (b : E) (p : Ω) :
    (1 - q.card * (2 * cost j)) *
        (pins m β V (patches m j q) ∅ p * pins m β W ∅ b p) ≤
      pins m β W (patches m j q) b p := by
  classical
  induction q using Finset.induction_on with
  | empty => simp [patches_empty,pins_one]
  | @insert i q hi ih =>
    have hs := subset_insert i q
    have hb := ih (fun x hx y hy ↦ hd x (hs hx) y (hs hy)) (fun x hx ↦ hw x (hs hx))
    let s := patches m j {i}
    let a := patches m j q
    have hi' (k) (hk : k ∈ s) : siteInfDist (cell m i) (cell m k) ≤ j ^ 4 / 4 := by
      simpa only [s,patches,mem_filter,mem_univ,true_and,mem_singleton,exists_eq_left] using hk
    have he : Disjoint s a := by
      refine Finset.disjoint_left.mpr fun k hk ha ↦ ?_
      have h₁ := hi' k hk
      have h₂ := other_patches m hi hd k ha
      omega
    have hI : ∀ e, observed S m s ∅ e →
        siteInfDist (cell m i) (fineBlock4D (twice m) e.1) ≤ j ^ 4 / 4 := by
      rintro e (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
      · exact hi' k hk
      · simp at hk
    have hO (u : E) : ∀ e, observed S m a u e →
        j ^ 4 / 2 < siteInfDist (cell m i) (fineBlock4D (twice m) e.1) := by
      rintro e (⟨k,hk,rfl⟩|⟨k,_,rfl⟩)
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (other_patches m hi hd k hk)
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (distant_cut S m (twice m) i k ht)
    have h₁ := one_patch m (W := V) hj hv (fun _ _ ↦ rfl) he hI (hO ∅) p
    have h₂ := one_patch m hj hv (hw i (mem_insert_self _ _)) he hI (hO b) p
    rw [patches_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact add_patch ((pins_sees m β V _ _).2.1 p) ((pins_sees m β W _ _).2.1 p)
      ((pins_sees m β V _ _).2.1 p) ((pins_sees m β V _ _).2.1 p)
      ((pins_sees m β W _ _).2.1 p) (by positivity) (cost_le (by omega)) h₁ h₂ hb

def graft (j : ℕ) (q : E) (V W : Y) :=
  replaceOn (cell m) (3 * j ^ 4 / 4 + 2) q W V

theorem graft_near (j : ℕ) (q : E) (V W : Y) :
    agrees m j q V (graft m j q V W) := by
  classical
  intro i hi e he
  have h : ∃ x ∈ q, siteInfDist (cell m x) e.1 ≤ 3 * j ^ 4 / 4 + 2 :=
    ⟨i,hi,by omega⟩
  simp [graft,replaceOn,h]

theorem outside_only {q : E} (hj : 3 ≤ j) (ht : 2 * j ^ 4 < m)
    (hd : dispersed m j q) (hw : appropriate m j β W) (V : Y) (b : E) (p : Ω) :
    (1 - q.card * (4 * cost j)) * pins m β W ∅ b p ≤
      pins m β (graft m j q V W) ∅ b p := by
  classical
  have hj' : 81 ≤ j ^ 4 := Nat.pow_le_pow_left hj 4
  have h := pins_sees m β W (∅ ∪ ∅) b
  have h' := pins_sees m β (graft m j q V W) (∅ ∪ ∅) b
  suffices hx : (1 - q.card * (4 * cost j)) * pins m β W (∅ ∪ ∅) b p ≤
      1 * pins m β (graft m j q V W) (∅ ∪ ∅) b p by simpa only [empty_union,one_mul] using hx
  refine test_order (s := ∅) (a := ∅) h h' ?_ p
  intro f g hf hg
  have hc := sees_mul hf hg
  rw [pins_mean m β W hc,pins_mean m β _ hc,one_mul,← cost_eq]
  have he := cost_le (show 2 ≤ j by omega)
  rw [← cost_eq] at he
  apply many_replacements (twice m) (cell m) (by omega : 3 * j ^ 4 / 4 + 5 ≤ j ^ 4)
    he V (hc.1.comp (read_cont S m)) (fun U ↦ hc.2.1 (P U)) q hd
    (fun i _ ↦ hw _ _ _ le_rfl (by omega))
  intro i _ U U' hu
  apply knows_links S m hc.2.2 U U'
  rintro e (⟨k,hk,rfl⟩|⟨k,_,rfl⟩)
  · simp at hk
  exact hu _ (distant_cut S m (twice m) i k ht)

private theorem combine {a b x y w z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h₁ : (1 - a) * (x * w) ≤ z) (h₂ : (1 - b) * y ≤ w) :
    (1 - (a + b)) * (x * y) ≤ z := by
  by_cases hs : a ≤ 1
  · have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sub_nonneg.mpr hs) hx)
    linarith only [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hx hy),h₃,h₁]
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hx hy)).trans hz

theorem joint_under_graft {q : E} (hj : 3 ≤ j) (ht : 2 * j ^ 4 < m)
    (hd : dispersed m j q) (hv : appropriate m j β V) (hw : appropriate m j β W)
    (b : E) (p : Ω) :
    (1 - q.card * (6 * cost j)) * (pins m β V (patches m j q) ∅ p * pins m β W ∅ b p) ≤
      pins m β (graft m j q V W) (patches m j q) b p := by
  have hx : 0 ≤ cost j := by unfold cost; positivity
  rw [show (q.card : ℝ) * (6 * cost j) =
    q.card * (2 * cost j) + q.card * (4 * cost j) by ring]
  exact combine (by positivity) (by positivity) ((pins_sees m β V _ _).2.1 p)
    ((pins_sees m β W _ _).2.1 p) ((pins_sees m β _ _ _).2.1 p)
    (nearby m hj ht hd hv (graft_near m j q V W) b p)
    (outside_only m hj ht hd hw V b p)

theorem normalized_deficit {δ : ℝ} {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ p, 0 ≤ f p)
    (h₁ : (∫ p, f p ∂π₂) = 1) (h₂ : (∫ p, g p ∂π₂) = 1)
    (hd : 0 ≤ δ) (h : ∀ p, (1 - δ) * f p ≤ g p) :
    (∫ p, |f p - g p| ∂π₂) ≤ 2 * δ := by
  have hi : Integrable f π₂ := cInt hf
  have hj : Integrable g π₂ := cInt hg
  have hx : ∀ p, |f p - g p| ≤ 2 * δ * f p + (g p - f p) := by
    intro p
    exact abs_le.mpr ⟨by linarith only [mul_nonneg hd (hp p)],by linarith only [h p]⟩
  refine (integral_mono (hi.sub hj).abs ((hi.const_mul _).add (hj.sub hi)) hx).trans_eq ?_
  change (∫ p, 2 * δ * f p + (g p - f p) ∂π₂) = _
  rw [integral_add (hi.const_mul _) (hj.sub' hi),integral_sub hj hi,integral_const_mul,h₁,h₂]
  ring

def distance (β : ℝ) (j : ℕ) (q : E) (V W : Y) (b : E) :=
  ∫ p, |pins m β V (patches m j q) ∅ p * pins m β W ∅ b p -
    pins m β (graft m j q V W) (patches m j q) b p| ∂π₂

theorem distance_le {q : E} (hj : 3 ≤ j) (ht : 2 * j ^ 4 < m)
    (hd : dispersed m j q) (hv : appropriate m j β V) (hw : appropriate m j β W)
    (b : E) : distance m β j q V W b ≤ 2 * (q.card * (6 * cost j)) := by
  have h₁ := pins_sees m β V (patches m j q) ∅
  have h₂ := pins_sees m β W ∅ b
  have h₃ := pins_sees m β (graft m j q V W) (patches m j q) b
  refine normalized_deficit m (h₁.1.mul h₂.1) h₃.1
    (fun p ↦ mul_nonneg (h₁.2.1 p) (h₂.2.1 p)) ?_ (pins_integral m β _ _ _)
    (by unfold cost; positivity) (joint_under_graft m hj ht hd hv hw b)
  rw [factor (disjoint_empty_right _) h₁ h₂,pins_integral,pins_integral,one_mul]

theorem distance_trivial (β : ℝ) (j : ℕ) (q : E) (V W : Y) (b : E) :
    distance m β j q V W b ≤ 2 := by
  have h₁ := pins_sees m β V (patches m j q) ∅
  have h₂ := pins_sees m β W ∅ b
  have h₃ := pins_sees m β (graft m j q V W) (patches m j q) b
  rw [← mul_one (2 : ℝ)]
  refine normalized_deficit m (h₁.1.mul h₂.1) h₃.1
    (fun p ↦ mul_nonneg (h₁.2.1 p) (h₂.2.1 p)) ?_ (pins_integral m β _ _ _)
    zero_le_one (fun p ↦ by rw [sub_self,zero_mul]; exact h₃.2.1 p)
  rw [factor (disjoint_empty_right _) h₁ h₂,pins_integral,pins_integral,one_mul]

theorem graft_cont (j : ℕ) (q : E) :
    Continuous (fun x : Y × Y ↦ graft m j q x.1 x.2) := by
  classical
  refine continuous_pi fun e ↦ ?_
  simp only [graft,replaceOn]
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  exact (continuous_apply _).comp continuous_snd

theorem pins_cont (β : ℝ) (a b : E) :
    Continuous (fun x : Y × Ω ↦ pins m β x.1 a b x.2) := by
  have hf := fixed_cont S m (M := upper m) strength β
  have hn : Continuous (fun V : Y ↦ total (F β V)) :=
    continuous_integral_compact π₂ _ hf
  exact (joint_view hf a b).div (hn.comp continuous_fst) fun x ↦
    (total_pos (fixing hf x.1) (fixed_pos S m strength β x.1)).ne'

private theorem product_distance {X D : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    (f g h : X → D → ℝ) (T : X → X → X)
    (hf : Continuous (fun x : X × D ↦ f x.1 x.2))
    (hg : Continuous (fun x : X × D ↦ g x.1 x.2))
    (hh : Continuous (fun x : X × D ↦ h x.1 x.2))
    (ht : Continuous (fun x : X × X ↦ T x.1 x.2)) :
    Continuous (fun x : X × X ↦ ∫ p, |f x.1 p * g x.2 p - h (T x.1 x.2) p| ∂μ) := by
  refine continuous_integral_compact μ
    (fun (x : X × X) p ↦ |f x.1 p * g x.2 p - h (T x.1 x.2) p|) ?_
  have h₁ : Continuous (fun x : (X × X) × D ↦ f x.1.1 x.2) :=
    hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun x : (X × X) × D ↦ g x.1.2 x.2) :=
    hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h₃ : Continuous (fun x : (X × X) × D ↦ h (T x.1.1 x.1.2) x.2) :=
    hh.comp ((ht.comp continuous_fst).prodMk continuous_snd)
  exact ((h₁.mul h₂).sub h₃).abs

theorem distance_cont (β : ℝ) (j : ℕ) (q b : E) :
    Continuous (fun x : Y × Y ↦ distance m β j q x.1 x.2 b) :=
  product_distance π₂ (fun V ↦ pins m β V (patches m j q) ∅)
    (fun W ↦ pins m β W ∅ b) (fun T ↦ pins m β T (patches m j q) b) (graft m j q)
    (pins_cont m β _ _) (pins_cont m β _ _) (pins_cont m β _ _) (graft_cont m j q)

local notation "ν" => linkHaar4D G (upper m)

def prior (β : ℝ) (V : Y) := total (F β V) / wilsonPartition4D G chi β (lower m)

theorem prior_cont (β : ℝ) : Continuous (prior m β) :=
  (continuous_integral_compact π₂ _ (fixed_cont S m (M := upper m) strength β)).div_const _

theorem Z_pos (β : ℝ) : 0 < wilsonPartition4D G chi β (lower m) :=
  wilsonPartition4D_pos G (continuous_charPlaq G su2FundRep) β _

theorem prior_pos (β : ℝ) (V : Y) : 0 < prior m β V :=
  div_pos (total_pos (fixing (fixed_cont S m strength β) V) (fixed_pos S m strength β V))
    (Z_pos m β)

theorem prior_total (β : ℝ) : (∫ V, prior m β V ∂ν) = 1 := by
  simp only [prior,integral_div,fixed_total]
  exact (div_eq_iff (Z_pos m β).ne').mpr ((mass_retained strength β).trans (one_mul _).symm)

theorem prior_discard (hw : works m j β) :
    ∃ D, IsClosed D ∧ (∫ V in D, prior m β V ∂ν) ≤ Real.exp (- (j : ℝ) ^ 2) ∧
      ∀ V ∉ D, appropriate m j β V := by
  obtain ⟨D,hD,hd,hv⟩ := hw
  refine ⟨D,hD,?_,hv⟩
  simp only [prior,integral_div]
  rw [lost S m strength β hD.measurableSet,mul_div_cancel_right₀ _ (Z_pos m β).ne']
  exact hd

def mean (β : ℝ) (f : Y → ℝ) := ∫ V, prior m β V * f V ∂ν

theorem mean_upper {f : Y → ℝ} (hf : Continuous f) {c : ℝ} (h : ∀ V, f V ≤ c) :
    mean m β f ≤ c := by
  have h₁ := prior_cont m β
  refine (integral_mono (cInt (h₁.mul hf)) (cInt (h₁.mul continuous_const))
    (fun V ↦ mul_le_mul_of_nonneg_left (h V) (prior_pos m β V).le)).trans_eq ?_
  change (∫ V, prior m β V * c ∂ν) = c
  rw [integral_mul_const,prior_total,one_mul]

theorem mean_cont {f : Y → Y → ℝ} (hf : Continuous (Function.uncurry f)) (β : ℝ) :
    Continuous (fun V ↦ mean m β (f V)) :=
  continuous_integral_compact ν (fun V W ↦ prior m β W * f V W)
    (((prior_cont m β).comp continuous_snd).mul hf)

theorem mean_estimate {f : Y → ℝ} (hf : Continuous f) (h : ∀ V, f V ≤ 2)
    {δ τ : ℝ} (hd : 0 ≤ δ) {D : Set Y} (hD : MeasurableSet D)
    (he : (∫ V in D, prior m β V ∂ν) ≤ τ) (hs : ∀ V ∉ D, f V ≤ δ) :
    mean m β f ≤ δ + 2 * τ := by
  have hp : Integrable (prior m β) ν := cInt (prior_cont m β)
  have hi : Integrable (fun V ↦ prior m β V * f V) ν := cInt ((prior_cont m β).mul hf)
  have h₁ : (∫ V in D, prior m β V * f V ∂ν) ≤ 2 * ∫ V in D, prior m β V ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono hi.integrableOn (hp.integrableOn.const_mul _) fun V ↦
      (mul_le_mul_of_nonneg_left (h V) (prior_pos m β V).le).trans_eq (mul_comm _ _)
  have h₂ : (∫ V in Dᶜ, prior m β V * f V ∂ν) ≤ δ * ∫ V in Dᶜ, prior m β V ∂ν := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi.integrableOn (hp.integrableOn.const_mul _) hD.compl fun V hv ↦
      (mul_le_mul_of_nonneg_left (hs V hv) (prior_pos m β V).le).trans_eq (mul_comm _ _)
  have h₃ : (∫ V in Dᶜ, prior m β V ∂ν) ≤ 1 :=
    (setIntegral_le_integral hp (ae_of_all _ fun V ↦ (prior_pos m β V).le)).trans_eq
      (prior_total m β)
  rw [mean,← integral_add_compl hD hi]
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_left h₃ hd]

def average₂ (β : ℝ) (f : Y → Y → ℝ) :=
  mean m β (fun V ↦ mean m β (f V))

theorem double_estimate (β : ℝ) (f : Y → Y → ℝ) {δ τ : ℝ}
    (hc : Continuous (Function.uncurry f)) (ht : ∀ V W, f V W ≤ 2)
    (hd : 0 ≤ δ) (hn : 0 ≤ τ) {D : Set Y} (hD : MeasurableSet D)
    (he : (∫ V in D, prior m β V ∂ν) ≤ τ)
    (h : ∀ V ∉ D, ∀ W ∉ D, f V W ≤ δ) :
    average₂ m β f ≤ δ + 4 * τ := by
  have hs (V : Y) : Continuous (f V) :=
    hc.comp (show Continuous (fun W : Y ↦ (V,W)) from continuous_const.prodMk continuous_id)
  have ha (V) : mean m β (f V) ≤ 2 := mean_upper m (hs V) (ht V)
  have hb (V) (hv : V ∉ D) : mean m β (f V) ≤ δ + 2 * τ :=
    mean_estimate m (hs V) (ht V) hd hD he (h V hv)
  have hx := mean_estimate m (mean_cont m hc β) ha
    (show 0 ≤ δ + 2 * τ by positivity) hD he hb
  exact hx.trans_eq (by ring)

def expected (β : ℝ) (j : ℕ) (q b : E) :=
  average₂ m β (fun V W ↦ distance m β j q V W b)

theorem expected_le {q : E} (hj : 3 ≤ j) (ht : 2 * j ^ 4 < m)
    (hd : dispersed m j q) (hw : works m j β) (b : E) :
    expected m β j q b ≤ 2 * (q.card * (6 * cost j)) + 4 * Real.exp (- (j : ℝ) ^ 2) := by
  obtain ⟨D,hD,he,hv⟩ := prior_discard m hw
  exact double_estimate m β (fun V W ↦ distance m β j q V W b)
    (distance_cont m β j q b) (fun V W ↦ distance_trivial m β j q V W b)
    (by unfold cost; positivity) (by positivity) hD.measurableSet he
    (fun V hV W hW ↦ distance_le m hj ht hd (hv V hV) (hv W hW) b)

end Box

theorem every_interval (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∀ m, 2 * (m + 1) = 2 ^ j * M →
      ∀ q, dispersed m j q → ∀ b, expected m β j q b ≤
        3 * (1 / 2 : ℝ) ^ (j ^ 2) + 4 * Real.exp (- (j : ℝ) ^ 2) := by
  filter_upwards [eventually_ge_atTop 3,every_band M,margin M,decay M]
    with j hj hw ht hc β hβ m hm q hd b
  rw [← hm] at ht
  rw [card_space,← hm,← card_space (2 * (m + 1))] at hc
  have ht' : 2 * j ^ 4 < m := by
    change 2 * j ^ 4 < 2 * (m + 1) / 64 - 1 at ht
    omega
  have hq : (q.card : ℝ) * (4 * cost j) ≤ (1 / 2 : ℝ) ^ (j ^ 2) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ q))
      (by unfold cost; positivity)).trans hc
  exact (expected_le m hj ht' hd (hw β hβ m hm) b).trans (by linarith only [hq])

end Aperanton.NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D
