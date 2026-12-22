import Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D
import Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
import Aperanton.LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D
import Aperanton.RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D
import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D

/-!
# Information of separated Wilson patches against an entire opposite cut

In the Wilson block integral at any fixed regular retained field, expose
a patch of raw spatial links. The opposite cut may be observed in its
entirety. Earlier patches need only avoid the larger ball of the new
one. This gives a common bound independent of the number of links
in a patch and independent of the values of the pins.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (oppositeCuts)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (patch)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D (Knows splice)
open Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
  (location lo hi different read_location read_cont tested weight_cont)
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D (total)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
  (fixed fixed_total fixed_cont fixed_pos)
open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D
  (strength side fine doubled admissible regular every_late_band)
open Aperanton.LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D
  (reads touches avoids raw_product_bound)
open Aperanton.RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D
  (tests sees separated learned learn_list)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
  (fineBlock4D fineBlock4D_eq_halfSite4D)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
  (concentricBlockBall4D)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_triangle siteInfDist_symm siteInfDist_self)
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
  (fineBlock4D_shiftSite4D_siteInfDist_le_one)
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
  (siteInfDist_le_two_mul_halfSite4D_add_one)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (pickup pickup_eq retainedWeight)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
  (Relative retained_positive)
open Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D (card_space)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

namespace Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

theorem block_lower {C N : Fin 4 → ℕ} [∀ i, NeZero (C i)] [∀ i, NeZero (N i)]
    (h : ∀ i, N i = 2 * C i) (x y : Site4D N) :
    siteInfDist x y ≤ 2 * siteInfDist (fineBlock4D h x) (fineBlock4D h y) + 1 := by
  have he : N = fun i ↦ 2 * C i := funext h
  subst N
  rw [fineBlock4D_eq_halfSite4D,fineBlock4D_eq_halfSite4D]
  exact siteInfDist_le_two_mul_halfSite4D_add_one x y

theorem opposite (m : ℕ) :
    torusCoordDist (m + m + 1 + 1) (lo m) (hi m) = m + 1 := by
  have hz : lo m = 0 := rfl
  let _ : NeZero (hi m) := ⟨fun h ↦ different m (h.trans hz.symm).symm⟩
  have he : (hi m).val = m + 1 := rfl
  rw [torusCoordDist,hz,sub_zero,zero_sub,ZMod.val_neg_of_ne_zero,he]
  omega

section Torus

variable (S : Fin 3 → ℕ) (m : ℕ)
local notation "Z" => Link3D S
local notation "E" => Finset (Link3D S)
local notation "N₀" => cons4 (m + m + 1 + 1) S
local notation "Q" => (Link4D (cons4 (m + m + 1 + 1) S) → SU2Group)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS
local notation "P" => (oppositeCuts S m : Q → Ω)

def observed (a b : E) (e : Link4D N₀) : Prop :=
  (∃ i ∈ a, location S m (.inl i) = e) ∨ (∃ i ∈ b, location S m (.inr i) = e)

theorem knows_links {a b : E} {g : Ω → ℝ} (hg : Knows a b g) :
    reads (observed S m a b) (fun U ↦ g (P U)) := by
  intro U W he
  have hx : splice a b (P U) (P W) = P W := by
    apply Prod.ext <;> funext i
    · by_cases hi : i ∈ a
      · simp only [splice,patch,hi,↓reduceIte]
        exact (read_location S m U (.inl i)).trans ((he _ (.inl ⟨i,hi,rfl⟩)).trans
          (read_location S m W (.inl i)).symm)
      · simp [splice,patch,hi]
    · by_cases hi : i ∈ b
      · simp only [splice,patch,hi,↓reduceIte]
        exact (read_location S m U (.inr i)).trans ((he _ (.inr ⟨i,hi,rfl⟩)).trans
          (read_location S m W (.inr i)).symm)
      · simp [splice,patch,hi]
  exact (hg _ _).symm.trans (congrArg g hx)

variable [∀ i, NeZero (S i)] {C : Fin 4 → ℕ} [∀ i, NeZero (C i)]
  (a β : ℝ) (V : Link4D C → G)

local notation "F" => (fixed S m a β V)
local notation "R₀" => (retainedWeight a β N₀ V)

theorem observe_mean {f : Ω → ℝ} (hf : Continuous f) :
    ∫ p, F p * f p ∂π₂ = R₀ * pickup a β (fun U ↦ f (P U)) V := by
  have hp : 0 < R₀ := retained_positive (N := N₀) a β V
  have hk := continuous_stapledBlockKer_left G (Nf := N₀)
    (continuous_charPlaq G su2FundRep) (a * β) V
  rw [pickup_eq,mul_div_cancel₀ _ hp.ne',fixed]
  have hw : Continuous (fun U ↦ stapledBlockKer G (Nf := N₀) chi (a * β) U V *
      wilsonBoltzmann4D chi β U) := hk.mul (weight_cont S m β)
  rw [tested S m hw hf]
  unfold stepStapledWeight
  simp only [mul_assoc]

omit [∀ i, NeZero (S i)] in
theorem time_distance (i k : Z) :
    m + 1 ≤ siteInfDist (location S m (.inl i)).1 (location S m (.inr k)).1 := by
  let x := (location S m (.inl i)).1
  let y := (location S m (.inr k)).1
  rw [← opposite m]
  exact Finset.le_sup (f := fun μ ↦ torusCoordDist (N₀ μ) (x μ) (y μ))
    (Finset.mem_univ (0 : Fin 4))

theorem distant_cut (h : ∀ i, N₀ i = 2 * C i) (i k : Z) {R : ℕ} (ht : 2 * R < m) :
    R < siteInfDist (fineBlock4D h (location S m (.inl i)).1)
      (fineBlock4D h (location S m (.inr k)).1) := by
  have he := (time_distance S m i k).trans (block_lower h _ _)
  omega

set_option maxHeartbeats 600000 in
-- Identifying both raw-link test integrals unfolds the dependent torus dimensions.
theorem patch_test (h : ∀ i, N₀ i = 2 * C i)
    {z : Site4D C} {I R J : ℕ} (hgap : I + 5 ≤ R)
    (hr : Relative L₂ a β h z I R J V)
    (s u b : E)
    (hin : ∀ e, observed S m s ∅ e → siteInfDist z (fineBlock4D h e.1) ≤ I + 3)
    (hout : ∀ e, observed S m u b e → R < siteInfDist z (fineBlock4D h e.1)) :
    tests F s u b (8 * (1 / 2 : ℝ) ^ J) := by
  intro f g hf hg
  let A : Set (Site4D N₀) := {x | siteInfDist z (fineBlock4D h x) ≤ I + 4}
  have ha (e) (he : observed S m s ∅ e) : touches A e := by
    refine ⟨(hin e he).trans (show I + 3 ≤ I + 4 by omega),?_⟩
    have hm := Nat.add_le_add (hin e he)
      (fineBlock4D_shiftSite4D_siteInfDist_le_one h e.1 e.2).2
    exact (siteInfDist_triangle z _ _).trans hm
  have hd (e) (he : observed S m u b e) : avoids A e := by
    have h₁ := hout e he
    have h₂ := (fineBlock4D_shiftSite4D_siteInfDist_le_one h e.1 e.2).2
    rw [siteInfDist_symm] at h₂
    have h₃ := siteInfDist_triangle z (fineBlock4D h (shiftSite4D e.1 e.2)) (fineBlock4D h e.1)
    simp only [avoids,A,Set.mem_ofPred_eq]
    omega
  have hx := raw_product_bound h A hr (hf.1.comp (read_cont S m)) (hg.1.comp (read_cont S m))
    (fun U ↦ hf.2.1 (P U)) (fun U ↦ hg.2.1 (P U))
    (knows_links S m hf.2.2) (knows_links S m hg.2.2) ha hd
    (fun e he ↦ mem_filter.mpr ⟨mem_univ _,hin e he⟩)
    (fun e he hm ↦ (hout e he).not_ge (mem_filter.mp hm).2)
  have hfg : Continuous (fun p ↦ f p * g p) := hf.1.mul hg.1
  rw [fixed_total,observe_mean S m a β V hfg,observe_mean S m a β V hf.1,
    observe_mean S m a β V hg.1]
  let X := pickup a β (fun U ↦ f (P U) * g (P U)) V
  let Y := pickup a β (fun U ↦ f (P U)) V
  let Z₁ := pickup a β (fun U ↦ g (P U)) V
  change |R₀ * (R₀ * X) - R₀ * Y * (R₀ * Z₁)| ≤ _ * (R₀ * Y * (R₀ * Z₁))
  rw [show R₀ * (R₀ * X) - R₀ * Y * (R₀ * Z₁) = R₀ ^ 2 * (X - Y * Z₁) by ring,
    abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg R₀)).trans_eq ?_
  change R₀ ^ 2 * (8 * (1 / 2 : ℝ) ^ J * Y * Z₁) = _
  ring

end Torus

section Slab

variable (l : ℕ) [NeZero l]
local notation "T" => space l
local notation "m₀" => (l / 64 - 1)
local notation "Z" => Link3D (space l)
local notation "E" => Finset (Link3D (space l))

def cell (i : Z) := fineBlock4D (doubled l) (location T m₀ (.inl i)).1

def close (j : ℕ) (i : Z) (s : E) :=
  ∀ k ∈ s, siteInfDist (cell l i) (cell l k) ≤ j ^ 4 / 2 + 3

def apart (j : ℕ) (i : Z) (u : E) :=
  ∀ k ∈ u, j ^ 4 < siteInfDist (cell l i) (cell l k)

def spaced (j : ℕ) : List E → Prop
  | [] => True
  | s :: t => (∃ i, close l j i s ∧ apart l j i (t.foldr (· ∪ ·) ∅)) ∧ spaced j t

variable {β : ℝ} {V : Link4D (side l) → G} {j : ℕ}

local notation "ρ" => fixed T m₀ strength β V

theorem one_patch (hj : 2 ≤ j) (ht : 2 * j ^ 4 < m₀) (hv : regular l j β V)
    {i : Z} {s u : E} (hs : close l j i s) (hu : apart l j i u) (b : E) :
    Disjoint s u ∧ tests ρ s u b ((1 / 4 : ℝ) ^ (j ^ 2)) := by
  have hj' : 16 ≤ j ^ 4 := by exact Nat.pow_le_pow_left hj 4
  have heq : 8 * (1 / 2 : ℝ) ^ (2 * j ^ 2 + 3) = (1 / 4 : ℝ) ^ (j ^ 2) := by
    rw [pow_add,pow_mul]
    norm_num
    ring
  constructor
  · exact Finset.disjoint_left.mpr fun k h₁ h₂ ↦
      (hu k h₂).not_ge ((hs k h₁).trans (by omega))
  rw [← heq]
  apply patch_test T m₀ strength β V (doubled l) (z := cell l i) (I := j ^ 4 / 2)
    (R := j ^ 4) (by omega) (hv _ _ _ le_rfl (by omega)).1
  · rintro e (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩)
    · exact hs k hk
    · simp at hk
  · rintro e (⟨k,hk,rfl⟩ | ⟨k,_,rfl⟩)
    · exact hu k hk
    · exact distant_cut T m₀ (doubled l) i k ht

theorem many_patches (hj : 2 ≤ j) (ht : 2 * j ^ 4 < m₀) (hv : regular l j β V)
    {ts : List E} (hs : spaced l j ts) (b : E) :
    learned ρ (ts.foldr (· ∪ ·) ∅) b ≤
      ts.length * (4 * (1 / 4 : ℝ) ^ (j ^ 2) * retainedWeight strength β (fine l) V) := by
  have hf : Continuous ρ := (fixed_cont T m₀ (M := side l) strength β).comp
    (continuous_const.prodMk continuous_id)
  have hp := fixed_pos T m₀ strength β V
  have he : separated ρ b ((1 / 4 : ℝ) ^ (j ^ 2)) ts := by
    induction ts with
    | nil => exact True.intro
    | cons s t ih =>
      obtain ⟨⟨i,hi,hu⟩,hs'⟩ := hs
      have h := one_patch l hj ht hv hi hu b
      exact ⟨h.1,h.2,ih hs'⟩
  have hδ : (1 / 4 : ℝ) ^ (j ^ 2) ≤ 1 / 2 := by
    have hx : 1 ≤ j ^ 2 := one_le_pow₀ (by omega)
    exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hx).trans
      (by norm_num)
  have hu := learn_list hf hp ts he (by positivity) hδ
  rw [fixed_total] at hu
  exact hu

end Slab

theorem margin (M : ℕ) [NeZero M] :
    ∀ᶠ j : ℕ in atTop, 2 * j ^ 4 < 2 ^ j * M / 64 - 1 := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 2,h.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 512 by norm_num))] with j hj he
  have h₁ : (512 : ℝ) * j ^ 4 < 2 ^ j := by
    linarith only [(div_lt_iff₀ (by positivity)).mp he]
  have h₂ : 512 * j ^ 4 < 2 ^ j * M :=
    (show 512 * j ^ 4 < 2 ^ j by exact_mod_cast h₁).trans_le
      (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  have h₃ : 1 ≤ j ^ 4 := one_le_pow₀ (by omega)
  omega

/-- Every nonempty patch can be charged to one distinct link. -/
theorem count_patches {l : ℕ} [NeZero l] {j : ℕ} (hj : 2 ≤ j)
    {ts : List (Finset (Link3D (space l)))} (hs : spaced l j ts)
    (hn : ∀ t ∈ ts, t.Nonempty) : ts.length ≤ Fintype.card (Link3D (space l)) := by
  have hx : ts.length ≤ (ts.foldr (· ∪ ·) ∅).card := by
    induction ts with
    | nil => simp
    | cons s t ih =>
      obtain ⟨⟨i,hi,hu⟩,ht⟩ := hs
      have hj' : 16 ≤ j ^ 4 := Nat.pow_le_pow_left hj 4
      have hd : Disjoint s (t.foldr (· ∪ ·) ∅) :=
        Finset.disjoint_left.mpr fun k h₁ h₂ ↦ (hu k h₂).not_ge ((hi k h₁).trans (by omega))
      have hle := ih ht (fun a ha ↦ hn a (List.mem_cons_of_mem _ ha))
      have hc := card_pos.mpr (hn s (by simp))
      simp only [List.foldr_cons,List.length_cons,card_union_of_disjoint hd]
      omega
  exact hx.trans (card_le_univ _)

theorem decay (M : ℕ) [NeZero M] :
    ∀ᶠ j : ℕ in atTop, (Fintype.card (Link3D (space (2 ^ j * M))) : ℝ) *
      (4 * (1 / 4 : ℝ) ^ (j ^ 2)) ≤ (1 / 2 : ℝ) ^ (j ^ 2) := by
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 10] with j hm hj
  have hcard : Fintype.card (Link3D (space (2 ^ j * M))) = 24 * (2 ^ j * M) ^ 3 := by
    exact_mod_cast card_space (2 ^ j * M)
  have hM : M ≤ 2 ^ j := hm.trans Nat.lt_two_pow_self.le
  have h₁ : 24 * (2 ^ j * M) ^ 3 * 4 ≤ 2 ^ (j ^ 2) := by
    calc
      _ ≤ 24 * (2 ^ j * 2 ^ j) ^ 3 * 4 := by gcongr
      _ ≤ 2 ^ (7 + (j + j) * 3) := by
        rw [pow_add,pow_mul,pow_add]
        have he : (96 : ℕ) ≤ 2 ^ 7 := by decide
        linarith only [Nat.mul_le_mul_right ((2 ^ j * 2 ^ j) ^ 3) he]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hj])
  rw [hcard,← mul_assoc]
  have h₂ : (↑(24 * (2 ^ j * M) ^ 3 : ℕ) : ℝ) * 4 ≤ 2 ^ (j ^ 2) := by exact_mod_cast h₁
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : (0 : ℝ) ≤ (1 / 4) ^ (j ^ 2))).trans_eq ?_
  rw [← mul_pow]
  norm_num

theorem all_spaced (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j,
      let l := 2 ^ j * M
      ∃ D, admissible l j β D ∧ ∀ V ∉ D, ∀ ts : List (Finset (Link3D (space l))),
        spaced l j ts → (∀ t ∈ ts, t.Nonempty) →
        learned (fixed (space l) (l / 64 - 1) strength β V) (ts.foldr (· ∪ ·) ∅) univ ≤
          (1 / 2 : ℝ) ^ (j ^ 2) * retainedWeight strength β (fine l) V := by
  filter_upwards [eventually_ge_atTop 2,every_late_band M,margin M,decay M]
    with j hj ha ht hd β hb
  obtain ⟨D,hD⟩ := ha β hb
  refine ⟨D,hD,?_⟩
  intro V hv ts hts hn
  have hx := many_patches _ hj ht (hD.2.2.2 V hv) hts univ
  rw [← mul_assoc] at hx
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (retained_positive _ _ _).le)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_patches hj hts hn))
    (by positivity)).trans hd

end Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D
