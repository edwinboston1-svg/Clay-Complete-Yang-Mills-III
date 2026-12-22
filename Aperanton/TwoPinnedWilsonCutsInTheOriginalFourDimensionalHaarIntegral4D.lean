import Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
import Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D

/-!
# Conditional Wilson pins on the original four-dimensional torus

Exchange the links of two prescribed slices with exterior copies of
their Haar fields. After integrating the other links the resulting
density is pointwise the square of the Wilson slab. Pinning any
subsets of the two slices gives the corresponding Haar projection.
The identity covers every choice of the pins, including choices of
zero probability.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (haar_auto)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
  (splice splice_joint viewed viewed_cont density density_cont)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (patch)

namespace Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (S : Fin 3 → ℕ) (m : ℕ)
local notation "G" => SU2Group
local notation "C" => su2GaugeCarrier
local notation "Z" => Link3D S
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "L" => m + m + 1 + 1
local notation "N" => cons4 (m + m + 1 + 1) S
local notation "Λ" => Link4D (cons4 (m + m + 1 + 1) S)
local notation "Q" => Link4D (cons4 (m + m + 1 + 1) S) → SU2Group
local notation "π₂" => Measure.prod (sliceHaar3D G S) (sliceHaar3D G S)
local notation "π" => linkHaar4D G (cons4 (m + m + 1 + 1) S)
local notation "P" => (oppositeCuts S m : Q → Ω)

def lo (n : ℕ) := (ZMod.finEquiv (n + n + 1 + 1)) 0
def hi (n : ℕ) :=
  (ZMod.finEquiv (n + n + 1 + 1)) (⟨n,by omega⟩ : Fin (n + n + 1)).succ

theorem different (n : ℕ) : lo n ≠ hi n := by
  intro h
  have e := (ZMod.finEquiv (n + n + 1 + 1)).injective h
  have e' := congrArg Fin.val e
  simp at e'

def location : Z ⊕ Z → Λ
  | .inl i => linkSplitEquiv L S (.inr (lo m,i))
  | .inr i => linkSplitEquiv L S (.inr (hi m,i))

theorem location_inj : Function.Injective (location S m) := by
  rintro (i|i) (j|j) h <;> have e := Sum.inr.inj ((linkSplitEquiv L S).injective h)
  · exact congrArg Sum.inl (congrArg Prod.snd e)
  · exact ((different m) (congrArg Prod.fst e)).elim
  · exact ((different m) (congrArg Prod.fst e.symm)).elim
  · exact congrArg Sum.inr (congrArg Prod.snd e)

def readPair (p : Ω) : Z ⊕ Z → G := Sum.elim p.1 p.2

open Classical in
def put (p : Ω) (U : Q) : Q :=
  fun e ↦ if h : ∃ i, location S m i = e then readPair S p h.choose else U e

theorem put_in (p : Ω) (U : Q) (i : Z ⊕ Z) :
    put S m p U (location S m i) = readPair S p i := by
  have h : ∃ j, location S m j = location S m i := ⟨i,rfl⟩
  rw [put,dite_eq_left h,location_inj S m h.choose_spec]

theorem put_off (p : Ω) (U : Q) {e : Λ} (he : ¬∃ i, location S m i = e) :
    put S m p U e = U e := by rw [put,dite_eq_right he]

theorem put_cont : Continuous (Function.uncurry (put S m)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases he : ∃ i, location S m i = e
  · obtain ⟨i,rfl⟩ := he
    have h (z : Ω × Q) : Function.uncurry (put S m) z (location S m i) =
        readPair S z.1 i := put_in S m _ _ _
    simp_rw [h]
    rcases i with i|i
    · exact (continuous_apply i).comp (continuous_fst.comp continuous_fst)
    · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  · have h (z : Ω × Q) : Function.uncurry (put S m) z e = z.2 e := put_off S m _ _ he
    simp_rw [h]
    exact (continuous_apply e).comp continuous_snd

theorem put_twice (p q : Ω) (U : Q) : put S m p (put S m q U) = put S m p U := by
  funext e
  by_cases he : ∃ i, location S m i = e
  · obtain ⟨i,rfl⟩ := he
    rw [put_in,put_in]
  · rw [put_off S m _ _ he,put_off S m _ _ he,put_off S m _ _ he]

theorem read_cont : Continuous (P) :=
  (continuous_sliceAt (lo m)).prodMk (continuous_sliceAt (hi m))

theorem read_location (U : Q) (i : Z ⊕ Z) : readPair S (P U) i = U (location S m i) := by
  cases i <;> rfl

theorem read_put (p : Ω) (U : Q) : P (put S m p U) = p := by
  apply Prod.ext <;> funext i
  · exact put_in S m p U (.inl i)
  · exact put_in S m p U (.inr i)

variable [∀ i, NeZero (S i)]

def swapCuts (z : Ω × Q) := (P z.2,put S m z.1 z.2)

omit [∀ i, NeZero (S i)] in
theorem swap_cont : Continuous (swapCuts S m) :=
  ((read_cont S m).comp continuous_snd).prodMk (put_cont S m)

theorem twice : Function.Involutive (swapCuts S m) := by
  intro z
  apply Prod.ext
  · exact read_put S m z.1 z.2
  · change put S m (P z.2) (put S m z.1 z.2) = z.2
    funext e
    by_cases he : ∃ i, location S m i = e
    · obtain ⟨i,rfl⟩ := he
      rw [put_in,read_location]
    · rw [put_off S m _ _ he,put_off S m _ _ he]

theorem multiplicative (x y : Ω × Q) :
    swapCuts S m (x * y) = swapCuts S m x * swapCuts S m y := by
  apply Prod.ext
  · rfl
  · change put S m (x.1 * y.1) (x.2 * y.2) = put S m x.1 x.2 * put S m y.1 y.2
    funext e
    rw [Pi.mul_apply]
    by_cases he : ∃ i, location S m i = e
    · obtain ⟨i,rfl⟩ := he
      rw [put_in,put_in,put_in]
      cases i <;> rfl
    · rw [put_off S m _ _ he,put_off S m _ _ he,put_off S m _ _ he]
      rfl

theorem preserve {f : Ω × Q → ℝ} (hf : Continuous f) :
    ∫ z, f (swapCuts S m z) ∂(π₂).prod π = ∫ z, f z ∂(π₂).prod π := by
  let _ : (sliceHaar3D G S).IsMulLeftInvariant := by unfold sliceHaar3D; infer_instance
  let _ : (sliceHaar3D G S).IsMulRightInvariant := by unfold sliceHaar3D; infer_instance
  let _ : (π).IsMulLeftInvariant := by unfold linkHaar4D; infer_instance
  let _ : (π).IsMulRightInvariant := by unfold linkHaar4D; infer_instance
  let _ : (π₂).IsMulLeftInvariant := inferInstance
  let _ : (π₂).IsMulRightInvariant := inferInstance
  exact haar_auto ((π₂).prod π) (swap_cont S m) (twice S m) (multiplicative S m) hf

def pinned (f : Q → ℝ) (p : Ω) := ∫ U, f (put S m p U) ∂π

theorem pinned_cont {f : Q → ℝ} (hf : Continuous f) : Continuous (pinned S m f) :=
  continuous_integral_compact π (fun p U ↦ f (put S m p U)) (hf.comp (put_cont S m))

theorem pinned_pos {f : Q → ℝ} (hf : Continuous f) (hp : ∀ U, 0 < f U) (p : Ω) :
    0 < pinned S m f p := by
  have hc : Continuous (fun U ↦ f (put S m p U)) :=
    hf.comp ((put_cont S m).comp (continuous_const.prodMk continuous_id))
  rw [pinned,integral_pos_iff_support_of_nonneg (fun _ ↦ (hp _).le) (cInt hc)]
  have h : Function.support (fun U ↦ f (put S m p U)) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ (hp _).ne'
  rw [h,measure_univ]
  exact zero_lt_one

theorem pinned_le {f g : Q → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U, f U ≤ g U) (p : Ω) : pinned S m f p ≤ pinned S m g p := by
  have hc : Continuous (put S m p) := (put_cont S m).comp (continuous_const.prodMk continuous_id)
  exact integral_mono (cInt (hf.comp hc)) (cInt (hg.comp hc)) fun _ ↦ hle _

theorem change_of_variables {f : Ω → Q → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∫ p, ∫ U, f p (put S m p U) ∂π ∂π₂ = ∫ U, f (P U) U ∂π := by
  have hg : Continuous (fun z : Ω × Q ↦ f (P z.2) z.2) :=
    hf.comp (((read_cont S m).comp continuous_snd).prodMk continuous_snd)
  have he := preserve S m hg
  have hi : Integrable (fun z : Ω × Q ↦ f z.1 (put S m z.1 z.2)) ((π₂).prod π) :=
    cInt (hf.comp (continuous_fst.prodMk (put_cont S m)))
  simp only [swapCuts,read_put] at he
  rw [integral_prod _ hi,integral_fun_snd (fun U ↦ f (P U) U),probReal_univ,one_smul] at he
  exact he

theorem tested {f : Q → ℝ} (hf : Continuous f) {g : Ω → ℝ} (hg : Continuous g) :
    ∫ p, pinned S m f p * g p ∂π₂ = ∫ U, f U * g (P U) ∂π := by
  have he := change_of_variables S m (f := fun p U ↦ f U * g p)
    ((hf.comp continuous_snd).mul (hg.comp continuous_fst))
  simpa only [pinned,integral_mul_const] using he

theorem pinned_total {f : Q → ℝ} (hf : Continuous f) :
    ∫ p, pinned S m f p ∂π₂ = ∫ U, f U ∂π := by
  simpa only [mul_one] using tested S m hf (continuous_const (y := (1 : ℝ)))

def install (c d : E) (p : Ω) (U : Q) := put S m (splice c d p (P U)) U

omit [∀ i, NeZero (S i)] in
theorem install_cont (c d : E) (p : Ω) : Continuous (install S m c d p) :=
  (put_cont S m).comp
    (((splice_joint c d).comp (continuous_const.prodMk (read_cont S m))).prodMk continuous_id)

theorem partial_integral {f : Q → ℝ} (hf : Continuous f) (c d : E) (p : Ω) :
    ∫ U, f (install S m c d p U) ∂π = viewed c d (pinned S m f) p := by
  have he := pinned_total S m (hf.comp (install_cont S m c d p))
  simp only [Function.comp_apply,pinned,install,read_put,put_twice] at he
  exact he.symm

theorem original (c d : E) (U : Q) : install S m c d (P U) U = U := by
  have hh : splice c d (P U) (P U) = P U := by
    apply Prod.ext <;> funext i <;> simp [splice,patch]
  rw [install,hh]
  funext e
  by_cases he : ∃ i, location S m i = e
  · obtain ⟨i,rfl⟩ := he
    rw [put_in,read_location]
  · exact put_off S m _ _ he

variable (t : ℝ)
local notation "J" => wilsonSlab C t S m
local notation "W" => (wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq t : Q → ℝ)
local notation "B" => mass (sliceHaar3D G S) (wilsonSlab C t S m)

theorem partition :
    wilsonPartition4D G su2GaugeCarrier.wilsonPlaq t N = B :=
  (wilsonPartition4D_congr_sides G
    (congrArg (fun k ↦ cons4 k S) (show L = 2 * (m + 1) by omega))).trans
    (wilson_partition_eq_mass C t S m)

theorem integral_cuts {g : Ω → ℝ} (hg : Continuous g) :
    ∫ U, W U * g (P U) ∂π = ∫ p, density J p * g p ∂π₂ := by
  have hc : Continuous (Function.uncurry J) :=
    continuous_slab _ (wilsonLayer_continuous C t S) m
  have hp : 0 < B := mass_pos _ hc
    (slab_pos _ (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) m)
  have he := ymExpect4D_oppositeCuts C t S m g hg
  have hd : Measurable (fun p : Ω ↦ ENNReal.ofReal (J p.1 p.2 ^ 2 / B)) :=
    ((hc.pow 2).div_const _).measurable.ennreal_ofReal
  rw [ymExpect4D,partition,endpointLaw,
    integral_withDensity_eq_integral_toReal_smul hd
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at he
  apply (div_left_inj' hp.ne').mp
  refine he.trans ?_
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  change (ENNReal.ofReal (J p.1 p.2 ^ 2 / B)).toReal • g p = J p.1 p.2 ^ 2 * g p / B
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hp.le),smul_eq_mul,div_mul_eq_mul_div]

theorem weight_cont : Continuous (W : Q → ℝ) :=
  continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) t

theorem density_eq : pinned S m W = density J := by
  let _ : (π₂).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  let a := pinned S m W
  let b := density J
  have ha : Continuous a := pinned_cont S m (weight_cont S m t)
  have hb : Continuous b := density_cont (continuous_slab _ (wilsonLayer_continuous C t S) m)
  have hf : Continuous (fun p ↦ a p - b p) := ha.sub hb
  have he : ∫ p, a p * (a p - b p) ∂π₂ = ∫ p, b p * (a p - b p) ∂π₂ :=
    (tested S m (weight_cont S m t) hf).trans (integral_cuts S m t hf)
  have hi : Integrable (fun p ↦ a p * (a p - b p)) π₂ := cInt (ha.mul hf)
  have hj : Integrable (fun p ↦ b p * (a p - b p)) π₂ := cInt (hb.mul hf)
  have hz : ∫ p, (a p - b p) ^ 2 ∂π₂ = 0 := by
    simp_rw [sq,sub_mul]
    rw [integral_sub hi hj,he,sub_self]
  funext p
  change a p = b p
  by_contra hn
  have hsq : Continuous (fun p ↦ (a p - b p) ^ 2) := hf.pow 2
  exact hz.not_gt (integral_pos_of_integrable_nonneg_nonzero hsq (cInt hsq)
    (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr hn)))

theorem wilson_partial (c d : E) (p : Ω) :
    ∫ U, W (install S m c d p U) ∂π = viewed c d (density J) p := by
  rw [partial_integral S m (weight_cont S m t),density_eq]


end Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
