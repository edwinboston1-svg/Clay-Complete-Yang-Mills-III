import Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D
import Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D

/-!
# Separating the fine and retained contributions to Wilson cut information

First fix the retained field. With the old pins held fixed, replace the
conditional joint density of the two reveals by its two independent
marginals. Then integrate the retained field. The result can differ
from making the two reveals independent after integration. Their
difference is the covariance under the posterior law of the retained
field times the density of the old pins.

The information of the mixed law is bounded by twice the average
information at fixed retained field plus a sum of squared posterior
covariances. The first term sums exactly to the information of the
two full cuts at fixed field. No estimate uniform in the previously
revealed values is needed for this term.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
open Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D (ratio_knows)

namespace Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * Real.log v ≤ u * Real.log u + (v - u) := by
  have he := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hv hu)) hu.le
  rw [Real.log_div hv.ne' hu.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hu.ne'] at he
  linarith only [he]

theorem split_log {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * Real.log (x / z) ≤ 2 * (x * Real.log (x / y)) + (y ^ 2 / z - x) := by
  have he := tangent hx (div_pos (pow_pos hy 2) hz)
  rw [Real.log_div (pow_pos hy 2).ne' hz.ne',Real.log_pow] at he
  rw [Real.log_div hx.ne' hz.ne',Real.log_div hx.ne' hy.ne']
  push_cast at he
  linarith only [he]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]

omit [SecondCountableTopology Y] in
theorem log_sum {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ v, 0 < f v) (hq : ∀ v, 0 < g v)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ex : (∫ v, f v ∂ν) = x) (ey : (∫ v, g v ∂ν) = y) :
    x * Real.log (x / y) ≤ ∫ v, f v * Real.log (f v / g v) ∂ν := by
  have ht := div_pos hx hy
  have hc : Continuous (fun v ↦ f v * Real.log (f v / g v)) :=
    hf.mul ((hf.div hg (fun v ↦ (hq v).ne')).log (fun v ↦ (div_pos (hp v) (hq v)).ne'))
  have he : ∫ v, f v * Real.log (x / y) ∂ν ≤
      ∫ v, f v * Real.log (f v / g v) + (x / y * g v - f v) ∂ν := by
    refine integral_mono ((cInt hf).mul_const _)
      ((cInt hc).add (((cInt hg).const_mul _).sub' (cInt hf))) ?_
    intro v
    have h := tangent (hp v) (mul_pos ht (hq v))
    rw [Real.log_mul ht.ne' (hq v).ne'] at h
    dsimp only
    rw [Real.log_div (hp v).ne' (hq v).ne']
    linarith only [h]
  rw [integral_mul_const,integral_add (cInt hc) (((cInt hg).const_mul _).sub' (cInt hf)),
    integral_sub ((cInt hg).const_mul _) (cInt hf), integral_const_mul,ex,ey,
    div_mul_cancel₀ _ hy.ne',sub_self,add_zero] at he
  exact he

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "G" => SU2Group
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS

section Single

variable {w : Config S × Config S → ℝ} (hw : Continuous w) (hp : ∀ p, 0 < w p)
  {a b c d : Finset (Link3D S)}

def independent (w : Ω → ℝ) (a b c d : E) (p : Ω) :=
  viewed c b w p * viewed a d w p / viewed a b w p

def gain (w : Ω → ℝ) (a b c d : E) (p : Ω) :=
  viewed c d w p * Real.log (viewed c d w p / independent w a b c d p)

include hw hp

theorem independent_pos (a b c d : E) (p : Ω) : 0 < independent w a b c d p :=
  div_pos (mul_pos (viewed_pos hw hp _ _ p) (viewed_pos hw hp _ _ p))
    (viewed_pos hw hp _ _ p)

theorem independent_cont (a b c d : E) : Continuous (independent w a b c d) :=
  ((viewed_cont hw c b).mul (viewed_cont hw a d)).div (viewed_cont hw a b)
    fun p ↦ (viewed_pos hw hp _ _ p).ne'

omit hw hp in
theorem divided (w : Ω → ℝ) (a b c d : E) (p : Ω) :
    viewed c d w p / independent w a b c d p = ratio w a b c d p := by
  rw [independent,div_div_eq_mul_div,ratio]

theorem independent_total (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ p, independent w a b c d p ∂π₂ = ∫ p, w p ∂π₂ := by
  have hc : Continuous (fun p ↦ (ratio w a b c d p)⁻¹) :=
    (ratio_cont hw hp a b c d).inv₀ fun p ↦ (ratio_pos hw hp _ _ _ _ p).ne'
  have hk : Knows c d (fun p ↦ (ratio w a b c d p)⁻¹) :=
    fun p q ↦ congrArg Inv.inv (ratio_knows w ha hb p q)
  rw [← reciprocal hw hp ha hb,← view_test hw hc hk]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [← divided, inv_div, mul_div_cancel₀ _ (viewed_pos hw hp c d p).ne']

theorem gain_total (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ p, gain w a b c d p ∂π₂ = increase (score w) a b c d := by
  have hc := (ratio_cont hw hp a b c d).log fun p ↦ (ratio_pos hw hp _ _ _ _ p).ne'
  have hk : Knows c d (fun p ↦ Real.log (ratio w a b c d p)) :=
    fun p q ↦ congrArg Real.log (ratio_knows w ha hb p q)
  simp only [gain, divided]
  rw [view_test hw hc hk,log_increment hw hp]

end Single

section Mixtures

variable {w : Y → Config S × Config S → ℝ} (hw : Continuous (Function.uncurry w))
  (hp : ∀ v p, 0 < w v p) (hn : ν ≠ 0)
  {a b c d : Finset (Link3D S)}

def mix (w : Y → Ω → ℝ) (p : Ω) := ∫ v, w v p ∂ν

def washed (w : Y → Ω → ℝ) (a b c d : E) :=
  mix ν (fun v ↦ independent (w v) a b c d)

def retained (w : Y → Ω → ℝ) (a b c d : E) :=
  ∫ p, (washed ν w a b c d p - independent (mix ν w) a b c d p) ^ 2 /
    independent (mix ν w) a b c d p ∂π₂

def meanScore (w : Y → Ω → ℝ) (a b : E) := ∫ v, score (w v) a b ∂ν

local notation "W" => mix ν w

omit [MeasurableSpace Y] [BorelSpace Y] in
include hw in
theorem joint_view (a b : E) : Continuous (fun x : Y × Ω ↦ viewed a b (w x.1) x.2) :=
  continuous_integral_compact π₂ (fun (x : Y × Ω) q ↦ w x.1 (splice a b x.2 q))
    (hw.comp ((continuous_fst.comp continuous_fst).prodMk
      ((splice_joint a b).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

omit [SecondCountableTopology Y] in
include hw in
theorem mix_cont : Continuous W :=
  continuous_integral_compact ν (fun p v ↦ w v p) (hw.comp (continuous_snd.prodMk continuous_fst))

omit [∀ i, NeZero (S i)] [SecondCountableTopology Y] in
include hw hp hn in
theorem mix_pos (p : Ω) : 0 < W p := by
  have hc : Continuous (fun v ↦ w v p) := hw.comp (continuous_id.prodMk continuous_const)
  have hs : Function.support (fun v ↦ w v p) = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ (hp v p).ne'
  unfold mix
  rw [integral_pos_iff_support_of_nonneg (fun v ↦ (hp v p).le) (cInt hc),hs]
  exact Measure.measure_univ_pos.mpr hn

include hw in
theorem mix_view (a b : E) (p : Ω) :
    ∫ v, viewed a b (w v) p ∂ν = viewed a b W p := by
  have hc : Continuous (fun x : Y × Ω ↦ w x.1 (splice a b p x.2)) :=
    hw.comp (continuous_fst.prodMk ((splice_joint a b).comp (continuous_const.prodMk
      continuous_snd)))
  exact integral_integral_swap (f := fun v q ↦ w v (splice a b p q)) (cInt hc)

include hw in
theorem mix_total : ∫ p, W p ∂π₂ = ∫ v, ∫ p, w v p ∂π₂ ∂ν :=
  (integral_integral_swap (f := w) (cInt hw)).symm

omit [∀ i, NeZero (S i)] [BorelSpace Y] [MeasurableSpace Y] [CompactSpace Y]
  [SecondCountableTopology Y] in
include hw in
theorem fixing (v : Y) : Continuous (w v) :=
  hw.comp (continuous_const.prodMk continuous_id)

include hw hp

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem joint_independent (a b c d : E) :
    Continuous (Function.uncurry fun v ↦ independent (w v) a b c d) :=
  ((joint_view hw c b).mul (joint_view hw a d)).div (joint_view hw a b)
    fun x ↦ (viewed_pos (fixing hw x.1) (hp x.1) _ _ x.2).ne'

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem joint_gain (a b c d : E) :
    Continuous (Function.uncurry fun v ↦ gain (w v) a b c d) :=
  (joint_view hw c d).mul (((joint_view hw c d).div (joint_independent hw hp a b c d)
    (fun x ↦ (independent_pos (fixing hw x.1) (hp x.1) _ _ _ _ x.2).ne')).log fun x ↦
      (div_pos (viewed_pos (fixing hw x.1) (hp x.1) _ _ x.2)
        (independent_pos (fixing hw x.1) (hp x.1) _ _ _ _ x.2)).ne')

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem score_cont (a b : E) : Continuous (fun v ↦ score (w v) a b) :=
  continuous_integral_compact π₂ (fun v p ↦ w v p * Real.log (viewed a b (w v) p))
    (hw.mul ((joint_view hw a b).log
      fun x ↦ (viewed_pos (fixing hw x.1) (hp x.1) _ _ x.2).ne'))

theorem mean_increase (a b c d : E) :
    increase (meanScore ν w) a b c d = ∫ v, increase (score (w v)) a b c d ∂ν := by
  have hi (i k : E) := cInt (μ := ν) (score_cont hw hp i k)
  unfold increase meanScore
  rw [integral_sub ((hi c d).sub' (hi a d)) ((hi c b).sub' (hi a b)),
    integral_sub (hi c d) (hi a d),integral_sub (hi c b) (hi a b)]

theorem washed_total (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ p, washed ν w a b c d p ∂π₂ = ∫ p, W p ∂π₂ := by
  rw [washed,mix_total ν (joint_independent hw hp a b c d),mix_total ν hw]
  exact integral_congr_ae (ae_of_all _ fun v ↦ independent_total (fixing hw v) (hp v) ha hb)

theorem mixed_gain_total (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ p, mix ν (fun v ↦ gain (w v) a b c d) p ∂π₂ =
      increase (meanScore ν w) a b c d := by
  rw [mix_total ν (joint_gain hw hp a b c d),mean_increase ν hw hp]
  exact integral_congr_ae (ae_of_all _ fun v ↦ gain_total (fixing hw v) (hp v) ha hb)

include hn

theorem pointwise (a b c d : E) (p : Ω) :
    gain W a b c d p ≤ 2 * mix ν (fun v ↦ gain (w v) a b c d) p +
      (washed ν w a b c d p ^ 2 / independent W a b c d p - viewed c d W p) := by
  have hx := viewed_pos (mix_cont ν hw) (mix_pos ν hw hp hn) c d p
  have hy := mix_pos ν (joint_independent hw hp a b c d)
    (fun v ↦ independent_pos (fixing hw v) (hp v) a b c d) hn p
  have hz := independent_pos (mix_cont ν hw) (mix_pos ν hw hp hn) a b c d p
  have he := log_sum ν (f := fun v ↦ viewed c d (w v) p)
    (g := fun v ↦ independent (w v) a b c d p)
    ((joint_view hw c d).comp (continuous_id.prodMk continuous_const))
    ((joint_independent hw hp a b c d).comp (continuous_id.prodMk continuous_const))
    (fun v ↦ viewed_pos (fixing hw v) (hp v) c d p)
    (fun v ↦ independent_pos (fixing hw v) (hp v) a b c d p) hx hy
    (mix_view ν hw c d p) rfl
  exact (split_log hx hy hz).trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl)

theorem split_increment (ha : a ⊆ c) (hb : b ⊆ d) :
    increase (score W) a b c d ≤
      2 * increase (meanScore ν w) a b c d + retained ν w a b c d := by
  have hm := mix_cont ν hw
  have hq := mix_pos ν hw hp hn
  let X := viewed c d W
  let T := washed ν w a b c d
  let Z := independent W a b c d
  let K := mix ν (fun v ↦ gain (w v) a b c d)
  have hcX : Continuous X := viewed_cont hm c d
  have hcT : Continuous T := mix_cont ν (joint_independent hw hp a b c d)
  have hcZ : Continuous Z := independent_cont hm hq a b c d
  have hpZ (p) : 0 < Z p := independent_pos hm hq a b c d p
  have hcK : Continuous K := mix_cont ν (joint_gain hw hp a b c d)
  have hcg : Continuous (gain W a b c d) :=
    hcX.mul ((hcX.div hcZ (fun p ↦ (hpZ p).ne')).log
      fun p ↦ (div_pos (viewed_pos hm hq c d p) (hpZ p)).ne')
  have hcR : Continuous (fun p ↦ (T p - Z p) ^ 2 / Z p) :=
    ((hcT.sub hcZ).pow 2).div hcZ fun p ↦ (hpZ p).ne'
  have hx : ∫ p, X p ∂π₂ = ∫ p, W p ∂π₂ := viewed_total hm c d
  have ht : ∫ p, T p ∂π₂ = ∫ p, W p ∂π₂ := washed_total ν hw hp ha hb
  have hz : ∫ p, Z p ∂π₂ = ∫ p, W p ∂π₂ := independent_total hm hq ha hb
  have hk : ∫ p, K p ∂π₂ = increase (meanScore ν w) a b c d :=
    mixed_gain_total ν hw hp ha hb
  have he : ∫ p, gain W a b c d p ∂π₂ ≤
      ∫ p, (2 * K p + (T p - Z p) ^ 2 / Z p) +
        ((T p - Z p) + (T p - X p)) ∂π₂ := by
    refine integral_mono (cInt hcg) (cInt (((continuous_const.mul hcK).add hcR).add
      ((hcT.sub hcZ).add (hcT.sub hcX)))) ?_
    intro p
    refine (pointwise ν hw hp hn a b c d p).trans_eq ?_
    change 2 * K p + (T p ^ 2 / Z p - X p) = _
    have hne := (hpZ p).ne'
    field_simp
    ring
  have h₁ : Integrable (fun p ↦ 2 * K p + (T p - Z p) ^ 2 / Z p) π₂ :=
    cInt ((continuous_const.mul hcK).add hcR)
  have h₂ : Integrable (fun p ↦ (T p - Z p) + (T p - X p)) π₂ :=
    cInt ((hcT.sub hcZ).add (hcT.sub hcX))
  have h₃ : Integrable (fun p ↦ T p - Z p) π₂ := cInt (hcT.sub hcZ)
  have h₄ : Integrable (fun p ↦ T p - X p) π₂ := cInt (hcT.sub hcX)
  rw [gain_total hm hq ha hb,integral_add h₁ h₂,
    integral_add ((cInt hcK).const_mul _) (cInt hcR),
    integral_add h₃ h₄,
    integral_sub (cInt hcT) (cInt hcZ),integral_sub (cInt hcT) (cInt hcX),
    integral_const_mul,hk,ht,hz,hx,sub_self,add_zero,add_zero] at he
  exact he

/-- The full information of the fixed fields appears just once, even
though there are a volume squared many possible pairs of reveals. -/
theorem split_information :
    information W ≤ 2 * (∫ v, information (w v) ∂ν) + crossSum (retained ν w) := by
  let f := fun a b ↦ score W a b - 2 * meanScore ν w a b
  have he : crossSum (increase f) ≤ crossSum (retained ν w) := by
    apply crossSum_mono
    intro a b c d ha hb
    have hi := split_increment ν hw hp hn ha hb
    unfold increase at hi ⊢
    dsimp only [f]
    linarith only [hi]
  have ht : increase (meanScore ν w) ∅ ∅ univ univ =
      ∫ v, information (w v) ∂ν := by
    rw [mean_increase ν hw hp]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [information,increase]
    ring
  rw [← ht]
  unfold increase at he
  rw [decomposition f] at he
  dsimp only [f] at he
  unfold information increase
  linarith only [he]

/-- Weight the retained field by the likelihood of the old pins. -/
def posterior (w : Y → Ω → ℝ) (a b : E) (p : Ω) (f : Y → ℝ) :=
  (∫ v, viewed a b (w v) p * f v ∂ν) / viewed a b (mix ν w) p

def reveal (w : Y → Ω → ℝ) (a b c d : E) (p : Ω) (v : Y) :=
  viewed c d (w v) p / viewed a b (w v) p

theorem posterior_one (a b : E) (p : Ω) : posterior ν w a b p (fun _ ↦ 1) = 1 := by
  simp only [posterior,mul_one,mix_view ν hw]
  exact div_self (viewed_pos (mix_cont ν hw) (mix_pos ν hw hp hn) _ _ _).ne'

omit hn in
theorem posterior_mean (a b c d : E) (p : Ω) :
    posterior ν w a b p (reveal w a b c d p) = viewed c d W p / viewed a b W p := by
  unfold posterior reveal
  congr 1
  rw [← mix_view ν hw c d p]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  exact mul_div_cancel₀ _ (viewed_pos (fixing hw v) (hp v) _ _ p).ne'

theorem covariance (a b c d : E) (p : Ω) :
    washed ν w a b c d p - independent W a b c d p =
      viewed a b W p * (posterior ν w a b p
        (fun v ↦ reveal w a b c b p v * reveal w a b a d p v) -
        posterior ν w a b p (reveal w a b c b p) *
          posterior ν w a b p (reveal w a b a d p)) := by
  rw [posterior_mean ν hw hp,posterior_mean ν hw hp]
  have h : posterior ν w a b p (fun v ↦ reveal w a b c b p v * reveal w a b a d p v) =
      washed ν w a b c d p / viewed a b W p := by
    unfold posterior washed mix
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hne := (viewed_pos (fixing hw v) (hp v) a b p).ne'
    dsimp only [reveal,independent]
    field_simp
  rw [h]
  have hne := (viewed_pos (mix_cont ν hw) (mix_pos ν hw hp hn) a b p).ne'
  unfold independent
  field_simp

end Mixtures

section Wilson

open Aperanton.TwoPinnedWilsonCutsInTheOriginalFourDimensionalHaarIntegral4D
  (pinned pinned_cont pinned_le pinned_total pinned_pos put_cont put weight_cont density_eq
    partition)
open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D (portion pick integral_portion)
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D
  (total shortfall total_pos Retains)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (retainedWeight)
local notation "χ₀" => Aperanton.SU2StapledNormalizer4D.chi
open Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D (Shortfall)

variable (T : Fin 3 → ℕ) [∀ i, NeZero (T i)] (m : ℕ)
  {M : Fin 4 → ℕ} [∀ i, NeZero (M i)] (a β : ℝ) (D : Set (Link4D M → SU2Group))

local notation "N₀" => cons4 (m + m + 1 + 1) T
local notation "Q" => (Link4D (cons4 (m + m + 1 + 1) T) → SU2Group)
local notation "V₀" => (Link4D M → SU2Group)
local notation "X₀" => Config T × Config T
local notation "μ₀" => linkHaar4D G (cons4 (m + m + 1 + 1) T)
local notation "μ₁" => linkHaar4D G M
local notation "ν₁" => Measure.restrict (linkHaar4D G M) D
local notation "K" => (stapledBlockKer G (Nf := N₀) (Nc := M) χ₀ (a * β))
local notation "B" => (wilsonBoltzmann4D χ₀ β (N := N₀))
local notation "J" => wilsonSlab su2GaugeCarrier β T m

private theorem hχ : Continuous χ₀ := continuous_charPlaq G su2FundRep

def fixed (V : V₀) := pinned T m (fun U ↦ K U V * B U)

local notation "F" => (fixed T m (M := M) a β)

theorem fixed_cont : Continuous (Function.uncurry F) := by
  have hr : Continuous (fun x : (V₀ × X₀) × Q ↦ put T m x.1.2 x.2) :=
    (put_cont T m).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact continuous_integral_compact μ₀
    (fun (x : V₀ × X₀) U ↦ K (put T m x.2 U) x.1 * B (put T m x.2 U))
    (((continuous_stapledBlockKer G hχ (a * β)).comp
      (hr.prodMk (continuous_fst.comp continuous_fst))).mul ((weight_cont T m β).comp hr))

theorem fixed_pos (V : V₀) (p : X₀) : 0 < F V p :=
  pinned_pos T m ((continuous_stapledBlockKer_left G hχ (a * β) V).mul (weight_cont T m β))
    (fun U ↦ mul_pos (stapledBlockKer_pos G hχ (a * β) U V) (wilsonBoltzmann4D_pos χ₀ β U)) p

theorem fixed_total (V : V₀) : total (F V) = retainedWeight a β N₀ V :=
  pinned_total T m ((continuous_stapledBlockKer_left G hχ (a * β) V).mul (weight_cont T m β))

theorem recover : mix ν₁ F = pinned T m (portion a β D) := by
  funext p
  have hr : Continuous (fun x : V₀ × Q ↦ put T m p x.2) :=
    (put_cont T m).comp (continuous_const.prodMk continuous_snd)
  have hc : Continuous (fun x : V₀ × Q ↦ K (put T m p x.2) x.1 * B (put T m p x.2)) :=
    ((continuous_stapledBlockKer G hχ (a * β)).comp (hr.prodMk continuous_fst)).mul
      ((weight_cont T m β).comp hr)
  simp only [mix,fixed,pinned,portion,pick,← integral_mul_const]
  exact integral_integral_swap (f := fun V U ↦ K (put T m p U) V * B (put T m p U)) (cInt hc)

theorem portion_info (h : Retains T m β (portion a β D)) :
    information (pinned T m (portion a β D)) ≤
      2 * (∫ V in D, information (F V) ∂μ₁) + crossSum (retained ν₁ F) := by
  have hn : ν₁ ≠ 0 := by
    intro he
    have hp := pinned_pos T m h.cont h.pos (1 : X₀)
    rw [← recover T m a β D, mix, he, integral_zero_measure] at hp
    exact lt_irrefl _ hp
  rw [← recover T m a β D]
  exact split_information ν₁ (fixed_cont T m a β) (fixed_pos T m a β) hn

theorem two_contributions (h : Retains T m β (portion a β D))
    (hi : 2 * (∫ V in D, information (F V) ∂μ₁) + crossSum (retained ν₁ F) ≤
      (∫ V in D, retainedWeight a β N₀ V ∂μ₁) / 2048) :
    Shortfall (sliceHaar3D G T) J (1 / 2) (1 / 64) := by
  have hc := pinned_cont T m h.cont
  have hp := pinned_pos T m h.cont h.pos
  have had (p) : pinned T m (portion a β D) p ≤ density J p := by
    rw [← density_eq]
    exact pinned_le T m h.cont (weight_cont T m β) h.le p
  have ha : Continuous (Function.uncurry J) :=
    continuous_slab _ (wilsonLayer_continuous _ β T) m
  have hpos : ∀ x y, 0 < J x y :=
    slab_pos _ (wilsonLayer_continuous _ β T) (wilsonLayer_pos _ β T) m
  have hsymm : ∀ x y, J x y = J y x :=
    slab_symm _ (wilsonLayer_continuous _ β T) (wilsonLayer_symm _ β T) m
  apply shortfall hc hp ha hpos hsymm had
  · rw [total,pinned_total T m h.cont,← partition T m β]
    exact h.discard
  · rw [total,pinned_total T m h.cont,integral_portion]
    exact (portion_info T m a β D h).trans hi

end Wilson

end Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D
