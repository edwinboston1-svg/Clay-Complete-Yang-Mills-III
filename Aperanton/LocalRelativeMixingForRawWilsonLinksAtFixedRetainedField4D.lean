import Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D

/-!
# Relative mixing of the original links in a regular retained field

Average only the gauge variables at the endpoints of the inner
observation, fixing every block origin. The average is a function
of the local tree-gauge coordinates. The conditional Wilson measure
is unchanged and the distant observable is fixed throughout. The
relative estimate therefore applies to continuous observations of
the original links, including functions of individual link values.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
  (treeGaugeFixedNonTree)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
  (concentricBlockBall4D)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regNonTreeLinkSet)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks patchLinks_of_neg)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (pickup pickup_eq retainedWeight)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (Relative)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)
open Aperanton.SU2StapledNormalizer4D (chi)

namespace Aperanton.LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {M N : Fin 4 → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
  (h : ∀ i, N i = 2 * M i) (A : Set (Site4D N))

local notation "Q" => (Link4D N → SU2Group)
local notation "Y" => (Link4D M → SU2Group)
local notation "P" => (Site4D N → SU2Group)
local notation "ν" => probHaar (Site4D N → SU2Group)
local notation "π" => linkHaar4D G N

open Classical in
/-- Randomize only the indicated sites and leave every coarse origin fixed. -/
def clip (M : Fin 4 → ℕ) (A : Set (Site4D N)) (g : P) (x : Site4D N) : G :=
  if x ∈ A ∧ ¬∃ z : Site4D M, dblSite4D z = x then g x else 1

omit [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] in
theorem clip_origin (M : Fin 4 → ℕ) (g : P) :
    coarseGaugeOf (Nc := M) (clip M A g) = 1 := by
  funext z
  simp only [coarseGaugeOf,clip,Pi.one_apply]
  split
  · rename_i he
    exact (he.2 ⟨z,rfl⟩).elim
  · rfl

omit [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] in
theorem clip_product {u : P} (hu : coarseGaugeOf (Nc := M) u = 1)
    (g : P) {x : Site4D N} (hx : x ∈ A) : clip M A (g * u) x = clip M A g x * u x := by
  classical
  by_cases hz : ∃ z : Site4D M, dblSite4D z = x
  · have h₀ : u x = 1 := by
      obtain ⟨z,rfl⟩ := hz
      exact congrFun hu z
    simp [clip,hz,h₀]
  · simp [clip,hx,hz]

omit [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] in
theorem clip_cont (M : Fin 4 → ℕ) :
    Continuous (fun x : Q × P ↦ gaugeTransform4D (clip M A x.2) x.1) := by
  have hc (y : Site4D N) : Continuous (fun x : Q × P ↦ clip M A x.2 y) := by
    classical
    unfold clip
    split
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_const
  refine continuous_pi fun e ↦ ?_
  exact ((hc _).mul ((continuous_apply e).comp continuous_fst)).mul (hc _).inv

def avg (M : Fin 4 → ℕ) (A : Set (Site4D N)) (f : Q → ℝ) (U : Q) :=
  ∫ g, f (gaugeTransform4D (clip M A g) U) ∂ν

variable {f k : (Link4D N → G) → ℝ}

omit [∀ i, NeZero (M i)] in
theorem avg_cont (M : Fin 4 → ℕ) (hf : Continuous f) : Continuous (avg M A f) :=
  continuous_integral_compact ν (fun U g ↦ f (gaugeTransform4D (clip M A g) U))
    (hf.comp (clip_cont A M))

omit [∀ i, NeZero (M i)] in
theorem avg_nonneg (M : Fin 4 → ℕ) (hp : ∀ U, 0 ≤ f U) (U : Q) : 0 ≤ avg M A f U :=
  integral_nonneg fun _ ↦ hp _

def touches (A : Set (Site4D N)) (e : Link4D N) :=
  e.1 ∈ A ∧ shiftSite4D e.1 e.2 ∈ A

def reads (B : Link4D N → Prop) (f : Q → ℝ) : Prop :=
  ∀ U W : Q, (∀ e, B e → U e = W e) → f U = f W

omit [∀ i, NeZero (M i)] in
theorem inner_gauge {B : Link4D N → Prop} (hf : reads B f)
    (ha : ∀ e, B e → touches A e) {u : P} (hu : coarseGaugeOf (Nc := M) u = 1) (U : Q) :
    avg M A f (gaugeTransform4D u U) = avg M A f U := by
  have he (g : P) : f (gaugeTransform4D (clip M A g) (gaugeTransform4D u U)) =
      f (gaugeTransform4D (clip M A (g * u)) U) := by
    rw [← gaugeTransform4D_mul]
    refine hf _ _ fun e he ↦ ?_
    simp only [gaugeTransform4D,Pi.mul_apply,clip_product A hu g (ha e he).1,
      clip_product A hu g (ha e he).2]
  unfold avg
  simp_rw [he]
  exact integral_mul_right_eq_self (fun g ↦ f (gaugeTransform4D (clip M A g) U)) u

theorem avg_reads {B : Link4D N → Prop} (hf : reads B f)
    (ha : ∀ e, B e → touches A e) {Λ : Finset (Site4D M)}
    (hb : ∀ e, B e → fineBlock4D h e.1 ∈ Λ) :
    ReadsTreeGaugeOn h Λ (avg M A f) := by
  intro U W he
  rw [← inner_gauge A hf ha (coarseGaugeOf_intraBlockTreeGauge h U) U,
    ← inner_gauge A hf ha (coarseGaugeOf_intraBlockTreeGauge h W) W]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  refine hf _ _ fun e hs ↦ ?_
  have hc : gaugeTransform4D (intraBlockTreeGauge h U) U e =
      gaugeTransform4D (intraBlockTreeGauge h W) W e := by
    by_cases ht : e ∈ treeLinkFinset (Nc := M) (Nf := N)
    · obtain ⟨t,_,rfl⟩ := mem_image.mp ht
      rw [intraBlockTreeGauge_fixes_tree,intraBlockTreeGauge_fixes_tree]
    · exact he ⟨e,ht⟩ (hb e hs)
  exact congrArg (fun v ↦ clip M A g e.1 * v *
    (clip M A g (shiftSite4D e.1 e.2))⁻¹) hc

section Conditional

variable (a β : ℝ) (V : Link4D M → G)
local notation "W" => (wilsonBoltzmann4D chi β (N := N))
local notation "K" => (stapledBlockKer G (Nf := N) (Nc := M) chi (a * β))

private theorem hχ : Continuous chi := continuous_charPlaq G su2FundRep
private theorem hclass (g u : G) : chi (g * u * g⁻¹) = chi u := charPlaq_conj G su2FundRep g u

include h in
theorem insert_gauge (g : P) (f : Q → ℝ) :
    ∫ U, K U V * (W U * f (gaugeTransform4D (clip M A g) U)) ∂π =
      ∫ U, K U V * (W U * f U) ∂π := by
  let u := clip M A g
  let e := (gaugeHomeomorph4D G (N := N) u).toMeasurableEquiv
  have he : MeasurePreserving e π π := measurePreserving_gaugeTransform4D G u
  conv_rhs => rw [← he.map_eq,e.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  change K U V * (W U * f (gaugeTransform4D u U)) =
    K (gaugeTransform4D u U) V * (W (gaugeTransform4D u U) * f (gaugeTransform4D u U))
  rw [stapledBlockKer_intraBlock_gauge_inv G h hχ hclass (a * β) (clip_origin A M g),
    wilsonBoltzmann4D_gauge_invariant chi hclass β u U]

include h in
theorem pickup_avg (hf : Continuous f) :
    pickup a β (avg M A f) V = pickup a β f V := by
  have hc : Continuous (fun x : Q × P ↦ K x.1 V *
      (W x.1 * f (gaugeTransform4D (clip M A x.2) x.1))) :=
    ((continuous_stapledBlockKer_left G hχ (a * β) V).comp continuous_fst).mul
      (((continuous_wilsonBoltzmann4D G hχ β).comp continuous_fst).mul
        (hf.comp (clip_cont A M)))
  rw [pickup_eq,pickup_eq]
  unfold stepStapledWeight
  congr 1
  simp only [avg,← integral_const_mul]
  rw [integral_integral_swap (f := fun U g ↦ K U V *
    (W U * f (gaugeTransform4D (clip M A g) U))) (cInt hc)]
  simp_rw [insert_gauge h A a β V _ f]
  simp only [integral_const,probReal_univ,one_smul]

def avoids (A : Set (Site4D N)) (e : Link4D N) :=
  e.1 ∉ A ∧ shiftSite4D e.1 e.2 ∉ A

omit [∀ i, NeZero (M i)] in
theorem avg_mul (M : Fin 4 → ℕ) {D : Link4D N → Prop}
    (hk : reads D k) (hd : ∀ e, D e → avoids A e) (U : Q) :
    avg M A (fun U ↦ f U * k U) U = avg M A f U * k U := by
  have he (g : P) : k (gaugeTransform4D (clip M A g) U) = k U := by
    refine hk _ _ fun e he ↦ ?_
    simp [gaugeTransform4D,clip,(hd e he).1,(hd e he).2]
  simp only [avg,he,integral_mul_const]

end Conditional

theorem raw_product_bound {a β : ℝ} {V : Y} {z : Site4D M} {I R J : ℕ}
    (hr : Relative L₂ a β h z I R J V)
    {B D : Link4D N → Prop} (hf : Continuous f) (hk : Continuous k)
    (hp : ∀ U, 0 ≤ f U) (hq : ∀ U, 0 ≤ k U) (hi : reads B f) (ho : reads D k)
    (ha : ∀ e, B e → touches A e) (hd : ∀ e, D e → avoids A e)
    (hb : ∀ e, B e → fineBlock4D h e.1 ∈ concentricBlockBall4D z (I + 3))
    (he : ∀ e, D e → fineBlock4D h e.1 ∉ concentricBlockBall4D z R) :
    |pickup a β (fun U ↦ f U * k U) V - pickup a β f V * pickup a β k V| ≤
      8 * (1 / 2 : ℝ) ^ J * pickup a β f V * pickup a β k V := by
  let S := regNonTreeLinkSet h (concentricBlockBall4D z R)
  have hpatch (U : Q) (u : Subtype S → G) : k (patchLinks S u U) = k U := by
    refine ho _ _ fun e hD ↦ patchLinks_of_neg _ _ _ ?_
    exact fun hs ↦ he e hD hs.2
  have hc := avg_cont A M hf
  obtain ⟨X,hX⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨Y₀,hY⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hb₁ (U) : |avg M A f U| ≤ X := (Real.norm_eq_abs _).symm.trans_le (hX U (Set.mem_univ _))
  have hb₂ (U) : |k U| ≤ Y₀ := (Real.norm_eq_abs _).symm.trans_le (hY U (Set.mem_univ _))
  have hh := hr.product_bound S (fun _ ↦ True) (fun _ e ↦ e) (fun _ _ ↦ trivial)
    hc.measurable hb₁ (avg_nonneg A M hp) (avg_reads h A hi ha hb)
    hk.measurable hb₂ hpatch 1
  have h₁ : (fun U ↦ avg M A f U * k U) = avg M A (fun U ↦ f U * k U) :=
    funext fun U ↦ (avg_mul (f := f) A M ho hd U).symm
  have h₂ : (fun U ↦ |k U|) = k := funext fun U ↦ abs_of_nonneg (hq U)
  change |pickup a β (fun U ↦ avg M A f U * k U) V -
    pickup a β (avg M A f) V * pickup a β k V| ≤
    8 * (1 / 2 : ℝ) ^ J * pickup a β (avg M A f) V * pickup a β (fun U ↦ |k U|) V at hh
  rw [h₁,h₂,pickup_avg h A a β V hf,pickup_avg (f := fun U ↦ f U * k U) h A a β V
    (hf.mul hk)] at hh
  exact hh

open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D
  (strength side fine doubled regular)

/-- The exact relative error at radius j^4 on a regular retained field. -/
theorem regular_product_bound {l : ℕ} [NeZero l] {j : ℕ} {β : ℝ}
    {V : Link4D (side l) → G} (hv : regular l j β V)
    {z : Site4D (side l)} {I R : ℕ} (hR : R ≤ j ^ 4) (hI : 2 * I + j ^ 4 ≤ 2 * R)
    {f k : (Link4D (fine l) → G) → ℝ}
    {A : Set (Site4D (fine l))} {B D : Link4D (fine l) → Prop}
    (hf : Continuous f) (hk : Continuous k)
    (hp : ∀ U, 0 ≤ f U) (hq : ∀ U, 0 ≤ k U) (hi : reads B f) (ho : reads D k)
    (ha : ∀ e, B e → touches A e) (hd : ∀ e, D e → avoids A e)
    (hb : ∀ e, B e → fineBlock4D (doubled l) e.1 ∈ concentricBlockBall4D z (I + 3))
    (he : ∀ e, D e → fineBlock4D (doubled l) e.1 ∉ concentricBlockBall4D z R) :
    |pickup strength β (fun U ↦ f U * k U) V -
      pickup strength β f V * pickup strength β k V| ≤
      (1 / 4 : ℝ) ^ (j ^ 2) * pickup strength β f V * pickup strength β k V := by
  have hh := raw_product_bound (doubled l) A (hv z I R hR hI).1 hf hk hp hq hi ho ha hd hb he
  have heq : 8 * (1 / 2 : ℝ) ^ (2 * j ^ 2 + 3) = (1 / 4 : ℝ) ^ (j ^ 2) := by
    rw [pow_add,pow_mul]
    norm_num
    ring
  rw [heq] at hh
  exact hh

end Aperanton.LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D
