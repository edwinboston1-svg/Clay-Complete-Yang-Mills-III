import Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D

/-!
# Relative covariance tests give pointwise estimates on exposed pins

Use a nonnegative continuous bump in each set of observed coordinates.
The product tests determine both sides of the comparison at every
value of the pins. The argument needs no minimum probability for the
chosen values. Dividing two such estimates bounds the information
gained by exposing another patch, even with earlier observations
on the same side.
-/

noncomputable section

open MeasureTheory Filter Topology Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (patch)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
open Aperanton.RetainingWilsonCutInformationAfterDiscardingAnExceptionalSet4D (total total_pos)

namespace Aperanton.RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "G" => SU2Group
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS

variable {s a b c d : Finset (Link3D S)}
  {f g w : Config S × Config S → ℝ} {ε : ℝ}

def sees (a b : E) (f : Ω → ℝ) : Prop :=
  Continuous f ∧ (∀ p, 0 ≤ f p) ∧ Knows a b f

def tests (w : Ω → ℝ) (s a b : E) (ε : ℝ) : Prop :=
  ∀ f g, sees s ∅ f → sees a b g →
    |total w * (∫ p, w p * (f p * g p) ∂π₂) -
      (∫ p, w p * f p ∂π₂) * (∫ p, w p * g p ∂π₂)| ≤
      ε * ((∫ p, w p * f p ∂π₂) * (∫ p, w p * g p ∂π₂))

omit [∀ i, NeZero (S i)] in
theorem knows_mono (hf : Knows a b f) (ha : a ⊆ c) (hb : b ⊆ d) : Knows c d f := by
  intro p q
  have he : splice a b (splice c d p q) p = p := by
    apply Prod.ext <;> funext i
    · by_cases h : i ∈ a
      · simp [splice,patch,h,ha h]
      · simp [splice,patch,h]
    · by_cases h : i ∈ b
      · simp [splice,patch,h,hb h]
      · simp [splice,patch,h]
  rw [← hf (splice c d p q) p,he]

omit [∀ i, NeZero (S i)] in
theorem sees_mul (hf : sees s ∅ f) (hg : sees a b g) : sees (s ∪ a) b (fun p ↦ f p * g p) :=
  ⟨hf.1.mul hg.1, fun p ↦ mul_nonneg (hf.2.1 p) (hg.2.1 p), fun p q ↦
    congrArg₂ (· * ·) (knows_mono hf.2.2 subset_union_left (empty_subset b) p q)
      (knows_mono hg.2.2 subset_union_right (Subset.rfl : b ⊆ b) p q)⟩

theorem bump (a b : E) (p : Ω) {U : Set Ω} (hu : U ∈ 𝓝 p) :
    ∃ f, sees a b f ∧ f p = 1 ∧ ∀ q, f q ≠ 0 → splice a b q p ∈ U := by
  obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp hu
  have hd : Disjoint Vᶜ ({p} : Set Ω) :=
    Set.disjoint_singleton_right.mpr fun h ↦ h hp
  obtain ⟨u,hu₀,hu₁,hub⟩ :=
    exists_continuous_zero_one_of_isClosed ho.isClosed_compl isClosed_singleton hd
  refine ⟨fun q ↦ u (splice a b q p),
    ⟨u.continuous.comp ((splice_joint a b).comp (continuous_id.prodMk continuous_const)),
    fun q ↦ (hub _).1,?_⟩,?_,?_⟩
  · intro q r
    have he : splice a b (splice a b q r) p = splice a b q p := by
      apply Prod.ext <;> funext i
      · by_cases h : i ∈ a <;> simp [splice,patch,h]
      · by_cases h : i ∈ b <;> simp [splice,patch,h]
    exact congrArg u he
  · have he : splice a b p p = p := by
      apply Prod.ext <;> funext i <;> simp [splice,patch]
    dsimp only
    rw [he]
    exact hu₁ (Set.mem_singleton p)
  · intro q hq
    exact hv (Classical.byContradiction fun h ↦ hq (hu₀ h))

theorem detect {r : Ω → ℝ} (hr : Continuous r) (hk : Knows (s ∪ a) b r)
    (ht : ∀ f g, sees s ∅ f → sees a b g →
      (∫ p, r p * (f p * g p) ∂π₂) ≤ 0) (p : Ω) : r p ≤ 0 := by
  by_contra! hp
  let move := fun x : Ω × Ω ↦ splice s ∅ x.1 x.2
  have hc : Continuous (fun x ↦ r (move x)) := hr.comp (splice_joint s ∅)
  have he : move (p,p) = p := by
    apply Prod.ext <;> funext i <;> simp [move,splice,patch]
  have ho : {x | 0 < r (move x)} ∈ 𝓝 (p,p) :=
    (isOpen_lt continuous_const hc).mem_nhds (by simpa only [Set.mem_ofPred_eq,he] using hp)
  obtain ⟨U,hu,V,hv,hsub⟩ := mem_nhds_prod_iff.mp ho
  obtain ⟨f,hf,hfp,hf'⟩ := bump s ∅ p hu
  obtain ⟨g,hg,hgp,hg'⟩ := bump a b p hv
  let _ : (π₂).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  have hct : Continuous (fun q ↦ r q * (f q * g q)) := hr.mul (hf.1.mul hg.1)
  have hn (q) : 0 ≤ r q * (f q * g q) := by
    by_cases hf₀ : f q = 0
    · simp [hf₀]
    by_cases hg₀ : g q = 0
    · simp [hg₀]
    have hi : 0 < r (move (splice s ∅ q p,splice a b q p)) :=
      hsub ⟨hf' q hf₀,hg' q hg₀⟩
    have heq : move (splice s ∅ q p,splice a b q p) = splice (s ∪ a) b q p := by
      apply Prod.ext <;> funext i
      · by_cases h : i ∈ s <;> by_cases k : i ∈ a <;> simp [move,splice,patch,h,k]
      · simp [move,splice,patch]
    rw [heq,hk q p] at hi
    exact mul_nonneg hi.le (mul_nonneg (hf.2.1 _) (hg.2.1 _))
  have hne : r p * (f p * g p) ≠ 0 := by rw [hfp,hgp,one_mul,mul_one]; exact hp.ne'
  exact (ht f g hf hg).not_gt (integral_pos_of_integrable_nonneg_nonzero hct
    (cInt hct) hn hne)

theorem project_known (hk : Knows a b f) : viewed a b f = f := by
  funext p
  simp only [viewed,hk p,integral_const,probReal_univ,one_smul]

theorem factor (hd : Disjoint s a) (hf : sees s ∅ f) (hg : sees a b g) :
    ∫ p, f p * g p ∂π₂ = (∫ p, f p ∂π₂) * ∫ p, g p ∂π₂ := by
  have he : viewed a b f = fun _ ↦ ∫ p, f p ∂π₂ := by
    have h := collapse hf.1 a b s ∅
    rw [project_known hf.2.2,disjoint_iff_inter_eq_empty.mp hd.symm,inter_empty] at h
    exact h.trans (funext (viewed_empty f))
  rw [← view_test hf.1 hg.1 hg.2.2,he,integral_const_mul]

variable (hw : Continuous w) (hp : ∀ p, 0 < w p)

def productLaw (w : Ω → ℝ) (s a b : E) (p : Ω) :=
  viewed s ∅ w p * viewed a b w p

def scaled (w : Ω → ℝ) (s a b : E) (p : Ω) :=
  total w * viewed (s ∪ a) b w p

include hw in
theorem scaled_mean (hf : sees s ∅ f) (hg : sees a b g) :
    ∫ p, scaled w s a b p * (f p * g p) ∂π₂ =
      total w * ∫ p, w p * (f p * g p) ∂π₂ := by
  simp only [scaled,mul_assoc,integral_const_mul]
  rw [view_test hw (sees_mul hf hg).1 (sees_mul hf hg).2.2]

include hw hp in
theorem product_mean (hd : Disjoint s a) (hf : sees s ∅ f) (hg : sees a b g) :
    ∫ p, productLaw w s a b p * (f p * g p) ∂π₂ =
      (∫ p, w p * f p ∂π₂) * (∫ p, w p * g p ∂π₂) := by
  have hi (c d : E) (u : Ω → ℝ) (hu : sees c d u) (v : Ω → ℝ)
      (hv : Continuous v) (hn : ∀ p, 0 ≤ v p) :
      sees c d (fun p ↦ viewed c d v p * u p) := by
    refine ⟨(viewed_cont hv c d).mul hu.1,fun p ↦
      mul_nonneg (integral_nonneg fun _ ↦ hn _) (hu.2.1 p),?_⟩
    intro p q
    exact congrArg₂ (· * ·) (known v (Subset.rfl : c ⊆ c) (Subset.rfl : d ⊆ d) p q)
      (hu.2.2 p q)
  have h := factor hd (hi s ∅ f hf w hw (fun p ↦ (hp p).le))
    (hi a b g hg w hw (fun p ↦ (hp p).le))
  rw [view_test hw hf.1 hf.2.2,view_test hw hg.1 hg.2.2] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [productLaw]
  ring

include hw hp in
theorem at_pins (hd : Disjoint s a) (ht : tests w s a b ε) (p : Ω) :
    |scaled w s a b p - productLaw w s a b p| ≤ ε * productLaw w s a b p := by
  have hA : Continuous (scaled w s a b) := continuous_const.mul (viewed_cont hw _ _)
  have hB : Continuous (productLaw w s a b) := (viewed_cont hw _ _).mul (viewed_cont hw _ _)
  have kA : Knows (s ∪ a) b (scaled w s a b) :=
    fun x y ↦ congrArg (total w * ·) (known w (Subset.rfl : s ∪ a ⊆ s ∪ a)
      (Subset.rfl : b ⊆ b) x y)
  have kB : Knows (s ∪ a) b (productLaw w s a b) :=
    fun x y ↦ congrArg₂ (· * ·) (known w subset_union_left (empty_subset b) x y)
      (known w subset_union_right (Subset.rfl : b ⊆ b) x y)
  have he (u : ℝ) (hu : u = 1 ∨ u = -1) :
      u * (scaled w s a b p - productLaw w s a b p) - ε * productLaw w s a b p ≤ 0 := by
    apply detect (s := s) (a := a) (b := b)
      (r := fun x ↦ u * (scaled w s a b x - productLaw w s a b x) -
      ε * productLaw w s a b x)
    · exact (continuous_const.mul (hA.sub hB)).sub (continuous_const.mul hB)
    · intro x y
      dsimp only
      rw [kA x y,kB x y]
    intro f g hf hg
    have hf' := (sees_mul hf hg).1
    have hi : Integrable (fun x ↦ scaled w s a b x * (f x * g x)) π₂ := cInt (hA.mul hf')
    have hj : Integrable (fun x ↦ productLaw w s a b x * (f x * g x)) π₂ := cInt (hB.mul hf')
    simp only [sub_mul,mul_assoc]
    rw [integral_sub ((hi.sub' hj).const_mul u) (hj.const_mul ε),
      integral_const_mul,integral_const_mul,integral_sub hi hj,scaled_mean hw hf hg,
      product_mean hw hp hd hf hg]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ht f g hf hg)
    rcases hu with rfl|rfl <;> linarith only [h₁,h₂]
  rw [abs_le]
  constructor <;> linarith only [he 1 (.inl rfl),he (-1) (.inr rfl)]

theorem tests.restrict (ht : tests w s a b ε) (ha : c ⊆ a) (hb : d ⊆ b) :
    tests w s c d ε :=
  fun f g hf hg ↦ ht f g hf ⟨hg.1,hg.2.1,knows_mono hg.2.2 ha hb⟩

private theorem scalar_ratio {v z x r y t : ℝ} (hz : 0 < z) (hx : 0 < x)
    (hr : 0 < r) (hy : 0 < y) (ht : 0 < t) (hε : 0 ≤ ε) (he : ε ≤ 1 / 2)
    (hp : |z * v - x * y| ≤ ε * (x * y))
    (hq : |z * r - x * t| ≤ ε * (x * t)) :
    v * t / (r * y) ≤ 1 + 4 * ε := by
  have h₁ : z * v ≤ (1 + ε) * (x * y) := by linarith only [(abs_le.mp hp).2]
  have h₂ : (1 - ε) * (x * t) ≤ z * r := by linarith only [(abs_le.mp hq).1]
  have h₃ : 1 + ε ≤ (1 + 4 * ε) * (1 - ε) := by nlinarith only [hε,he]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hz
  calc
    _ = z * v * t := by ring
    _ ≤ (1 + ε) * (x * y) * t := mul_le_mul_of_nonneg_right h₁ ht.le
    _ ≤ (1 + 4 * ε) * (1 - ε) * (x * y) * t := by gcongr
    _ = (1 + 4 * ε) * ((1 - ε) * (x * t)) * y := by ring
    _ ≤ (1 + 4 * ε) * (z * r) * y := by gcongr
    _ = _ := by ring

include hw hp in
theorem ratio_le (hd : Disjoint s a) (ht : tests w s a b ε) (hε : 0 ≤ ε) (he : ε ≤ 1 / 2)
    (p : Ω) : ratio w a ∅ (s ∪ a) b p ≤ 1 + 4 * ε :=
  scalar_ratio (total_pos hw hp) (viewed_pos hw hp s ∅ p)
    (viewed_pos hw hp (s ∪ a) ∅ p) (viewed_pos hw hp a b p) (viewed_pos hw hp a ∅ p)
    hε he (at_pins hw hp hd ht p)
    (at_pins hw hp hd (ht.restrict (Subset.rfl : a ⊆ a) (empty_subset b)) p)

def learned (w : Ω → ℝ) (a b : E) := increase (score w) ∅ ∅ a b

include hw hp in
theorem learn_more (hd : Disjoint s a) (ht : tests w s a b ε) (hε : 0 ≤ ε) (he : ε ≤ 1 / 2) :
    learned w (s ∪ a) b ≤ learned w a b + 4 * ε * total w := by
  have h₁ : learned w (s ∪ a) b - learned w a b = increase (score w) a ∅ (s ∪ a) b := by
    unfold learned increase
    ring
  have h₂ := (ratio_cont hw hp a ∅ (s ∪ a) b).log fun p ↦ (ratio_pos hw hp _ _ _ _ p).ne'
  suffices increase (score w) a ∅ (s ∪ a) b ≤ 4 * ε * total w by linarith only [h₁,this]
  rw [log_increment hw hp,total,mul_comm (4 * ε),← integral_mul_const]
  refine integral_mono (cInt (hw.mul h₂)) ((cInt hw).mul_const _) fun p ↦
    mul_le_mul_of_nonneg_left ?_ (hp p).le
  exact (Real.log_le_sub_one_of_pos (ratio_pos hw hp _ _ _ _ _)).trans (by
    linarith only [ratio_le hw hp hd ht hε he p])

/-- The order of the patches matters. At each step the observations
include the entire history of patches already taken. -/
def separated (w : Ω → ℝ) (b : E) (ε : ℝ) : List E → Prop
  | [] => True
  | t :: ts => Disjoint t (ts.foldr (· ∪ ·) ∅) ∧
      tests w t (ts.foldr (· ∪ ·) ∅) b ε ∧ separated w b ε ts

include hw hp in
theorem learn_list (l : List E) (ht : separated w b ε l) (hε : 0 ≤ ε) (he : ε ≤ 1 / 2) :
    learned w (l.foldr (· ∪ ·) ∅) b ≤ l.length * (4 * ε * total w) := by
  induction l with
  | nil => simp [learned,increase]
  | cons t ts ih =>
    obtain ⟨hd,hm,hk⟩ := ht
    simp only [List.foldr_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [learn_more hw hp hd hm hε he,ih hk]

end Aperanton.RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D
