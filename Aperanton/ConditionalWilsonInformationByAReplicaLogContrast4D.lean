import Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D
import Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D

/-!
# A second moment for the interaction of two newly exposed links

Hold the old observations fixed and sample two copies from the conditional
law. Exchange the new values on the second side. The log ratio of the two
weights is the four-point mixed difference of the log of the pinned
partition function. Its square controls the information gained by the
two reveals. The average uses the original conditional law, including
all pin values.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Config)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (patch)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (haar_auto)
open Aperanton.ResolvingTheWilsonCutLawOneLinkOnEachSideAtATime4D

namespace Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D

set_option synthInstance.maxSize 512

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "G" => SU2Group
local notation "X" => Config S
local notation "E" => Finset (Link3D S)
local notation "Ω" => Config S × Config S
local notation "Ω₂" => (Config S × Config S) × (Config S × Config S)
local notation "μS" => sliceHaar3D G S
local notation "π₂" => Measure.prod μS μS
local notation "π₄" => Measure.prod π₂ π₂

def exchange (a b : E) (z : Ω₂) := (splice a b z.1 z.2,splice a b z.2 z.1)

omit [∀ i, NeZero (S i)] in
theorem exchange_cont (a b : E) : Continuous (exchange a b) :=
  (splice_joint a b).prodMk ((splice_joint a b).comp (continuous_snd.prodMk continuous_fst))

omit [∀ i, NeZero (S i)] in
theorem exchange_twice (a b : E) : Function.Involutive (exchange a b) := by
  intro z
  apply Prod.ext <;> apply Prod.ext <;> funext i
  · by_cases h : i ∈ a <;> simp [exchange,splice,patch,h]
  · by_cases h : i ∈ b <;> simp [exchange,splice,patch,h]
  · by_cases h : i ∈ a <;> simp [exchange,splice,patch,h]
  · by_cases h : i ∈ b <;> simp [exchange,splice,patch,h]

omit [∀ i, NeZero (S i)] in
theorem exchange_mul (a b : E) (z y : Ω₂) :
    exchange a b (z * y) = exchange a b z * exchange a b y := by
  apply Prod.ext <;> apply Prod.ext <;> funext i
  · by_cases h : i ∈ a <;> simp [exchange,splice,patch,h]
  · by_cases h : i ∈ b <;> simp [exchange,splice,patch,h]
  · by_cases h : i ∈ a <;> simp [exchange,splice,patch,h]
  · by_cases h : i ∈ b <;> simp [exchange,splice,patch,h]

theorem exchange_comm (a b : E) (z : Ω₂) :
    exchange univ b (exchange a b z) = exchange a b (exchange univ b z) := by
  apply Prod.ext <;> apply Prod.ext <;> funext i
  · simp [exchange,splice,patch]
  · by_cases h : i ∈ b <;> simp [exchange,splice,patch,h]
  · simp [exchange,splice,patch]
  · by_cases h : i ∈ b <;> simp [exchange,splice,patch,h]

theorem exchange_int (a b : E) {f : Ω₂ → ℝ} (hf : Continuous f) :
    ∫ z, f (exchange a b z) ∂π₄ = ∫ z, f z ∂π₄ := by
  let _ : (μS).IsMulLeftInvariant := by unfold sliceHaar3D; infer_instance
  let _ : (μS).IsMulRightInvariant := by unfold sliceHaar3D; infer_instance
  let _ : (π₂).IsMulLeftInvariant := inferInstance
  let _ : (π₂).IsMulRightInvariant := inferInstance
  exact haar_auto π₄ (exchange_cont a b) (exchange_twice a b) (exchange_mul a b) hf

variable {w : Config S × Config S → ℝ} (hw : Continuous w) (hp : ∀ p, 0 < w p)
  {a b c d : Finset (Link3D S)}

/-- Two copies conditionally independent over the exposed coordinates. -/
def joint (w : Ω → ℝ) (a b c d : E) (z : Ω₂) :=
  viewed c d w z.1 * viewed c d w (exchange a b z).1 / viewed a b w z.1

local notation "D" => joint w a b c d
local notation "K" => exchange a b
local notation "T" => exchange (univ : E) b
local notation "F" => viewed c d w
local notation "m" => viewed a b w
local notation "R" => ratio w a b c d

include hw hp in
theorem joint_cont (a b c d : E) : Continuous (joint w a b c d) :=
  (((viewed_cont hw c d).comp continuous_fst).mul
    ((viewed_cont hw c d).comp (continuous_fst.comp (exchange_cont a b)))).div
    ((viewed_cont hw a b).comp continuous_fst) fun p ↦ (viewed_pos hw hp _ _ p.1).ne'

include hw hp in
theorem joint_pos (a b c d : E) (z : Ω₂) : 0 < joint w a b c d z :=
  div_pos (mul_pos (viewed_pos hw hp _ _ _) (viewed_pos hw hp _ _ _))
    (viewed_pos hw hp _ _ _)

theorem joint_symm (w : Ω → ℝ) (a b c d : E) (z : Ω₂) :
    joint w a b c d (exchange a b z) = joint w a b c d z := by
  rw [joint,joint,exchange_twice a b,mul_comm]
  rw [show viewed a b w (exchange a b z).1 = viewed a b w z.1 from
    known w (Subset.rfl : a ⊆ a) (Subset.rfl : b ⊆ b) _ _]

include hw hp in
theorem marginal (ha : a ⊆ c) (hb : b ⊆ d) (p : Ω) :
    ∫ u, D (p,u) ∂π₂ = F p := by
  change (∫ u, F p * F (splice a b p u) / m p ∂π₂) = F p
  rw [integral_div,integral_const_mul]
  change F p * viewed a b F p / m p = F p
  rw [collapse hw,inter_eq_left.mpr ha,inter_eq_left.mpr hb]
  exact mul_div_cancel_right₀ _ (viewed_pos hw hp _ _ p).ne'

theorem across (a b : E) (z : Ω₂) :
    (exchange a b (exchange univ b z)).1 = splice a univ z.1 z.2 := by
  apply Prod.ext <;> funext i
  · simp [exchange,splice,patch]
  · by_cases h : i ∈ b <;> simp [exchange,splice,patch,h]

include hw hp in
theorem crossed (ha : a ⊆ c) (hb : b ⊆ d) (p : Ω) :
    ∫ u, D (T (p,u)) ∂π₂ = F p * (R p)⁻¹ := by
  let l := fun x : X ↦ F (patch a p.1 x,p.2)
  let r := fun y : X ↦ F (p.1,patch b p.2 y)
  have he (u : Ω) : splice a univ p u = (patch a p.1 u.1,p.2) := by
    apply Prod.ext
    · rfl
    · funext i
      simp [splice,patch]
  have hf (u : Ω) : splice univ b p u = (p.1,patch b p.2 u.2) := by
    apply Prod.ext
    · funext i
      simp [splice,patch]
    · rfl
  have hl : ∫ x, l x ∂μS = viewed a d w p := by
    have hh := congrFun (collapse hw a univ c d) p
    rw [inter_eq_left.mpr ha,univ_inter] at hh
    conv_rhs => rw [← hh]
    change _ = ∫ u, F (splice a univ p u) ∂π₂
    simp_rw [he]
    change _ = ∫ u, l u.1 ∂π₂
    rw [integral_fun_fst,probReal_univ,one_smul]
  have hr : ∫ y, r y ∂μS = viewed c b w p := by
    have hh := congrFun (collapse hw univ b c d) p
    rw [univ_inter,inter_eq_left.mpr hb] at hh
    conv_rhs => rw [← hh]
    change _ = ∫ u, F (splice univ b p u) ∂π₂
    simp_rw [hf]
    change _ = ∫ u, r u.2 ∂π₂
    rw [integral_fun_snd,probReal_univ,one_smul]
  have h (u : Ω) : D (T (p,u)) = l u.1 * r u.2 / m p := by
    rw [joint,across]
    change F (splice univ b p u) * F (splice a univ p u) / m (splice univ b p u) = _
    rw [known w (subset_univ a) (Subset.rfl : b ⊆ b),he,hf,mul_comm]
  simp_rw [h]
  rw [integral_div,integral_prod_mul l r,hl,hr,ratio,inv_div]
  have h₀ := (viewed_pos hw hp c d p).ne'
  field_simp

include hw hp in
theorem pair_test (ha : a ⊆ c) (hb : b ⊆ d) {f : Ω → ℝ}
    (hf : Continuous f) (hr : Knows c d f) :
    ∫ z, D z * f z.1 ∂π₄ = ∫ p, w p * f p ∂π₂ := by
  have hi : Integrable (fun z ↦ D z * f z.1) π₄ :=
    cInt ((joint_cont hw hp a b c d).mul (hf.comp continuous_fst))
  rw [integral_prod _ hi]
  simp only [integral_mul_const,marginal hw hp ha hb]
  exact view_test hw hf hr

include hw hp in
theorem crossed_test (ha : a ⊆ c) (hb : b ⊆ d) {f : Ω → ℝ} (hf : Continuous f) :
    ∫ z, D (T z) * f z.1 ∂π₄ = ∫ p, F p * (R p)⁻¹ * f p ∂π₂ := by
  have hi : Integrable (fun z ↦ D (T z) * f z.1) π₄ :=
    cInt (((joint_cont hw hp a b c d).comp (exchange_cont univ b)).mul (hf.comp continuous_fst))
  rw [integral_prod _ hi]
  simp only [integral_mul_const,crossed hw hp ha hb]

theorem ratio_knows (w : Ω → ℝ) (ha : a ⊆ c) (hb : b ⊆ d) :
    Knows c d (ratio w a b c d) := by
  intro p q
  dsimp only [ratio]
  rw [known w (Subset.rfl : c ⊆ c) (Subset.rfl : d ⊆ d),known w ha hb,
    known w (Subset.rfl : c ⊆ c) hb,known w ha (Subset.rfl : d ⊆ d)]

include hw hp in
theorem crossed_nonpos (ha : a ⊆ c) (hb : b ⊆ d) :
    ∫ z, D (T z) * Real.log (R z.1) ∂π₄ ≤ 0 := by
  have ht (p) := ratio_pos hw hp a b c d p
  have hr := ratio_cont hw hp a b c d
  have hv := hr.log (fun p ↦ (ht p).ne')
  have hu : Continuous (fun p ↦ (R p)⁻¹) := hr.inv₀ (fun p ↦ (ht p).ne')
  have hi : Integrable (fun p ↦ F p * (R p)⁻¹) π₂ := cInt ((viewed_cont hw c d).mul hu)
  have hn := cInt (μ := π₂) (viewed_cont hw c d)
  have hk : Knows c d (fun p ↦ (R p)⁻¹) := by
    intro p q
    exact congrArg Inv.inv (ratio_knows w ha hb p q)
  rw [crossed_test hw hp ha hb hv]
  calc
    _ ≤ ∫ p, F p - F p * (R p)⁻¹ ∂π₂ := by
      refine integral_mono (cInt (((viewed_cont hw c d).mul hu).mul hv)) (hn.sub' hi) ?_
      intro p
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (ht p))
        (mul_pos (viewed_pos hw hp c d p) (inv_pos.mpr (ht p))).le
      rwa [mul_sub,mul_assoc (F p) (R p)⁻¹ (R p),inv_mul_cancel₀ (ht p).ne',mul_one,mul_one] at hh
    _ = 0 := by
      rw [integral_sub hn hi,view_test hw hu hk,reciprocal hw hp ha hb,viewed_total hw,sub_self]


theorem tangent {x y : ℝ} (hy : 0 < y) (hle : y ≤ x) :
    2 * (x - y) ≤ (x + y) * (Real.log x - Real.log y) := by
  let f := fun u : ℝ ↦ (u + y) * (Real.log u - Real.log y) - 2 * (u - y)
  have hd (u : ℝ) (h : y ≤ u) : HasDerivAt f (Real.log u - Real.log y + y / u - 1) u := by
    have hu := hy.trans_le h
    have hi : HasDerivAt (fun z : ℝ ↦ z) 1 u := hasDerivAt_id' _
    refine (((hi.add_const y).mul ((Real.hasDerivAt_log hu.ne').sub_const (Real.log y))).sub
      ((hi.sub_const y).const_mul 2)).congr_deriv ?_
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici y)
      (fun u h ↦ (hd u h).continuousAt.continuousWithinAt)
      (fun u h ↦ (hd u (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
    intro u h
    have hu : y ≤ u := interior_subset h
    rw [(hd u hu).deriv]
    have hh := Real.log_le_sub_one_of_pos (div_pos hy (hy.trans_le hu))
    rw [Real.log_div hy.ne' (hy.trans_le hu).ne'] at hh
    linarith
  have hh := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle) hle
  simpa only [f,sub_self,mul_zero,sub_zero,sub_nonneg] using hh

theorem two_point {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * (x - y) * (Real.log x - Real.log y) ≤
      (x + y) * (Real.log x - Real.log y) ^ 2 := by
  rcases le_total y x with h|h
  · have hh := mul_le_mul_of_nonneg_right (tangent hy h)
      (sub_nonneg.mpr (Real.log_le_log hy h))
    linarith only [hh]
  · have hh := mul_le_mul_of_nonneg_right (tangent hx h)
      (sub_nonneg.mpr (Real.log_le_log hx h))
    linarith only [hh]

def contrast (w : Ω → ℝ) (a b c d : E) (z : Ω₂) :=
  Real.log (viewed c d w z.1) + Real.log (viewed c d w (exchange a b z).1) -
    (Real.log (viewed c d w (exchange univ b z).1) +
      Real.log (viewed c d w (exchange a b (exchange univ b z)).1))

local notation "Δ" => contrast w a b c d

def moment (w : Ω → ℝ) (a b c d : E) :=
  ∫ z, joint w a b c d z * contrast w a b c d z ^ 2 ∂π₄

include hw hp in
theorem contrast_eq (a b c d : E) (z : Ω₂) :
    contrast w a b c d z = Real.log (joint w a b c d z) -
      Real.log (joint w a b c d (exchange univ b z)) := by
  have h (p) := (viewed_pos hw hp c d p).ne'
  have h' (p) := (viewed_pos hw hp a b p).ne'
  have he : viewed a b w (exchange univ b z).1 = viewed a b w z.1 :=
    known w (subset_univ a) (Subset.rfl : b ⊆ b) _ _
  rw [contrast,joint,joint,he,Real.log_div (mul_ne_zero (h _) (h _)) (h' _),
    Real.log_div (mul_ne_zero (h _) (h _)) (h' _),
    Real.log_mul (h _) (h _),Real.log_mul (h _) (h _)]
  ring

include hw hp in
theorem contrast_cont (a b c d : E) : Continuous (contrast w a b c d) := by
  have hh := (joint_cont hw hp a b c d).log (fun p ↦ (joint_pos hw hp _ _ _ _ p).ne')
  simp_rw [show contrast w a b c d = _ from funext (contrast_eq hw hp a b c d)]
  exact hh.sub (hh.comp (exchange_cont univ b))

theorem antisymmetry (w : Ω → ℝ) (a b c d : E) (z : Ω₂) :
    contrast w a b c d (exchange univ b z) = -contrast w a b c d z := by
  rw [contrast,contrast,exchange_twice univ b,neg_sub]


include hw hp in
theorem contrast_score (a b c d : E) (z : Ω₂) :
    contrast w a b c d z =
      (Real.log (ratio w a b c d z.1) + Real.log (ratio w a b c d (exchange a b z).1)) -
      (Real.log (ratio w a b c d (exchange univ b z).1) +
        Real.log (ratio w a b c d (exchange a b (exchange univ b z)).1)) := by
  let k := exchange a b
  let t := exchange univ b
  have l (i j : E) (p) := (viewed_pos hw hp i j p).ne'
  have h (p : Ω) : Real.log (ratio w a b c d p) =
      Real.log (viewed c d w p) + Real.log (viewed a b w p) -
      (Real.log (viewed c b w p) + Real.log (viewed a d w p)) := by
    rw [ratio,Real.log_div (mul_ne_zero (l _ _ _) (l _ _ _))
      (mul_ne_zero (l _ _ _) (l _ _ _)),Real.log_mul (l _ _ _) (l _ _ _),
      Real.log_mul (l _ _ _) (l _ _ _)]
  have ht (i : E) (y : Ω₂) : viewed i b w (t y).1 = viewed i b w y.1 :=
    known w (subset_univ i) Subset.rfl _ _
  have hk (i : E) : viewed i b w (k (t z)).1 = viewed i b w (k z).1 := by
    rw [show k (t z) = t (k z) from (exchange_comm a b z).symm,ht]
  have hv (y : Ω₂) : viewed a d w (k (t y)).1 = viewed a d w y.1 := by
    change viewed a d w (exchange a b (exchange univ b y)).1 = _
    rw [across,known w (Subset.rfl : a ⊆ a) (subset_univ d)]
  have hu : viewed a d w (k z).1 = viewed a d w (t z).1 := by
    have hh := hv (t z)
    rw [show t (t z) = z from exchange_twice _ _ z] at hh
    exact hh
  simp only [h,contrast]
  rw [ht a z,hk a,ht c z,hk c,hv z,hu]
  ring

private theorem two_logs {g f : Ω₂ → ℝ} (hg : Continuous g) (hf : Continuous f)
    (hs : ∀ z, g (K z) = g z) :
    ∫ z, g z * (f z + f (K z)) ∂π₄ = 2 * ∫ z, g z * f z ∂π₄ := by
  have he := exchange_int a b (f := fun z ↦ g z * f z) (hg.mul hf)
  simp only [hs] at he
  simp_rw [mul_add]
  have hi : Integrable (fun z ↦ g z * f z) π₄ := cInt (hg.mul hf)
  have hj : Integrable (fun z ↦ g z * f (K z)) π₄ :=
    cInt (hg.mul (hf.comp (exchange_cont a b)))
  rw [integral_add hi hj,he,two_mul]

include hw hp in
theorem contrast_mean (ha : a ⊆ c) (hb : b ⊆ d) :
    2 * increase (score w) a b c d ≤ ∫ z, D z * Δ z ∂π₄ := by
  let f := fun p ↦ Real.log (R p)
  let g := fun z : Ω₂ ↦ f z.1
  let r := fun z ↦ g z + g (K z)
  have hf : Continuous f := (ratio_cont hw hp _ _ _ _).log
    (fun p ↦ (ratio_pos hw hp _ _ _ _ p).ne')
  have hg : Continuous g := hf.comp continuous_fst
  have hr : Continuous r := hg.add (hg.comp (exchange_cont a b))
  have hj := joint_cont hw hp a b c d
  have ht := exchange_cont (univ : E) b
  have hc : Continuous (fun z ↦ D (T z)) := hj.comp ht
  have he := exchange_int univ b (f := fun z ↦ D (T z) * r z) (hc.mul hr)
  have hx (z : Ω₂) : T (T z) = z := exchange_twice univ b z
  simp only [hx] at he
  have hs (z : Ω₂) : D (T (K z)) = D (T z) := by
    rw [exchange_comm,joint_symm]
  have hk : Knows c d f := by
    intro p q
    exact congrArg Real.log (ratio_knows w ha hb p q)
  have hh : ∫ z, D z * g z ∂π₄ = increase (score w) a b c d :=
    (pair_test hw hp ha hb hf hk).trans (log_increment hw hp a b c d).symm
  have hu : ∫ z, D (T z) * g z ∂π₄ ≤ 0 := by
    exact crossed_nonpos hw hp ha hb
  have hl (z : Ω₂) : D z * Δ z = D z * r z - D z * r (T z) := by
    rw [contrast_score hw hp,mul_sub]
  simp_rw [hl]
  have hi : Integrable (fun z ↦ D z * r z) π₄ := cInt (hj.mul hr)
  have hn : Integrable (fun z ↦ D z * r (T z)) π₄ := cInt (hj.mul (hr.comp ht))
  rw [integral_sub hi hn,he]
  unfold r
  rw [two_logs hj hg (joint_symm w a b c d),two_logs hc hg hs,hh]
  linarith only [hu]

include hw hp in
theorem moment_bound (ha : a ⊆ c) (hb : b ⊆ d) :
    4 * increase (score w) a b c d ≤ moment w a b c d := by
  let f := fun z : Ω₂ ↦ 2 * (D z * Δ z) - D z * Δ z ^ 2
  have hd := joint_cont hw hp a b c d
  have hc := contrast_cont hw hp a b c d
  have hf : Continuous f :=
    (continuous_const.mul (hd.mul hc)).sub (hd.mul (hc.pow 2))
  have hn : ∫ z, f z + f (T z) ∂π₄ ≤ 0 := by
    refine integral_nonpos fun z ↦ ?_
    change f z + f (T z) ≤ (0 : ℝ)
    dsimp only [f]
    rw [antisymmetry]
    have h := two_point (joint_pos hw hp a b c d z) (joint_pos hw hp a b c d (T z))
    rw [← contrast_eq hw hp] at h
    linarith only [h]
  have hi : Integrable (fun z ↦ f (T z)) π₄ := cInt (hf.comp (exchange_cont univ b))
  rw [integral_add (cInt hf) hi,exchange_int univ b hf] at hn
  have he : (∫ z, f z ∂π₄) = 2 * (∫ z, D z * Δ z ∂π₄) - moment w a b c d := by
    unfold f moment
    have h₀ : Integrable (fun z ↦ D z * Δ z) π₄ := cInt (hd.mul hc)
    have h₁ : Integrable (fun z ↦ D z * Δ z ^ 2) π₄ := cInt (hd.mul (hc.pow 2))
    rw [integral_sub (h₀.const_mul 2) h₁,integral_const_mul]
  rw [he] at hn
  linarith only [contrast_mean hw hp ha hb,hn]

theorem sum_const {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Finset I → Finset I → Finset I → ℝ) (u : ℝ) :
    crossSum (fun a b c d ↦ u * f a b c d) = u * crossSum f := by
  unfold crossSum
  rw [Finset.mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_left_comm u]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [mul_left_comm u]
  congr 1
  rw [Finset.mul_sum]

include hw hp in
theorem information_le_moment :
    4 * information w ≤ crossSum (moment w) := by
  rw [information_eq,← sum_const]
  exact crossSum_mono fun _ _ _ _ ha hb ↦ moment_bound hw hp ha hb

section Wilson

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (lowTrace)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)
open Aperanton.OneIntegratedWilsonCutComparisonControlsTheRetainedTrace4D
  (WilsonCut low_of_cut wall1_of_cut)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

def squareSum (M j : ℕ) [NeZero M] (t : ℝ) :=
  let l := 2 ^ j * M
  let s := space l
  let B := wilsonSlab su2GaugeCarrier t s (l / 64 - 1)
  crossSum (moment (density B)) / mass (sliceHaar3D G s) B

theorem cut_of_squares (M j : ℕ) [NeZero M] {t : ℝ} (h : squareSum M j t ≤ 1 / 256) :
    WilsonCut M j t := by
  let l := 2 ^ j * M
  let s := space l
  let m' := l / 64 - 1
  let μ := sliceHaar3D G s
  let B := wilsonSlab su2GaugeCarrier t s m'
  have hu := wilsonLayer_continuous su2GaugeCarrier t s
  have hv : Continuous (Function.uncurry B) := continuous_slab μ hu m'
  have hp' : ∀ x y, 0 < B x y := slab_pos μ hu (wilsonLayer_pos su2GaugeCarrier t s) m'
  refine cut_of_information hv hp' (slab_symm μ hu (wilsonLayer_symm su2GaugeCarrier t s) m') ?_
  have hh : crossSum (moment (density B)) ≤ 1 / 256 * mass μ B :=
    (div_le_iff₀ (mass_pos μ hv hp')).mp h
  have hi := information_le_moment (density_cont hv) (density_pos hp')
  linarith only [hi,hh]

theorem low_of_squares (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, squareSum M j t ≤ 1 / 256 →
      lowTrace M j t ≤ 1 + 1 / 94 := by
  filter_upwards [low_of_cut M] with j hj t ht h
  exact hj t ht (cut_of_squares M j h)

theorem wall1_of_squares (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, squareSum M j t ≤ 1 / 256) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_cut M
  filter_upwards [h] with j hj
  obtain ⟨t,hβ,he⟩ := hj
  exact ⟨t,hβ,cut_of_squares M j he⟩

end Wilson

end Aperanton.ConditionalWilsonInformationByAReplicaLogContrast4D
