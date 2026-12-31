import Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D

/-!
# The positive wave of an exact Wilson layer

A positive continuous kernel on a compact slice has comparable rows.
For the iterates from 1 the interval of successive ratios shrinks at
a geometric rate. Normalizing at a point gives a uniform Cauchy sequence.
This construction uses the actual exponential kernel before any slab,
period or excitation test is selected. The comparison constant can
deteriorate with the whole spatial volume.
-/

noncomputable section

open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D

namespace Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {w : X → X → ℝ}

omit [SecondCountableTopology X] in
private theorem compare_rows (hw : Continuous (Function.uncurry w))
    {d : ℝ} (hd : ∀ x z y, d * w z y ≤ w x y)
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (x z : X) :
    d * evolve μ w f z ≤ evolve μ w f x := by
  have hi (a : X) : Integrable (fun y ↦ w a y * f y) μ :=
    integrable_of_continuous_compact μ
      ((hw.comp (continuous_const.prodMk continuous_id)).mul hf)
  rw [evolve, evolve, ← integral_const_mul]
  refine integral_mono ((hi z).const_mul _) (hi x) fun y ↦ ?_
  change d * (w z y * f y) ≤ w x y * f y
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd x z y) (hf₀ y)

omit [SecondCountableTopology X] in
private theorem evolve_diff (hw : Continuous (Function.uncurry w))
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (a : ℝ) (x : X) :
    evolve μ w (fun y ↦ f y - a * g y) x = evolve μ w f x - a * evolve μ w g x := by
  have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  unfold evolve
  erw [← integral_const_mul, ← integral_sub (integrable_of_continuous_compact μ (hx.mul hf))
    ((integrable_of_continuous_compact μ (hx.mul hg)).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)

omit [SecondCountableTopology X] in
private theorem squeeze_ratio (hw : Continuous (Function.uncurry w))
    (hp : ∀ x y, 0 < w x y) {d : ℝ} (hd : 0 < d) (hrow : ∀ x z y, d * w z y ≤ w x y)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg₀ : ∀ x, 0 < g x) (hg' : ∀ x, 0 < evolve μ w g x)
    {a : ℝ} (ha : ∀ x, a ≤ f x / g x) (o x : X) :
    a + d ^ 2 * (evolve μ w f o / evolve μ w g o - a) ≤
      evolve μ w f x / evolve μ w g x := by
  have hr (y) : 0 ≤ f y - a * g y := sub_nonneg.mpr ((le_div_iff₀ (hg₀ y)).mp (ha y))
  have h := compare_rows μ hw hrow (hf.sub (continuous_const.mul hg)) hr x o
  change d * evolve μ w (fun y ↦ f y - a * g y) o ≤ evolve μ w (fun y ↦ f y - a * g y) x at h
  rw [evolve_diff μ hw hf hg, evolve_diff μ hw hf hg] at h
  have hj := compare_rows μ hw hrow hg (fun y ↦ (hg₀ y).le) o x
  have hn : 0 ≤ evolve μ w f o - a * evolve μ w g o := by
    rw [← evolve_diff μ hw hf hg]
    exact integral_nonneg fun y ↦ mul_nonneg (hp o y).le (hr y)
  rw [le_div_iff₀ (hg' x)]
  apply (mul_le_mul_iff_left₀ (hg' o)).mp
  have hu := mul_le_mul_of_nonneg_right h (hg' o).le
  have hv := mul_le_mul_of_nonneg_left hj (mul_nonneg hd.le hn)
  have he := div_mul_cancel₀ (evolve μ w f o) (hg' o).ne'
  linarith only [hu, hv, congrArg (fun r ↦ d ^ 2 * evolve μ w g x * r) he]

omit [SecondCountableTopology X] in
/-- The endpoints of an interval enclosing the pointwise quotient can
both be moved toward the same number. The numerator may have either sign. -/
theorem narrower (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    {d : ℝ} (hd : 0 < d) (hrow : ∀ x z y, d * w z y ≤ w x y)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    {a b : ℝ} (h : ∀ x, a ≤ f x / g x ∧ f x / g x ≤ b) (o : X) :
    ∃ u v : ℝ, v - u = (1 - d ^ 2) * (b - a) ∧
      ∀ x, u ≤ evolve μ w f x / evolve μ w g x ∧ evolve μ w f x / evolve μ w g x ≤ v := by
  have hg' := evolve_pos μ hw hp hg hg₀
  let r := evolve μ w f o / evolve μ w g o
  refine ⟨a + d ^ 2 * (r - a), b + d ^ 2 * (r - b), by ring, fun x ↦ ⟨?_, ?_⟩⟩
  · exact squeeze_ratio μ hw hp hd hrow hf hg hg₀ hg' (fun y ↦ (h y).1) o x
  · have hu (y) : -b ≤ -f y / g y := by rw [neg_div]; exact neg_le_neg (h y).2
    have hn := squeeze_ratio μ hw hp hd hrow hf.neg hg hg₀ hg' hu o x
    have he (z : X) : evolve μ w (fun y ↦ -f y) z = -evolve μ w f z := by
      simp only [evolve, mul_neg, integral_neg]
    change -b + d ^ 2 * (evolve μ w (fun y ↦ -f y) o / evolve μ w g o - -b) ≤
      evolve μ w (fun y ↦ -f y) x / evolve μ w g x at hn
    rw [he, he, neg_div, neg_div] at hn
    unfold r
    linarith only [hn]

private theorem ratios (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    {d : ℝ} (hd : 0 < d) (hrow : ∀ x z y, d * w z y ≤ w x y)
    {f g : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x)
    (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    {a b : ℝ} (h : ∀ x, a ≤ f x / g x ∧ f x / g x ≤ b) (o : X) (n : ℕ) :
    ∃ u v : ℝ, v - u = (b - a) * (1 - d ^ 2) ^ n ∧
      ∀ x, u ≤ (evolve μ w)^[n] f x / (evolve μ w)^[n] g x ∧
        (evolve μ w)^[n] f x / (evolve μ w)^[n] g x ≤ v := by
  induction n with
  | zero => exact ⟨a, b, by ring, h⟩
  | succ n ih =>
    obtain ⟨l, r, he, hr⟩ := ih
    obtain ⟨hc, hg'⟩ := orbit_pos μ hw hp hg hg₀ n
    obtain ⟨u, v, hv, hu⟩ := narrower μ hw hp hd hrow
      (orbit_pos μ hw hp hf hf₀ n).1 hc hg' hr o
    refine ⟨u, v, by rw [hv, he, pow_succ]; ring, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hu

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem bounds_of_kernel (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (o : X) : ∃ a b d : ℝ, 0 < a ∧ a ≤ b ∧ 0 < d ∧ d ≤ 1 ∧
      (∀ x y, a ≤ w x y ∧ w x y ≤ b) ∧ (∀ x z y, d * w z y ≤ w x y) := by
  have h : (Set.univ : Set (X × X)).Nonempty := ⟨(o, o), Set.mem_univ _⟩
  obtain ⟨p, _, h₁⟩ := isCompact_univ.exists_isMinOn h hw.continuousOn
  obtain ⟨q, _, h₂⟩ := isCompact_univ.exists_isMaxOn h hw.continuousOn
  have ha := hp p.1 p.2
  have hb := hp q.1 q.2
  have hab : w p.1 p.2 ≤ w q.1 q.2 := h₁ (Set.mem_univ q)
  refine ⟨_, _, _, ha, hab, div_pos ha hb, (div_le_one hb).mpr hab,
    fun x y ↦ ⟨h₁ (Set.mem_univ (x,y)), h₂ (Set.mem_univ (x,y))⟩, fun x z y ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (show w z y ≤ w q.1 q.2 from h₂ (Set.mem_univ (z,y)))
    (div_pos ha hb).le).trans ((div_mul_cancel₀ _ hb.ne').le.trans (h₁ (Set.mem_univ (x,y))))

/-- Construction in the supremum norm. The lower bound holds everywhere,
including at points of reference measure zero. -/
theorem positive_wave (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    ∃ l : ℝ, ∃ v : X → ℝ, 0 < l ∧ Continuous v ∧ (∀ x, 0 < v x) ∧
      ∀ x, evolve μ w v x = l * v x := by
  obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a,b,d,ha,hab,hd,hd₁,hbd,hrow⟩ := bounds_of_kernel hw hp o
  let T := evolve μ w
  let g : X → ℝ := fun _ ↦ 1
  let U := fun n : ℕ ↦ T^[n] g
  have hc (n) : Continuous (U n) ∧ ∀ x, 0 < U n x :=
    orbit_pos μ hw hp (f := g) continuous_const (fun _ ↦ one_pos) n
  have step (n) : U (n + 1) = T (U n) := Function.iterate_succ_apply' T n g
  have h₀ (x) : a ≤ T g x / g x ∧ T g x / g x ≤ b := by
    have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
    have hi := integrable_of_continuous_compact μ hx
    have h₁ := integral_mono (integrable_const (μ := μ) a) hi (fun y ↦ (hbd x y).1)
    have h₂ := integral_mono hi (integrable_const (μ := μ) b) (fun y ↦ (hbd x y).2)
    simpa [T, evolve, g] using And.intro h₁ h₂
  have comp (n) (x z) : d * U n z ≤ U n x := by
    cases n with
    | zero => simpa [U, g] using hd₁
    | succ n =>
      rw [step]
      exact compare_rows μ hw hrow (hc n).1 (fun y ↦ ((hc n).2 y).le) x z
  let V (n : ℕ) : C(X, ℝ) :=
    ⟨fun x ↦ U n x / U n o, (hc n).1.div_const _⟩
  have hv (n) (x) : d ≤ V n x ∧ V n x ≤ 1 / d := by
    change d ≤ U n x / U n o ∧ U n x / U n o ≤ 1 / d
    refine ⟨(le_div_iff₀ ((hc n).2 o)).mpr (comp n x o), ?_⟩
    rw [div_le_div_iff₀ ((hc n).2 o) hd, one_mul, mul_comm]
    exact comp n o x
  let q := 1 - d ^ 2
  have hq : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ hd.le hd₁)
  have hq' : q < 1 := sub_lt_self _ (pow_pos hd 2)
  let r (n : ℕ) (x : X) := U (n+1) x / U n x
  have hr (n : ℕ) (x : X) : a ≤ r n x := by
    induction n generalizing x with
    | zero => exact (h₀ x).1
    | succ n ih =>
      have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
      unfold r
      rw [step (n+1), le_div_iff₀ ((hc (n+1)).2 x)]
      have he := step n
      change a * U (n+1) x ≤ evolve μ w (U (n+1)) x
      calc
        _ = ∫ y, a * (w x y * U n y) ∂μ := by rw [he, integral_const_mul]; rfl
        _ ≤ _ := by
          refine integral_mono ((integrable_of_continuous_compact μ
            (hx.mul (hc n).1)).const_mul a)
            (integrable_of_continuous_compact μ (hx.mul (hc (n+1)).1)) fun y ↦ ?_
          change a * (w x y * U n y) ≤ w x y * U (n+1) y
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ((hc n).2 y)).mp (ih y)) (hp x y).le
  have jump (n : ℕ) : dist (V n) (V (n+1)) ≤ ((b-a) * (1/d) / a) * q ^ n := by
    have hba := sub_nonneg.mpr hab
    refine (ContinuousMap.dist_le (by positivity)).mpr fun x ↦ ?_
    obtain ⟨u,v,he,h⟩ := ratios μ hw hp hd hrow (f := T g) (g := g)
      (hc 1).1 (hc 1).2 continuous_const (fun _ ↦ one_pos) h₀ o n
    have hh (y) : u ≤ r n y ∧ r n y ≤ v := h y
    have hi : |r n o - r n x| ≤ (b-a) * q ^ n := by
      change |r n o - r n x| ≤ (b-a) * (1 - d ^ 2) ^ n
      rw [← he]
      exact abs_sub_le_iff.mpr ⟨sub_le_sub (hh o).2 (hh x).1, sub_le_sub (hh x).2 (hh o).1⟩
    have hro := ha.trans_le (hr n o)
    have hj : (V n x - V (n+1) x) * r n o = (r n o - r n x) * V n x := by
      have hn := (hc n).2 o
      have hn' := (hc (n+1)).2 o
      have hx := (hc n).2 x
      change (U n x / U n o - U (n+1) x / U (n+1) o) * r n o =
        (r n o - r n x) * (U n x / U n o)
      unfold r
      field_simp
    rw [Real.dist_eq]
    apply (mul_le_mul_iff_left₀ ha).mp
    calc
      _ ≤ |V n x - V (n+1) x| * r n o :=
        mul_le_mul_of_nonneg_left (hr n o) (abs_nonneg _)
      _ = |r n o - r n x| * V n x := by
        have hk := congrArg abs hj
        rwa [abs_mul, abs_mul, abs_of_pos hro, abs_of_pos (hd.trans_le (hv n x).1)] at hk
      _ ≤ ((b-a) * q ^ n) * (1/d) :=
        mul_le_mul hi (hv n x).2 (hd.le.trans (hv n x).1) (by positivity)
      _ = _ := by field_simp
  obtain ⟨v,hvlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq' jump)
  have limV (x : X) : Tendsto (fun n ↦ V n x) atTop (𝓝 (v x)) :=
    (continuous_eval_const x).continuousAt.tendsto.comp hvlim
  have hv₀ (x) : 0 < v x := hd.trans_le (ge_of_tendsto (limV x)
    (Eventually.of_forall fun n ↦ (hv n x).1))
  have limT (x : X) : Tendsto (fun n ↦ T (V n) x) atTop (𝓝 (T v x)) := by
    have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
    change Tendsto (fun n ↦ ∫ y, w x y * V n y ∂μ) atTop (𝓝 (∫ y, w x y * v y ∂μ))
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ b * (1/d))
      (fun n ↦ (hx.mul (V n).continuous).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ (limV y).const_mul _)
    rw [Real.norm_of_nonneg (mul_nonneg (hp x y).le (hd.le.trans (hv n y).1))]
    exact mul_le_mul (hbd x y).2 (hv n y).2 (hd.le.trans (hv n y).1) (ha.le.trans hab)
  refine ⟨T v o, v, evolve_pos μ hw hp v.continuous hv₀ o, v.continuous, hv₀, fun x ↦ ?_⟩
  have he (n : ℕ) (y : X) : T (V n) y = U (n+1) y / U n o := by
    rw [step]
    change (∫ z, w y z * (U n z / U n o) ∂μ) = (∫ z, w y z * U n z ∂μ) / U n o
    simp_rw [← mul_div_assoc, integral_div]
  apply tendsto_nhds_unique (limT x)
  refine ((limT o).mul ((limV x).comp (tendsto_add_atTop_nat 1))).congr'
    (Eventually.of_forall fun n ↦ ?_)
  change T (V n) o * V (n+1) x = T (V n) x
  rw [he, he]
  change U (n+1) o / U n o * (U (n+1) x / U (n+1) o) = U (n+1) x / U n o
  have h₁ := (hc (n+1)).2 o
  have h₂ := (hc n).2 o
  field_simp

/-- Select the positive normalization for the probability Haar inner product. -/
theorem unit_wave (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    ∃ l : ℝ, ∃ v : X → ℝ, 0 < l ∧ Continuous v ∧ (∀ x, 0 < v x) ∧
      energy μ v = 1 ∧ ∀ x, evolve μ w v x = l * v x := by
  obtain ⟨l,f,hl,hf,hf₀,he⟩ := positive_wave μ hw hp
  let c := Real.sqrt (energy μ f)
  have h := energy_pos μ hf hf₀
  have hc : 0 < c := Real.sqrt_pos.mpr h
  refine ⟨l,fun x ↦ f x / c,hl,hf.div_const _,fun x ↦ div_pos (hf₀ x) hc,?_,fun x ↦ ?_⟩
  · unfold energy
    simp_rw [div_pow, integral_div]
    change energy μ f / Real.sqrt (energy μ f) ^ 2 = 1
    rw [Real.sq_sqrt h.le, div_self h.ne']
  · rw [← mul_div_assoc, ← he]
    unfold evolve
    simp_rw [← mul_div_assoc, integral_div]

end Kernel

open Aperanton.LayerReflectionForm4D
open Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D (projected_left)

local notation "G" => SU2Group

/-- A single normalized, everywhere positive, gauge-invariant eigenfunction
for the exact SU(2) one-step layer at fixed spatial size and real coupling. -/
theorem wilson_wave (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) :
    ∃ l : ℝ, ∃ v : (Link3D S → G) → ℝ, 0 < l ∧ Continuous v ∧ (∀ x, 0 < v x) ∧
      energy (sliceHaar3D G S) v = 1 ∧
      (∀ x, evolve (sliceHaar3D G S) (wilsonLayer su2GaugeCarrier t S) v x = l * v x) ∧
      ∀ (g : Site3D S → G) x, v (gauge3D g x) = v x := by
  obtain ⟨l,v,hl,hv,hp,hn,he⟩ := unit_wave (sliceHaar3D G S)
    (wilsonLayer_continuous su2GaugeCarrier t S) (wilsonLayer_pos su2GaugeCarrier t S)
  refine ⟨l,v,hl,hv,hp,hn,he,fun g x ↦ mul_left_cancel₀ hl.ne' ?_⟩
  rw [← he, ← he]
  have h (z) : wilsonLayer su2GaugeCarrier t S (gauge3D g x) z =
      wilsonLayer su2GaugeCarrier t S x z := projected_left S t 0 g x z
  simp only [evolve, h]

end Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D
