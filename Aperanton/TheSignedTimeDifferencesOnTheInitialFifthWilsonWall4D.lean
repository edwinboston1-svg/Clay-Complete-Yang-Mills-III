import Aperanton.TheCovariancePreservedAcrossAllFiveSignedWilsonWalls4D
import Aperanton.TheFirstFourWilsonPassesAwayFromPersistentShellPredictions4D

/-!
# Time differences of both normalized Wilson wall densities

The square root of the genuine wall density has derivative equal to half
the globally centered prediction times that square root. A time cell pays
a bounded endpoint term and a nonnegative variance of this derivative.
Keep the latter between the two proved time resolutions. No estimate on
the intervening scales is presupposed.
-/

namespace Aperanton.WilsonFifthTime4D
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonFourShell4D (Fits survival fractions_measurable project_chain terminal_le)
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonPriceTransport4D (inward outward)
open Aperanton.WilsonPeak4D
open Aperanton.WilsonInnerRecord4D (localHead shell outer inside_rim outer_screen
  edge edge_cont mix)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.WilsonNextWall4D
open Aperanton.WilsonWallCutoff4D
open Aperanton.WilsonReturnBand4D
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_add_right)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary su2_abs_charPlaq_le_two)
open Aperanton.WilsonPinnedFlux4D
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonTiltOriginCheck4D
open Aperanton.WilsonFifthLength4D
open Aperanton.WilsonLateTilt4D
open Aperanton.WilsonRingLoss4D
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integral_pos_cont integrable_cont)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1

local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

variable {n : ℕ}

def wave (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  Real.exp (logRow β t Y u T V / 2)

def velocity (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  wave β t Y u T V * wallSignal β t Y u T V

def bend (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  wave β t Y u T V *
    (drift β Y u T t V + wallSignal β t Y u T V ^ 2 / 2)

theorem wave_sq (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :
    wave β t Y u T V ^ 2 = density β t Y u T V := by
  rw [wave,sq,← Real.exp_add,add_halves]
  rfl

theorem derivatives (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (V : Ω) :
    HasDerivAt (fun s ↦ 2 * wave β s Y u T V) (velocity β t Y u T V) t ∧
    HasDerivAt (fun s ↦ velocity β s Y u T V) (bend β t Y u T V) t := by
  have hw := ((log_score β t hc u T V).div_const 2).exp
  constructor
  · apply (hw.const_mul 2).congr_deriv
    unfold velocity wave
    ring
  apply (hw.mul (score_change β t hc u T V)).congr_deriv
  unfold bend wave drift
  ring

theorem wave_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ wave β (t p) Y u T (Z p)) := by
  have hpin : Continuous (fun z : P × Ω ↦ fill (fasten T u (Z z.1)) z.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ T
    · simp only [fill,fasten,ite_eq_left hl,Option.getD_some]
      exact (continuous_apply l).comp (hz.comp continuous_fst)
    simp only [fill,fasten,ite_eq_right hl]
    exact ((continuous_apply l).comp (pin_field u)).comp continuous_snd
  have aux (v : P → L → Option G)
      (hf : Continuous (fun z : P × Ω ↦ fill (v z.1) z.2)) :
      Continuous (fun p ↦ Real.log (parent β (v p) (PinnedHeadTest4D.tilt Y (t p)))) := by
    have e : Continuous (fun p ↦ parent β (v p) (PinnedHeadTest4D.tilt Y (t p))) :=
      continuous_integral_compact π₀ _
        (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp hf).mul
          (Real.continuous_exp.comp ((ht.comp continuous_fst).mul (hc.comp hf))))
    exact e.log fun p ↦ (denominator_pos β (t p) hc (v p)).ne'
  exact Real.continuous_exp.comp (((aux _ hpin).sub
    (aux (fun _ ↦ u) ((pin_field u).comp continuous_snd))).div_const 2)

theorem trajectories {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ velocity β (t p) Y u T (Z p)) ∧
    Continuous (fun p ↦ bend β (t p) Y u T (Z p)) := by
  have s := signal_ct β hc u T ht hz
  have w := wave_ct β hc u T ht hz
  exact ⟨w.mul s,w.mul ((drift_ct β hc u T ht hz).add ((s.pow 2).div_const 2))⟩

omit [NeZero M] in
theorem fastened (T : Finset L) (u : L → Option G) (V W : Ω) :
    fasten T u (fill (fasten T u V) W) = fasten T u V := by
  funext l
  by_cases hl : l ∈ T <;> simp [fasten,fill,hl]

theorem speed (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none) :
    (∫ V, velocity β t Y u T V ^ 2 ∂π₀) = wallEnergy β t Y u T := by
  unfold wallEnergy
  rw [density_test β t (f := fun V ↦ wallSignal β t Y u T V ^ 2) hc
    ((wallSignal_cont β t hc u T).pow 2) u T hf
    (fun V W ↦ by simp only [wallSignal,redraw,fastened])]
  simp only [velocity,mul_pow,wave_sq]

theorem turn_cost (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) :
    (∫ V, bend β t Y u T V ^ 2 ∂π₀) ≤ 2 * H^2 * remaining β t Y u := by
  let m := average β t Y u Y
  let f := fun U ↦ (Y U - m)^2
  have cf : Continuous f := (hc.sub continuous_const).pow 2
  let A := redraw β t Y T u f
  let B := remaining β t Y u
  have b := remaining_nonneg β t hc u
  have b' := remaining_le β t hc u ho
  have ca : Continuous A := redraw_cont β t hc cf T u
  have eq : average β t Y u A = B := by
    have h := redraw_mask β t hc cf T u u (fun _ _ ↦ rfl)
      MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
    rw [Set.indicator_univ,Set.indicator_univ] at h
    change average β t Y u f = average β t Y u A at h
    rw [← h]
    unfold f m B
    rw [residual_square β t hc u,sub_self]
    ring
  have test := density_test β t hc ca u T hf (fun V W ↦ by simp only [A,redraw,fastened])
  have ce : Continuous (density β t Y u T) := Real.continuous_exp.comp
    (SignedOrderWilson4D.log_cont β t hc u T)
  have cb := (trajectories β hc u T (continuous_const (y := t))
    (show Continuous (fun V : Ω ↦ V) from continuous_id)).2
  have price (V : Ω) :
      (drift β Y u T t V + wallSignal β t Y u T V ^ 2 / 2)^2 ≤ H^2 * (A V + B) := by
    have h := (square_change β t hc u T V).2
    change drift β Y u T t V = A V - B - wallSignal β t Y u T V ^ 2 at h
    have z : A V ≤ H^2 := by
      apply le_trans (le_abs_self _)
      refine mean_bound β (fasten T u V) (tilt_cont t hc) (fun _ ↦ Real.exp_pos _) (f := f) ?_
      intro W
      unfold f m
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (held_center_cost β u (tilt_cont t hc)
        (fun _ ↦ Real.exp_pos _) hc ho W) 2
    have lower : 0 ≤ drift β Y u T t V + B := by
      unfold drift B
      rw [sub_add_cancel]
      exact remaining_nonneg _ _ hc _
    let k := drift β Y u T t V + wallSignal β t Y u T V ^ 2 / 2 + B
    have kn : 0 ≤ k := by unfold k; linarith only [lower,sq_nonneg (wallSignal β t Y u T V)]
    have ka : k ≤ A V := by unfold k; linarith only [h,sq_nonneg (wallSignal β t Y u T V)]
    have hb : 0 ≤ B := b
    have hu : B ≤ H^2 := b'
    have h₁ := mul_le_mul_of_nonneg_right (ka.trans z) kn
    have h₂ := mul_le_mul_of_nonneg_right hu hb
    have h₃ := mul_nonneg kn hb
    have h₄ := mul_le_mul_of_nonneg_left ka (sq_nonneg H)
    rw [show drift β Y u T t V + wallSignal β t Y u T V ^ 2 / 2 = k - B by unfold k; ring]
    linarith only [h₁,h₂,h₃,h₄]
  have l := integral_mono (μ := π₀) (integrable_cont (cb.pow 2))
    ((integrable_cont (ce.mul (ca.add (continuous_const (y := B))))).const_mul (H^2))
    (fun V ↦ by
      change bend β t Y u T V ^ 2 ≤ H^2 * (density β t Y u T V * (A V + B))
      rw [bend,mul_pow,wave_sq,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (price V) (Real.exp_pos _).le)
  change (∫ V, bend β t Y u T V ^ 2 ∂π₀) ≤
    ∫ V, H^2 * (density β t Y u T V * (A V + B)) ∂π₀ at l
  simp only [integral_const_mul,mul_add (density β t Y u T _)] at l
  rw [integral_add (f := fun V ↦ density β t Y u T V * A V)
      (integrable_cont (ce.mul ca)) ((integrable_cont ce).mul_const B),
    integral_mul_const,← test,eq,density_one β t hc u T hf] at l
  change _ ≤ 2 * H ^ 2 * B
  linarith only [l]

/-- Fubini on a compact interval using one common raw Haar history. -/
theorem swap_time {a b : ℝ} (hab : a ≤ b) (F : ℝ → Ω → ℝ)
    (h : Continuous (fun z : Set.Icc a b × Ω ↦ F z.1 z.2)) :
    Continuous (fun V ↦ ∫ s in a..b, F s V) ∧
    ContinuousOn (fun s ↦ ∫ V, F s V ∂π₀) (Set.Icc a b) ∧
    (∫ s in a..b, (∫ V, F s V ∂π₀)) = ∫ V, (∫ s in a..b, F s V) ∂π₀ := by
  let _ : MeasureSpace (Set.Icc a b) := Measure.Subtype.measureSpace
  let _ : IsFiniteMeasure (MeasureTheory.volume : Measure (Set.Icc a b)) := by
    constructor
    rw [← volume_image_subtype_coe measurableSet_Icc,Set.image_univ,Subtype.range_coe]
    exact measure_Icc_lt_top
  have he (f : ℝ → ℝ) : (∫ s in a..b, f s) = (∫ s : Set.Icc a b, f s) := by
    rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  refine ⟨?_,?_,?_⟩
  · simp_rw [he]
    exact continuous_integral_compact _ _ (h.comp (continuous_snd.prodMk continuous_fst))
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_integral_compact _ _ h
  simp_rw [he]
  exact integral_integral_swap (f := fun s : Set.Icc a b ↦ fun V ↦ F s V)
    (integrable_cont (ν := (MeasureTheory.volume : Measure (Set.Icc a b)).prod π₀) h)

theorem interval_cost {a b : ℝ} (hab : a < b) (v d : ℝ → ℝ) (hv : Continuous v)
    (hd : Continuous d) (hv' : ∀ s, HasDerivAt v (d s) s) :
    let h := b-a
    let m := (∫ t in a..b, v t) / h
    (∫ t in a..b, (v t - m)^2) = (∫ t in a..b, v t ^ 2) - h*m^2 ∧
    (∫ t in a..b, (v t - m)^2) ≤ h^2 * ∫ t in a..b, d t ^ 2 := by
  intro h m
  have hh : 0 < h := sub_pos.mpr hab
  have hm : (∫ t in a..b, v t) = h * m := (mul_div_cancel₀ _ hh.ne').symm
  have hs (z : ℝ) : (∫ t in a..b, (v t - z)^2) =
      (∫ t in a..b, v t ^ 2) - h*m^2 + h*(m-z)^2 := by
    simp_rw [show ∀ t, (v t - z)^2 = v t^2 - 2*z * v t + z^2 from fun t ↦ by ring]
    have h₁ : IntervalIntegrable (fun t ↦ v t ^ 2) MeasureTheory.volume a b :=
      (hv.pow 2).intervalIntegrable a b
    have h₂ := (hv.intervalIntegrable (μ := MeasureTheory.volume) a b).const_mul (2*z)
    rw [intervalIntegral.integral_add (h₁.sub h₂) intervalIntegrable_const,
      intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,hm]
    change _ - _ + h * _ = _
    ring
  have he := hs m
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  refine ⟨he,he.le.trans ((le_add_of_nonneg_right
    (mul_nonneg hh.le (sq_nonneg (m-v a)))).trans ((hs (v a)).ge.trans ?_))⟩
  let C := ∫ t in a..b, d t ^ 2
  have hnn (t : ℝ) (_ : t ∈ Set.Icc a b) : 0 ≤ d t ^ 2 := sq_nonneg _
  have di : IntervalIntegrable (fun t ↦ d t ^ 2) MeasureTheory.volume a b :=
    (hd.pow 2).intervalIntegrable a b
  have hi (y : ℝ) (hy : y ∈ Set.Icc a b) : (v y - v a)^2 ≤ h * C := by
    rcases hy.1.eq_or_lt with heq|hlt
    · rw [← heq,sub_self]
      exact (by norm_num : (0:ℝ)^2 ≤ 0).trans (mul_nonneg hh.le
        (intervalIntegral.integral_nonneg hab.le hnn))
    have hh' := sub_pos.mpr hlt
    let z := (v y - v a)/(y-a)
    have q := intervalIntegral.integral_mono_on (g := fun t ↦ d t ^ 2) hlt.le
      (((hd.intervalIntegrable (μ := MeasureTheory.volume) a y).const_mul (2*z)).sub
        (intervalIntegrable_const (c := z^2)))
      ((hd.pow 2).intervalIntegrable a y) (fun t _ ↦ by linarith only [sq_nonneg (d t - z)])
    rw [intervalIntegral.integral_sub
      ((hd.intervalIntegrable (μ := MeasureTheory.volume) a y).const_mul (2*z))
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hv' t)
        (hd.intervalIntegrable a y)] at q
    have q' : (∫ t in a..y, d t ^ 2) ≤ C :=
      intervalIntegral.integral_mono_interval le_rfl hlt.le hy.2 (.of_forall fun t ↦ sq_nonneg _) di
    have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab.le hnn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show y-a ≤ h from sub_le_sub hy.2 (le_refl a)) hC)
    have e : (y-a)*z = v y - v a := mul_div_cancel₀ _ hh'.ne'
    have e'' := congrArg (fun x ↦ x*z) e
    change (y-a)*z*z = (v y-v a)*z at e''
    have e' : (y-a)*z^2 ≤ C := by linarith only [q.trans q',e'']
    rw [← e]
    linarith only [mul_le_mul_of_nonneg_left e' hh'.le]
  have res := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun t ↦ (v t - v a)^2) hab.le
    (((hv.sub continuous_const).pow 2).intervalIntegrable a b) intervalIntegrable_const hi
  rw [intervalIntegral.integral_const,smul_eq_mul] at res
  exact res.trans_eq (by change h*(h*C) = h^2*C; ring)

def chordCost (β a b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ V, (2 * wave β b Y u T V - 2 * wave β a Y u T V)^2 / (b-a) ∂π₀

def variation (β a b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ V, (∫ t in a..b, (velocity β t Y u T V -
    (2 * wave β b Y u T V - 2 * wave β a Y u T V)/(b-a))^2) ∂π₀

theorem chord_range (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none)
    {a b : ℝ} (hab : a < b) :
    0 ≤ chordCost β a b Y u T ∧ chordCost β a b Y u T ≤ 8/(b-a) := by
  have h : 0 < b-a := sub_pos.mpr hab
  have cp (t : ℝ) : Continuous (wave β t Y u T) :=
    Real.continuous_exp.comp ((SignedOrderWilson4D.log_cont β t hc u T).div_const 2)
  have ci (t : ℝ) : Integrable (density β t Y u T) π₀ := integrable_cont
    (Real.continuous_exp.comp (SignedOrderWilson4D.log_cont β t hc u T))
  unfold chordCost
  refine ⟨integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) h.le,?_⟩
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ h.le
  have hm := integral_mono (μ := π₀)
    (integrable_cont ((((continuous_const (y := (2:ℝ))).mul (cp b)).sub
      ((continuous_const (y := (2:ℝ))).mul (cp a))).pow 2)) (((ci b).add (ci a)).const_mul 4)
    (fun V ↦ by
      change (2 * wave β b Y u T V - 2 * wave β a Y u T V)^2 ≤
        4 * (density β b Y u T V + density β a Y u T V)
      rw [← wave_sq,← wave_sq]
      have pos (t : ℝ) : 0 < wave β t Y u T V := Real.exp_pos _
      linarith only [mul_pos (pos a) (pos b)])
  simp only [Pi.add_apply,integral_const_mul] at hm
  rw [integral_add (ci b) (ci a),density_one β b hc u T hf,density_one β a hc u T hf] at hm
  exact hm.trans (by norm_num)

set_option maxHeartbeats 1200000 in
-- Apply Fubini to the two parameter-dependent integrals and match the clock.
/-- The endpoint payment and the within-cell payment add with coefficient one.
The latter is bounded using the true mean rise on this very cell. -/
theorem cell (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) {a b : ℝ} (hab : a < b) :
    windowEnergy β a b Y u T = chordCost β a b Y u T + variation β a b Y u T ∧
    0 ≤ variation β a b Y u T ∧
    variation β a b Y u T ≤ (b-a)^2 * (2 * H^2 * rise β a b Y u Y) := by
  let f := fun t ↦ velocity β t Y u T
  let g := fun t ↦ bend β t Y u T
  let z := fun V ↦ 2 * wave β b Y u T V - 2 * wave β a Y u T V
  have cp (t : ℝ) : Continuous (wave β t Y u T) :=
    Real.continuous_exp.comp ((SignedOrderWilson4D.log_cont β t hc u T).div_const 2)
  have cz : Continuous z := ((continuous_const (y := (2:ℝ))).mul (cp b)).sub
    ((continuous_const (y := (2:ℝ))).mul (cp a))
  have ct := trajectories β hc u T
    (t := fun s : Set.Icc a b × Ω ↦ (s.1:ℝ))
    (continuous_subtype_val.comp continuous_fst) continuous_snd
  obtain ⟨c₁,_,h₁⟩ := swap_time hab.le (fun t V ↦ f t V ^ 2) (ct.1.pow 2)
  obtain ⟨c₂,i₂,h₂⟩ := swap_time hab.le (fun t V ↦ g t V ^ 2) (ct.2.pow 2)
  have k (V : Ω) :
      (∫ t in a..b, (f t V - z V/(b-a))^2) =
        (∫ t in a..b, f t V ^ 2) - z V ^ 2 / (b-a) ∧
      (∫ t in a..b, (f t V - z V/(b-a))^2) ≤
        (b-a)^2 * ∫ t in a..b, g t V ^ 2 := by
    have cv : Continuous (fun t ↦ f t V) := continuous_iff_continuousAt.mpr
      fun t ↦ (derivatives β t hc u T V).2.continuousAt
    have cd : Continuous (fun t ↦ g t V) :=
      (Real.continuous_exp.comp ((continuous_iff_continuousAt.mpr
        fun t ↦ (log_score β t hc u T V).continuousAt).div_const 2)).mul
        ((drift_time β hc u T V).add ((continuous_iff_continuousAt.mpr
          fun t ↦ (score_change β t hc u T V).continuousAt).pow 2 |>.div_const 2))
    have e : (∫ t in a..b, f t V) = z V :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (derivatives β t hc u T V).1) (cv.intervalIntegrable a b)
    have j := interval_cost hab (fun t ↦ f t V) (fun t ↦ g t V) cv cd
      (fun t ↦ (derivatives β t hc u T V).2)
    dsimp only at j
    rw [e,show (b-a)*(z V/(b-a))^2 = z V^2/(b-a) by
      have h := (sub_pos.mpr hab).ne'
      field_simp] at j
    exact j
  have iq : Integrable (fun V ↦ z V ^ 2 / (b-a)) π₀ :=
    integrable_cont (ν := π₀) ((cz.pow 2).div_const (b-a))
  have eq : variation β a b Y u T = ∫ V, ((∫ t in a..b, f t V ^ 2) -
      z V ^ 2 / (b-a)) ∂π₀ :=
    integral_congr_ae (.of_forall fun V ↦ (k V).1)
  refine ⟨?_,integral_nonneg (fun _ ↦ intervalIntegral.integral_nonneg hab.le
    (fun _ _ ↦ sq_nonneg _)),?_⟩
  · have hs (t : ℝ) : (∫ V, f t V ^ 2 ∂π₀) = wallEnergy β t Y u T :=
      speed β t hc u T hf
    simp_rw [hs] at h₁
    rw [windowEnergy,h₁,eq,integral_sub (integrable_cont c₁) iq]
    change _ = (∫ V, z V ^ 2 / (b-a) ∂π₀) + _
    ring
  rw [eq]
  have hm := integral_mono ((integrable_cont c₁).sub iq)
    ((integrable_cont c₂).const_mul ((b-a)^2)) (fun V ↦ (k V).1.ge.trans (k V).2)
  simp only [Pi.sub_apply,integral_const_mul] at hm
  rw [← h₂] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have j := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) a b
  have e := intervalIntegral.integral_mono_on hab.le
    (ContinuousOn.intervalIntegrable_of_Icc hab.le i₂) (j.const_mul (2*H^2))
    (fun t _ ↦ turn_cost β t hc u T hf ho)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t) j] at e
  exact e

def division (A : ℝ) (N : ℕ) (i : ℕ) := (i : ℝ) * (A / N)

def recorded (β A : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (N : ℕ) :=
  ∑ i ∈ Finset.range N, chordCost β (division A N i) (division A N (i+1)) Y u T

def unresolved (β A : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (N : ℕ) :=
  ∑ i ∈ Finset.range N, variation β (division A N i) (division A N (i+1)) Y u T

theorem mesh (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {A : ℝ} (ha : 0 < A) (ha' : A ≤ 1) {N : ℕ} (hn : 0 < N) :
    windowEnergy β 0 A Y u T = recorded β A Y u T N + unresolved β A Y u T N ∧
    0 ≤ recorded β A Y u T N ∧ recorded β A Y u T N ≤ 8 * (N:ℝ)^2 / A ∧
    0 ≤ unresolved β A Y u T N ∧
    unresolved β A Y u T N ≤ (A / N)^2 * (2 * H^2 * rise β 0 A Y u Y) := by
  let x := division A N
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hz : x 0 = 0 := by simp [x,division]
  have he : x N = A := mul_div_cancel₀ _ hN.ne'
  have hd (i : ℕ) : x (i+1) - x i = A/N := by simp [x,division]; ring
  have hh (i : ℕ) : x i < x (i+1) := sub_pos.mp (by rw [hd];exact div_pos ha hN)
  have hx (i : ℕ) (hi : i ≤ N) : x i ≤ A := by
    conv_rhs => rw [← he]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (div_pos ha hN).le
  have hi (i : ℕ) (h : i < N) :
      IntervalIntegrable (fun t ↦ wallEnergy β t Y u T) MeasureTheory.volume (x i) (x (i+1)) :=
    restrict_time (by unfold x division; positivity) (hh i).le
      ((hx (i+1) h).trans ha') (energy_time β hc u T)
  have hsum : (∑ i ∈ Finset.range N, windowEnergy β (x i) (x (i+1)) Y u T) =
      windowEnergy β 0 A Y u T :=
    (intervalIntegral.sum_integral_adjacent_intervals hi).trans (by rw [hz,he]; rfl)
  have hs (i : ℕ) := cell β hc u T hf ho (hh i)
  have hp (i : ℕ) := chord_range β hc u T hf (hh i)
  refine ⟨hsum.symm.trans ?_,Finset.sum_nonneg fun i _ ↦ (hp i).1,?_,
    Finset.sum_nonneg fun i _ ↦ (hs i).2.1,?_⟩
  · unfold recorded unresolved
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hs i).1
  · refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ ↦ (hp i).2)).trans_eq ?_
    simp_rw [hd]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ ↦ (hs i).2.2)).trans_eq ?_
  simp_rw [hd,WilsonDirectCurrent4D.rise]
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_range_sub
    (fun i ↦ average β (x i) Y u Y),hz,he]

/-- Subdivision adds a square measured on the same raw wall. -/
def second (β a b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ V, (2 * wave β b Y u T V - 4 * wave β ((a+b)/2) Y u T V +
    2 * wave β a Y u T V)^2 / (b-a) ∂π₀

theorem bisect (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {a b : ℝ} (hab : a < b) :
    let m := (a+b)/2
    chordCost β a m Y u T + chordCost β m b Y u T =
      chordCost β a b Y u T + second β a b Y u T := by
  intro m
  have c (t : ℝ) : Continuous (wave β t Y u T) :=
    Real.continuous_exp.comp ((SignedOrderWilson4D.log_cont β t hc u T).div_const 2)
  have cm (t x : ℝ) : Continuous (fun V ↦ x * wave β t Y u T V) := continuous_const.mul (c t)
  have h (s t : ℝ) :
      Integrable (fun V ↦ (2 * wave β t Y u T V - 2 * wave β s Y u T V)^2 / (t-s)) π₀ :=
    integrable_cont (ν := π₀)
    ((((cm t 2).sub (cm s 2)).pow 2).div_const (t-s))
  have h' : Integrable (fun V ↦ (2 * wave β b Y u T V - 4 * wave β m Y u T V +
      2 * wave β a Y u T V)^2 / (b-a)) π₀ := integrable_cont (ν := π₀)
    (((((cm b 2).sub (cm m 4)).add (cm a 2)).pow 2).div_const (b-a))
  unfold chordCost second
  rw [← integral_add (h a m) (h m b),← integral_add (h a b) h']
  refine integral_congr_ae (.of_forall fun V ↦ ?_)
  have hp : 0 < b-a := sub_pos.mpr hab
  change (2 * wave β m Y u T V - 2 * wave β a Y u T V)^2 / (m-a) +
    (2 * wave β b Y u T V - 2 * wave β m Y u T V)^2 / (b-m) = _
  rw [show m-a = (b-a)/2 by unfold m;ring,show b-m = (b-a)/2 by unfold m;ring]
  field_simp
  ring

def detail (β A : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (N : ℕ) :=
  ∑ i ∈ Finset.range N, second β (division A N i) (division A N (i+1)) Y u T

theorem double (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {A : ℝ} (ha : 0 < A) {N : ℕ} (hn : 0 < N) :
    recorded β A Y u T (N*2) = recorded β A Y u T N + detail β A Y u T N := by
  let c := fun i ↦ chordCost β (division A (N*2) i) (division A (N*2) (i+1)) Y u T
  have h (k : ℕ) : (∑ i ∈ Finset.range (k*2), c i) =
      ∑ i ∈ Finset.range k, (c (i*2) + c (i*2+1)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        Finset.sum_range_succ,add_assoc]
  have h₀ (i : ℕ) : division A (N*2) (i*2) = division A N i := by
    unfold division
    push_cast
    field_simp
  have h₁ (i : ℕ) : division A (N*2) (i*2+1) = (division A N i + division A N (i+1))/2 := by
    unfold division
    push_cast
    field_simp
    ring
  unfold recorded detail
  rw [← Finset.sum_add_distrib]
  refine (h N).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  unfold c
  rw [show i * 2 + 1 + 1 = (i+1)*2 by omega,h₀,h₀,h₁]
  exact bisect β hc u T (show division A N i < division A N (i+1) by
    unfold division
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) (by positivity))

def bandPrice (β A : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (N k : ℕ) :=
  ∑ j ∈ Finset.range k, detail β A Y u T (N * 2^j)

theorem levels (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {A : ℝ} (ha : 0 < A) {N : ℕ} (hn : 0 < N) (k : ℕ) :
    recorded β A Y u T (N * 2^k) =
      recorded β A Y u T N + bandPrice β A Y u T N k := by
  induction k with
  | zero => simp [bandPrice]
  | succ k ih =>
    rw [pow_succ,← mul_assoc,double β hc u T ha (by positivity),ih]
    unfold bandPrice
    rw [Finset.sum_range_succ,add_assoc]

theorem band_nonneg (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    {A : ℝ} (ha : 0 < A) {N : ℕ} (hn : 0 < N) (k : ℕ) :
    0 ≤ bandPrice β A Y u T N k := by
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun V ↦
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
  unfold division
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

theorem early_rise (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {A : ℝ} (ha : 0 ≤ A) (ha' : A ≤ 1) : rise β 0 A Y u Y ≤ H := by
  have hi := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have h := intervalIntegral.integral_mono_interval le_rfl ha ha'
    (.of_forall fun t ↦ remaining_nonneg β t hc u) hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t)
    ((remaining_cont β hc u).intervalIntegrable _ _)] at h
  exact h.trans (held_pressure β hc u ho)

theorem scale_le {β : ℝ} (hb : 1 ≤ β) {R : ℕ} (hr : 1 ≤ R) (c : Bool → ℝ) :
    scalePrice β R c ≤ WilsonLateTilt4D.cost c * β * (R:ℝ)^5 := by
  have hβ := zero_lt_one.trans_le hb
  have z : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z (by decide : 3 ≤ 5)) hβ.le
  have p := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (|(c false)⁻¹| + |(c true)⁻¹|) * (R:ℝ)^5 by positivity)
  unfold scalePrice WilsonLateTilt4D.cost
  rw [abs_of_pos hβ]
  linarith only [e,p,show 0 ≤ β * (R:ℝ)^5 by positivity,
    show 0 ≤ (|(c false)⁻¹| + |(c true)⁻¹|) * (R:ℝ)^5 by positivity]

/-- Integer resolution in tilt time. The finest pass never changes a spatial
mask or a pin. The second inequality controls the total error by the rise
of the full mean over the initial interval. -/
def Fine (A H : ℝ) (R N k : ℕ) : Prop :=
  (A / (↑(N * 2^k) : ℝ))^2 * H^2 * R ≤ 1

theorem adequate (A H : ℝ) (R : ℕ) {N : ℕ} (hn : 0 < N) :
    ∀ᶠ k : ℕ in atTop, Fine A H R N k := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).const_mul_atTop' hn)
  have e := (((tendsto_const_nhds (x := A)).div_atTop h).pow 2).mul_const (H^2)
  have he := e.mul_const (R:ℝ)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  exact (he.eventually (ge_mem_nhds zero_lt_one))

def baseTime (β q : ℝ) (R : ℕ) := β * (q * R)^4

def factorTime (c : Bool → ℝ) (ε : ℝ) :=
  max 1 (2 * (WilsonLateTilt4D.cost c + 20736) / ε)

theorem earlier {β q ε : ℝ} {R : ℕ} (hb : 1 ≤ β) (hr : 128 ≤ R)
    (hq : 0 < q) (he : 0 < ε) (c : Bool → ℝ)
    (hp : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β) :
    let a := factorTime c ε * baseTime β q R
    0 < baseTime β q R ∧ baseTime β q R ≤ a ∧ a ≤ cutoff β q R ∧
      2 * (WilsonLateTilt4D.cost c + 20736) * baseTime β q R ≤ ε * a := by
  intro a
  have hp' : 0 < baseTime β q R := by
    have := zero_lt_one.trans_le hb
    have : 0 < R := by omega
    unfold baseTime; positivity
  have hl : 1 ≤ factorTime c ε := le_max_left _ _
  have hu : factorTime c ε ≤ β := max_le hb ((div_le_iff₀' he).mpr hp)
  have ht : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * factorTime c ε :=
    (div_le_iff₀' he).mp (le_max_right _ _)
  exact ⟨hp',le_mul_of_one_le_left hp'.le hl,
    (mul_le_mul_of_nonneg_right hu hp'.le).trans_eq (by unfold cutoff baseTime; ring),
    (mul_le_mul_of_nonneg_right ht hp'.le).trans_eq (mul_assoc _ _ _)⟩

theorem resolved (β q : ℝ) {R : ℕ} (hr : 0 < R) (hb : 0 < β) (hq : 0 < q)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {s : ℝ} (hs : baseTime β q R ≤ s) (ha' : s ≤ 1) {N k : ℕ} (hn : 0 < N) (hN : N ≤ R ^ 2)
    (hk : Fine s H R N k) :
    let A := s
    let m := N * 2^k
    let low := q^4 * recorded β A Y u T N
    let high := q^4 * unresolved β A Y u T m
    let middle := q^4 * bandPrice β A Y u T N k
    q^4 * windowEnergy β 0 A Y u T = low + middle + high ∧
    0 ≤ low ∧ low ≤ 8/β ∧ 0 ≤ middle ∧ 0 ≤ high ∧ high ≤ 2*q^4*H/R := by
  intro A m low high middle
  have ha : 0 < A := lt_of_lt_of_le (by unfold baseTime; positivity) hs
  have hR : 0 < (R:ℝ) := by exact_mod_cast hr
  have hp : 0 ≤ H := (abs_nonneg _).trans (ho 1 1)
  have qn := pow_nonneg hq.le 4
  obtain ⟨_,l₁,l₂,_⟩ := mesh β hc u T hf ho ha ha' hn
  obtain ⟨eq,_,_,h₁,h₂⟩ := mesh β hc u T hf ho ha ha' (show 0 < m by unfold m; positivity)
  refine ⟨?_,mul_nonneg qn l₁,?_,mul_nonneg qn (band_nonneg β Y u T ha hn k),
    mul_nonneg qn h₁,?_⟩
  · unfold m at eq
    rw [eq,levels β hc u T ha hn]
    unfold low middle high m
    ring
  · have hm : (N:ℝ)^2 ≤ ((R:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hN) 2
    refine (mul_le_mul_of_nonneg_left l₂ qn).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ ha hb]
    change β * (q * R)^4 ≤ A at hs
    linarith only [hs,mul_le_mul_of_nonneg_left hm (show 0 ≤ q^4 * β by positivity)]
  apply (le_div_iff₀ hR).mpr
  have hi := h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (early_rise β hc u ho ha.le ha') (by positivity)) (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi qn) hR.le).trans ?_
  have h : (A / (m:ℝ))^2 * H^2 * R ≤ 1 := hk
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg qn hp)]

def middlePrice (β q s : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (N k : ℕ) := q^4 * bandPrice β s Y u T N k

theorem savings {β q ε : ℝ} {R : ℕ} (hr : 128 ≤ R) (hb : 1 ≤ β) (hq : 0 < q)
    (ha' : cutoff β q R ≤ 1) {s : ℝ} (hl : baseTime β q R ≤ s) (hu : s ≤ cutoff β q R)
    (he : 0 < ε) (c : Bool → ℝ)
    (hp : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) {d : ℝ} (hd : 1 ≤ d)
    (ho : ∀ U V, |Y U - Y V| ≤ scalePrice β R c * d)
    {N k : ℕ} (hn : 0 < N) (hN : N ≤ R ^ 2)
    (hk : Fine s (scalePrice β R c * d) R N k) :
    let m := middlePrice β q s Y u T N k
    let e := q^4 * windowEnergy β 0 s Y u T
    0 ≤ m ∧ m ≤ e ∧ e ≤ m + 3*ε*d := by
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ := zero_lt_one.trans_le hb
  have m := resolved β q (by omega : 0 < R) hβ hq hc u T hf ho hl (hu.trans ha') hn hN hk
  dsimp only at m
  obtain ⟨eq,l₁,l₂,p,h₁,h₂⟩ := m
  have v : 8 / β ≤ ε * d := by
    apply le_trans _ (le_mul_of_one_le_right he.le hd)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hp,WilsonLateTilt4D.cost_pos c]
  have w : 2 * q^4 * (scalePrice β R c * d) / R ≤ 2 * ε * d := by
    have hi := forward_scale hb hr ha' c hp
    rw [div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right hi
      (mul_nonneg (zero_le_one.trans hd) hR.le),
      mul_le_mul_of_nonneg_left (scale_le hb (by omega : 1 ≤ R) c)
        (mul_nonneg (pow_nonneg hq.le 4) (zero_le_one.trans hd))]
  dsimp only [middlePrice]
  refine ⟨p,?_,?_⟩
  · linarith only [eq,l₁,h₁]
  linarith only [eq,l₂.trans v,h₂.trans w]


/-- Direct control including time zero. There is no hypothesis on the
value of the prediction at the left endpoint, or on the size of the pins. -/
theorem small_window {β q ε : ℝ} {R : ℕ} (hr : 128 ≤ R) (hb : 1 ≤ β)
    (ha' : cutoff β q R ≤ 1) (c : Bool → ℝ)
    (hp : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {d : ℝ} (hd : 0 ≤ d)
    (ho : ∀ U V, |Y U - Y V| ≤ scalePrice β R c * d)
    {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    (ht : (w - a) * (scalePrice β R c * d) * R ≤ 1) :
    q^4 * windowEnergy β a w Y u T ≤ ε*d := by
  let H := scalePrice β R c * d
  have hh : 0 ≤ H := (abs_nonneg _).trans (ho 1 1)
  have hv (t : ℝ) : wallEnergy β t Y u T ≤ H^2 := by
    have l := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const
      (vWall_cont β t hc u T) (fun V ↦ remaining_nonneg β t hc (fasten T u V))
    rw [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl),hidden β t hc u T] at l
    exact (sub_nonneg.mp l).trans (remaining_le β t hc u ho)
  have hi := intervalIntegral.integral_mono_on haw
    (restrict_time ha haw hw (energy_time β hc u T)) intervalIntegrable_const
    (fun t _ ↦ hv t)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hR : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hi' : windowEnergy β a w Y u T * R ≤ H := by
    change (w-a)*H*R ≤ 1 at ht
    refine (mul_le_mul_of_nonneg_right hi hR.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ht hh]
  apply le_of_mul_le_mul_right _ hR
  have f := mul_le_mul_of_nonneg_right (forward_scale hb hr ha' c hp)
    (mul_nonneg hd hR.le)
  have g := mul_le_mul_of_nonneg_right (scale_le hb (by omega : 1 ≤ R) c)
    (mul_nonneg (by positivity : 0 ≤ q^4) hd)
  unfold H at hi'
  linarith only [f,g,mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ q^4)]

theorem torus_range (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (U V : Ω) :
    |source β R c b σ x U - source β R c b σ x V| ≤ scalePrice β R c * n := by
  refine (PinnedHeadTest4D.oscillation β hm c b σ x U V).trans
    ((tuple_price (by omega : 1 ≤ R) c b σ).trans ?_)
  unfold scalePrice
  linarith only [show 0 ≤ 20736 * |β| * (R:ℝ)^3 * (n:ℝ) by positivity]

theorem joint_savings {β q ε : ℝ} {R : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (hb : 1 ≤ β) (hq : 0 < q) (ha' : cutoff β q R ≤ 1) (he : 0 < ε)
    {s : ℝ} (hl : baseTime β q R ≤ s) (hu : s ≤ cutoff β q R)
    (c : Bool → ℝ) (hp : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (T : Finset L)
    {N k : ℕ} (hn : 0 < N) (hN : N ≤ R ^ 2)
    (hk : Fine s (scalePrice β R c * n) R N k) :
    let Y := source β R c b σ x
    let m := middlePrice β q s Y blank T N k
    let e := q^4 * windowEnergy β 0 s Y blank T
    0 ≤ m ∧ m ≤ e ∧ e ≤ m + 3*ε*n := by
  intro Y m e
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hf : ∀ l ∈ T, blank l = (none : Option G) := fun _ _ ↦ rfl
  have ho (U V : Ω) : |Y U - Y V| ≤ scalePrice β R c * n :=
    torus_range β hr hm c b σ x U V
  by_cases hn' : 1 ≤ n
  · exact savings hr hb hq ha' hl hu he c hp hy blank T hf (by exact_mod_cast hn' : 1 ≤ (n:ℝ))
      ho hn hN hk
  have hz : n = 0 := by omega
  have ha : 0 < s := by
    apply lt_of_lt_of_le _ hl
    have hp' := zero_lt_one.trans_le hb
    have : 0 < R := by omega
    unfold baseTime
    positivity
  have hi := mesh β hy blank T hf ho ha (hu.trans ha') hn
  obtain ⟨ef,_,_,hf₂,_⟩ := mesh β hy blank T hf ho ha (hu.trans ha')
    (show 0 < N * 2^k by positivity)
  rw [levels β hy blank T ha hn] at ef
  have hm' : 0 ≤ m := mul_nonneg (by positivity) (band_nonneg β Y blank T ha hn k)
  have hx : e ≤ 0 := by
    have ht := (total_account β le_rfl ha.le (hu.trans ha') hy blank T).le
    have hi' := early_rise β hy blank ho ha.le (hu.trans ha')
    rw [show (n : ℝ) = 0 by exact_mod_cast hz,mul_zero] at hi'
    have h : windowEnergy β 0 s Y blank T ≤ 0 := by
      have h₃ := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ha.le
        (f := fun t ↦ debitAt β Y blank Y T t) (fun t _ ↦ by
          apply le_trans _ (ordered_mean β t hy blank (f := fun _ ↦ 0) continuous_const
            (vWall_cont β t hy blank T) (fun V ↦ remaining_nonneg β t hy (fasten T blank V)))
          exact (mean_on_fiber β t hy blank (fun _ ↦ 0) 0 (fun _ ↦ rfl)).ge)
      linarith only [ht,hi',h₃]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  refine ⟨hm',mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.le 4),
    hx.trans (add_nonneg hm' (by positivity))⟩
  rw [ef]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hi.2.1) hf₂

def lastBand (β q s : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (N k : ℕ) :=
  wallPrice β q Y u 4 T + middlePrice β q s Y u (T 4) N k


theorem time_gap {β q ε s A : ℝ} {R : ℕ}
    (c : Bool → ℝ) {d : ℝ} (hd : 0 ≤ d) (hs : 0 < s) (ha : s ≤ A)
    (hk : 2 * (WilsonLateTilt4D.cost c + 20736) * baseTime β q R ≤ ε * s)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {F : ℝ}
    (h : s * (F + windowEnergy β s A Y u T) ≤
      2 * (WilsonLateTilt4D.cost c + 20736) * β * (R : ℝ) ^ 4 * d) :
    0 ≤ q^4 * windowEnergy β s A Y u T ∧
    q^4 * F + q^4 * windowEnergy β s A Y u T ≤ ε*d := by
  have hy : 0 ≤ windowEnergy β s A Y u T :=
    intervalIntegral.integral_nonneg ha (fun t _ ↦ wall_nonneg β t hc u T)
  refine ⟨mul_nonneg (by positivity) hy,?_⟩
  apply le_of_mul_le_mul_left _ hs
  unfold baseTime at hk
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q^4),
    mul_le_mul_of_nonneg_right hk hd]

theorem join_time {β q ε s : ℝ} {R : ℕ} (hs : 0 < s) (ha : s ≤ cutoff β q R)
    (ha' : cutoff β q R ≤ 1) {d : ℝ} {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) {N k : ℕ}
    (h : let m := middlePrice β q s Y u (T 4) N k
         let e := q ^ 4 * windowEnergy β 0 s Y u (T 4)
         0 ≤ m ∧ m ≤ e ∧ e ≤ m + 3 * ε * d)
    {F : ℝ} (hf : 0 ≤ F)
    (ht : 0 ≤ q ^ 4 * windowEnergy β s (cutoff β q R) Y u (T 4) ∧
      q ^ 4 * F + q ^ 4 * windowEnergy β s (cutoff β q R) Y u (T 4) ≤ ε * d) :
    lastBand β q s Y u T N k ≤ outstanding β q R Y u T ∧
    outstanding β q R Y u T ≤ lastBand β q s Y u T N k + 4*ε * d := by
  have h₀ := energy_time β hc u (T 4)
  have he : windowEnergy β 0 (cutoff β q R) Y u (T 4) =
      windowEnergy β 0 s Y u (T 4) + windowEnergy β s (cutoff β q R) Y u (T 4) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (restrict_time le_rfl hs.le (ha.trans ha') h₀)
      (restrict_time hs.le ha ha' h₀)).symm
  unfold lastBand outstanding
  rw [he]
  dsimp only at h
  constructor
  · linarith only [h.2.1,ht.1]
  linarith only [h.2.2,ht.2,mul_nonneg (by positivity : 0 ≤ q^4) hf]


/-- At the fifth weight the threshold is determined by the signed range
of one origin. The set uses the actual tilt and all allowed lists of
disjoint depth intervals. The masks are not changed during projection. -/
def lasting (β q ε : ℝ) (R : ℕ) (c : Bool → ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (d : ℕ) : Set ℝ :=
  {t | ∀ l, Fits d (R/32) l →
    ε < q^4 * scalePrice β R c * survival β (Set.projIcc 0 1 zero_le_one t) Y u T l}

def retainedTime (β q ε s : ℝ) (R : ℕ) (c : Bool → ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (d : ℕ) :=
  q^4 * ∫ t in (0:ℝ)..s, (lasting β q ε R c Y u T d).indicator
    (fun r ↦ wallEnergy β r Y u (T d)) t

theorem off_time {β q ε : ℝ} {R : ℕ} (hr : 128 ≤ R) (hb : 1 ≤ β)
    (he : 0 < ε) (c : Bool → ℝ)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L)
    (d : ℕ) (h : ∀ i j, i < j → j ≤ R / 32 → Bridges β Y u (T i) (T j))
    {z : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ scalePrice β R c * z)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    q^4 * windowEnergy β 0 s Y u (T d) - retainedTime β q ε s R c Y u T d ∈
      Set.Icc (0:ℝ) (ε*z) := by
  let S := lasting β q ε R c Y u T d
  let F := fun t ↦ wallEnergy β t Y u (T d)
  let H := scalePrice β R c
  have pH : 0 < H := by
    have : 0 < β := zero_lt_one.trans_le hb
    have : 0 < R := by omega
    unfold H scalePrice
    positivity
  have ms : MeasurableSet S := by
    unfold S lasting
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun l ↦ ?_
    by_cases hl : Fits d (R/32) l
    · simp only [hl,true_implies]
      have hm := (fractions_measurable β hc u T l).1
      have hp : Continuous (Set.projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
      exact measurableSet_lt measurable_const (measurable_const.mul (hm.comp hp.measurable))
    simp [hl]
  have hf : IntervalIntegrable F MeasureTheory.volume 0 s :=
    restrict_time le_rfl hs.le hs' (energy_time β hc u _)
  have hi : IntervalIntegrable (S.indicator F) MeasureTheory.volume 0 s :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf).indicator ms)
  have hv := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 s
  have hprice := early_rise β hc u ho hs.le hs'
  have rv : (∫ t in (0:ℝ)..s, remaining β t Y u) ≤ H*z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t) hv]
    exact hprice
  change q^4 * (∫ t in (0:ℝ)..s, F t) - q^4 * (∫ t in (0:ℝ)..s, S.indicator F t) ∈ _
  rw [← mul_sub,← intervalIntegral.integral_sub hf hi]
  constructor
  · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs.le ?_)
    intro t _
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht,sub_self]
    rw [Set.indicator_of_notMem ht,sub_zero]
    exact wall_nonneg β t hc u _
  apply le_of_mul_le_mul_left _ pH
  rw [← mul_assoc,← intervalIntegral.integral_const_mul]
  refine le_trans (b := ∫ t in (0:ℝ)..s, ε * remaining β t Y u) ?_ ?_
  · refine intervalIntegral.integral_mono_on hs.le ((hf.sub hi).const_mul _) (hv.const_mul _) ?_
    intro t ht
    by_cases h' : t ∈ S
    · rw [Set.indicator_of_mem h',sub_self,mul_zero]
      exact mul_nonneg he.le (remaining_nonneg β t hc u)
    rw [Set.indicator_of_notMem h',sub_zero]
    have ht' : t ∈ I₁ := ⟨ht.1,ht.2.trans hs'⟩
    simp only [S,lasting,Set.mem_ofPred_eq,Set.projIcc_of_mem _ ht',not_forall,not_lt] at h'
    obtain ⟨l,hl,h'⟩ := h'
    have hm := (project_chain β t hc u T h hl).2.1
    refine (mul_le_mul_of_nonneg_left hm (mul_nonneg pH.le (by positivity : 0 ≤ q^4))).trans ?_
    rw [← mul_assoc,mul_comm H]
    exact mul_le_mul h' (terminal_le β t hc u _) (wall_nonneg β t hc u _) he.le
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left rv he.le).trans_eq (by ring)

set_option maxHeartbeats 3400000 in
-- Specialize both normalized clocks and all five passes using a single mesh.
/-- Keep all of the first four. The fifth is replaced once by a finite
sum of squared second differences. No price of the late fifth appears
inside the sum. The number of subdivisions is common to the two clocks
and may be chosen before specifying heads, signs or positions. -/
theorem physical_time {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let a₀ := cutoff β q R
    let s := factorTime c (ε/10) * baseTime β q R
    0 < s ∧ s ≤ a₀ ∧ a₀ ≤ 1 ∧ a₀ ≤ ε * (start β)^3 ∧ 4 * D < R / 32 ∧
    q^4 * scalePrice β R c ≤ (ε/10) * R ∧
    ∀ (n N : ℕ), 0 < N → N ≤ R ^ 2 → ∀ᶠ k : ℕ in atTop,
    Fine s (scalePrice β R c * n) R N k ∧ Fine s (scalePrice β R c * 1) R N k ∧
    ∀ (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let S := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    let A := allEnds β q S blank T
    let F := outstanding β q R S blank T
    let J := lastBand β q s S blank T N k
    (∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      (w-a) * (scalePrice β R c * n) * R ≤ 1 →
      q^4 * windowEnergy β a w S blank (T 4) ≤ ε*n) ∧
    q^4 * windowEnergy β 0 s S blank (T 4) -
      retainedTime β q (ε/10) s R c S blank (joined x R) (4*D) ∈
        Set.Icc (0:ℝ) (ε/10*n) ∧
    J ≤ F ∧ F ≤ J + ε*n ∧ J ≤ 2 * A ∧ A ≤ J + ε*n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β S (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let U := ∑ j, outstanding β q R (Z j) (u j) (Ls j)
    let B := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let W := ∑ j, lastBand β q s (Z j) (u j) (Ls j) N k
    (∀ j, ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 → (w-a) * scalePrice β R c * R ≤ 1 →
      q^4 * windowEnergy β a w (Z j) (u j) (Ls j 4) ≤ ε) ∧
    (∀ j, q^4 * windowEnergy β 0 s (Z j) (u j) (Ls j 4) -
      retainedTime β q (ε/10) s R c (Z j) (u j) (rim (x j) R) (4*D) ∈
        Set.Icc (0:ℝ) (ε/10)) ∧
    (∀ j, lastBand β q s (Z j) (u j) (Ls j) N k ≤ outstanding β q R (Z j) (u j) (Ls j) ∧
       outstanding β q R (Z j) (u j) (Ls j) ≤ lastBand β q s (Z j) (u j) (Ls j) N k + ε) ∧
    W ≤ U ∧ U ≤ W + ε*n ∧ W ≤ 2*B ∧ B ≤ W + ε*n ∧
    W ≤ 3 / 2 * C + ε*n ∧ C ≤ 3 / 2 * W + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_currents (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  let e := ε / 10
  have he : 0 < e := by unfold e; positivity
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c e he, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hβ.eventually (eventually_ge_atTop 1),
    hβ.eventually (eventually_ge_atTop (2 * (WilsonLateTilt4D.cost c + 20736) / e)),
    eventually_ge_atTop (256 : ℕ)] with m hm hz h_arc h₃ h₅ hm'
  intro R β M₂ q a₀ s
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have hM : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hb' : 1 ≤ β := h₃
  have hq : 0 < q := by
    have h' : 0 < R := by omega
    unfold q
    positivity
  have hc : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ e * β := by
    rw [mul_comm e β]
    exact (div_le_iff₀ he).mp h₅
  obtain ⟨_,ha',hs,hD',rest⟩ := hm
  have hs' : e ≤ ε := by unfold e; linarith
  obtain ⟨bp,hl,hsa,hk⟩ := earlier hb' hR hq he c hc
  have sp : 0 < s := bp.trans_le hl
  have hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1 :=
    small_arc (zero_le_one.trans hb') (h_arc _ (by positivity) le_rfl)
  refine ⟨sp,hsa,ha',hs.trans (mul_le_mul_of_nonneg_right hs'
    (pow_nonneg (start_mem (zero_le_one.trans hb')).1.le 3)),hD',?_,?_⟩
  · have f := mul_le_mul_of_nonneg_right (forward_scale hb' hR ha' c hc)
      (Nat.cast_nonneg (α := ℝ) R)
    have g := mul_le_mul_of_nonneg_left (scale_le hb' (by omega : 1 ≤ R) c)
      (pow_nonneg hq.le 4)
    change _ ≤ e * R
    linarith only [f,g]
  intro n N hn hN
  filter_upwards [adequate s (scalePrice β R c * n) R hn,
    adequate s (scalePrice β R c * 1) R hn] with k fk gk
  refine ⟨fk,gk,?_⟩
  intro b σ x sep S T A F J
  obtain ⟨_,_,fl,fr,rest'⟩ := rest n b σ x sep
  have sep' : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hz.2.2.2 _ _ (sep i j h')
  have hS : Continuous S := source_cont _ _ _ _ _ _
  have h₁ : J ≤ F ∧ F ≤ J + 4*e*n := by
    have h₈ := joint_savings hR hM hb' hq ha' he hl hsa c hc b σ x (T 4) hn hN fk
    let f := jointAbs β s a₀ R (4*D) c b σ x
    have ht : s * (f + windowEnergy β s a₀ S blank (T 4)) ≤
        2 * (WilsonLateTilt4D.cost c + 20736) * β * (R : ℝ)^4 * n := by
      have j : s * (f + windowEnergy β s a₀ S blank (T 4)) ≤
          2 * WilsonLateTilt4D.cost c * β * (R : ℝ)^4 * n :=
        torus_absolute hb' sp.le hsa ha' hR hD'.le hM hcap c b σ x sep'
      linarith only [j,show 0 ≤ β * (R:ℝ)^4 * n from
        mul_nonneg (mul_nonneg (zero_le_one.trans hb') (by positivity)) (Nat.cast_nonneg _)]
    exact join_time sp hsa ha' hS blank T h₈ (by unfold f jointAbs; positivity : 0 ≤ f)
      (time_gap c (Nat.cast_nonneg _) sp hsa hk hS blank (T 4) ht)
  have ep : 0 ≤ e*n := mul_nonneg he.le (Nat.cast_nonneg _)
  have en : ε*n = 10*(e*n) := by unfold e; ring
  have h₂ : A ≤ F + e*n := fr
  refine ⟨?_,?_,h₁.1,?_,h₁.1.trans fl,?_,?_⟩
  · intro a w h₀' hw hw' ht
    exact (small_window hR hb' ha' c hc hS blank (T 4) (Nat.cast_nonneg _)
      (torus_range β hR hM c b σ x) h₀' hw hw' ht).trans
        (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _))
  · exact off_time hR hb' he c hS blank (joined x R) (4*D)
      (fun _ _ hi hj ↦ joint_bridge β hR c b σ x sep' hi hj)
      (torus_range β hR hM c b σ x) sp (hsa.trans ha')
  · linarith only [h₁.2,ep,en]
  · linarith only [h₁.2,ep,en,h₂]
  intro u v hu hv E hE Y Z Ls U B C W
  obtain ⟨_,_,ul,ur,cl,cr⟩ := rest' u v hu hv E hE
  have each (j : Fin n) :
      lastBand β q s (Z j) (u j) (Ls j) N k ≤ outstanding β q R (Z j) (u j) (Ls j) ∧
      outstanding β q R (Z j) (u j) (Ls j) ≤ lastBand β q s (Z j) (u j) (Ls j) N k + 4*e := by
    have cont : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    have hf : ∀ l ∈ Ls j 4, u j l = none := by
      rw [show Ls j 4 = rim (x j) R (4 * D) by ext; simp [Ls,nearPair,rim]]
      exact (held_free β hR c (b j) (σ j) (x j) (hu j) (hv j) hD').1
    have ht := savings hR hb' hq ha' hl hsa he c hc cont (u j) (Ls j 4) hf
      (le_refl (1:ℝ)) (fun V V' ↦ by
        rw [mul_one]
        exact one_range β hR hM c (b j) (σ j) (x j) (hu j) (hv j) V V') hn hN gk
    let f := mixedAbs β s a₀ R (4*D) c (b j) (σ j) (x j) (u j) (v j)
    have h₉ : s * (f + windowEnergy β s a₀ (Z j) (u j) (Ls j 4)) ≤
        2 * (WilsonLateTilt4D.cost c + 20736) * β * (R : ℝ)^4 * 1 := by
      rw [mul_one,show Ls j 4 = rim (x j) R (4 * D) by ext; simp [Ls,nearPair,rim]]
      exact held_absolute hb' sp.le hsa ha' hR hD'.le hM hcap c (b j) (σ j)
        (x j) (hu j) (hv j)
    have g := join_time sp hsa ha' cont (u j) (Ls j) ht
      (by unfold f mixedAbs; positivity : 0 ≤ f)
      (time_gap c zero_le_one sp hsa hk cont (u j) (Ls j 4) h₉)
    rwa [mul_one] at g
  have h₆ : W ≤ U := Finset.sum_le_sum fun j _ ↦ (each j).1
  have h₇ : U ≤ W + 4*e*n := by
    have g := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (each j).2
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_comm (n : ℝ)] at g
    exact g
  have r₁ : B ≤ U + e*n := ur
  have r₂ : U ≤ 3 / 2 * C + e*n := cl
  have r₃ : C ≤ 3 / 2 * U + e*n := cr
  refine ⟨?_,?_,fun j ↦ ⟨(each j).1,(each j).2.trans (add_le_add le_rfl
    (by unfold e; linarith))⟩,h₆,?_,h₆.trans ul,?_,?_,?_⟩
  · intro j a w h₀' hw hw' ht
    have cont : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    have p := small_window hR hb' ha' c hc cont (u j) (Ls j 4) zero_le_one
      (fun V V' ↦ by
        rw [mul_one]
        exact one_range β hR hM c (b j) (σ j) (x j) (hu j) (hv j) V V')
      h₀' hw hw' (by rw [mul_one]; exact ht)
    rw [mul_one] at p
    exact p.trans hs'
  · intro j
    have cont : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    have hfit := off_time (q := q) hR hb' he c cont (u j) (rim (x j) R) (4*D)
      (fun _ _ hi hj ↦ held_bridge β hR c (b j) (σ j) (x j) (hu j) (hv j) hi hj)
      (z := 1) (fun V V' ↦ by
        rw [mul_one]
        exact one_range β hR hM c (b j) (σ j) (x j) (hu j) (hv j) V V') sp (hsa.trans ha')
    rw [mul_one] at hfit
    rw [show Ls j 4 = rim (x j) R (4 * D) by ext; simp [Ls,nearPair,rim]]
    exact hfit
  · linarith only [h₇,ep,en]
  · linarith only [h₇,ep,en,r₁]
  · linarith only [h₆,ep,en,r₂]
  linarith only [h₇,ep,en,r₃]

/-- A bound on the signed outer current from above, on the full original
mixed clock. The omitted term below is not replaced by its absolute value.
Its integral is the conditional variance of the exterior change. -/
theorem outer_current {β q a w : ℝ} (hb : 1 ≤ β) (ha : 0 ≤ a)
    (haw : a ≤ w) (hw : w ≤ 1) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (hM : R / 2 < M) (ha' : cutoff β q R ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    let Z := edge β u v
    let L₀ := ∫ t in a..w, debitAt β Y u Z (outward R d x) t
    let I := windowEnergy β a w Y u (rim x R d)
    let F := heldCore β a w R d c b σ x u v
    let E := heldEdge β a w R d c b σ x u v
    I = F + E ∧ 0 ≤ L₀ ∧ E + L₀ = rise β a w Y u Z ∧
    |q^4 * (I - (F - L₀))| ≤ 20736 / (β * R) ∧
    q^4 * I ≤ q^4 * F + 20736 / (β * R) := by
  intro Y Z L₀ I F E
  have hβ := zero_lt_one.trans_le hb
  have hR : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have he : Continuous Z := edge_cont _ _ _
  have h := account β ha haw hw hy he (held_reads β hr hd c b σ x hu hv).2
  have f : I = F + E := held_net β ha haw hw hr hd c b σ x hu hv
  have g : E = rise β a w Y u Z - L₀ := h.1
  have gn : E ≤ rise β a w Y u Z := h.2
  have gl : 0 ≤ L₀ := by linarith only [g,gn]
  have step (s t : ℝ) :
      average β s Y u Z - average β t Y u Z ≤ 20736 * β * (R:ℝ)^3 := by
    have z (V : Ω) := held_center_cost β u (tilt_cont t hy)
      (fun _ ↦ Real.exp_pos _) he (WilsonInnerRecord4D.edge_range β hr hM hu hv) V
    have e := ordered_mean β s hy u (f := fun V ↦ Z V - average β t Y u Z)
      (g := fun _ ↦ 20736 * |β| * (R:ℝ)^3)
      (he.sub continuous_const) continuous_const
      (fun V ↦ le_trans (le_abs_self _) (z V))
    rw [avg_sub β s hy u he continuous_const,
      mean_on_fiber β s hy u (fun _ ↦ average β t Y u Z) _ (fun _ ↦ rfl),
      mean_on_fiber β s hy u (fun _ ↦ 20736 * |β| * (R:ℝ)^3) _ (fun _ ↦ rfl),abs_of_pos hβ] at e
    exact e
  have l : |rise β a w Y u Z| ≤ 20736 * β * (R:ℝ)^3 :=
    abs_le.mpr ⟨by unfold WilsonDirectCurrent4D.rise; linarith only [step a w],step w a⟩
  have p : |q^4 * (I - (F - L₀))| ≤ 20736 / (β * R) := by
    rw [f,g,show F + (rise β a w Y u Z - L₀) - (F - L₀) = rise β a w Y u Z by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ q^4)]
    refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ q^4)).trans ?_
    apply (le_div_iff₀ (by positivity : 0 < β * R)).mpr
    exact (show q^4 * (20736 * β * (R:ℝ)^3) * (β * R) = 20736 * cutoff β q R by
      unfold cutoff;ring).le.trans (mul_le_of_le_one_right (by norm_num) ha')
  refine ⟨f,gl,by linarith only [g],p,?_⟩
  linarith only [(abs_le.mp p).2,mul_nonneg (by positivity : 0 ≤ q^4) gl]

/-- At zero schedule remainder a factor of the whole initial duration
still does not pay the squared range estimate, already for a single
origin. This lower bound concerns only the proposed upper price. -/
theorem range_price (P : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let l := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup (2*l) (fun _ ↦ 0) m
    let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let H := scalePrice β R (fun _ ↦ 1)
    let Z := P^4 * (1 + ((m : ℝ) * Real.log 2)/10)
    Z^2 * (R:ℝ)^4 ≤ q^4 * cutoff β q R * H^2 := by
  let l := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  have hp : 0 < l :=
    (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have hb := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup (β_cross := 2*l) (δβ := fun _ ↦ 0)
      le_rfl (fun _ ↦ neg_nonpos.mpr hp.le)).2.2
  filter_upwards [comparison_prices P,hb.eventually (eventually_ge_atTop 1)] with m h h₁
  intro l' β R q H Z
  have hβ : 1 ≤ β := h₁
  have hz : 0 ≤ Z := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold Z
    positivity
  have hH : (R : ℝ)^5 ≤ H := by
    unfold H scalePrice
    norm_num
    linarith only [show (0 : ℝ) ≤ (R:ℝ)^5 by positivity,
      show (0 : ℝ) ≤ |β| * (R:ℝ)^3 by positivity]
  have he : Z ≤ β * (q^4 * H) := by
    have h₂ : Z ≤ q^4 * (R:ℝ)^5 := h.1
    exact (h₂.trans (mul_le_mul_of_nonneg_left hH (by positivity))).trans
      (le_mul_of_one_le_left (mul_nonneg (by positivity) (le_trans (by positivity) hH)) hβ)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz he 2)
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)).trans_eq (by unfold cutoff;ring)

end
end Aperanton.WilsonFifthTime4D
