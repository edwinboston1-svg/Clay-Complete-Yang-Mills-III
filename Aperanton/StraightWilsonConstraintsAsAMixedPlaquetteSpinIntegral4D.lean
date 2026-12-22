import Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D
import Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D

/-!
# The identity-winding Wilson integral in site variables

With the ordered products on all straight lines fixed to the identity, each
directional field is a difference of site variables along its lines. Product
Haar measure in the site variables gives precisely the restricted integral.
A common right rotation fixes one of the four frames to one. Each plaquette
then involves one relative field at four sites.

The signed comparison of the resulting spin integrals is taken at the
original Wilson coupling in the two original volumes.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D
open Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D
  (measurePreserving_skewRightMul_pi)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

namespace Aperanton.StraightWilsonConstraintsAsAMixedPlaquetteSpinIntegral4D

local notation "G" => SU2Group

private lemma cInt {X : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Frames

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "Ω" => linkHaar4D G N
local notation "D" => winding N

def nextFrame (g : X) (e : Link4D N) := g (shiftSite4D e.1 e.2, e.2)

def flow (g U : X) := g⁻¹ * U * nextFrame g

def gradient (g : X) := g⁻¹ * nextFrame g

omit [∀ i, NeZero (N i)] in
theorem nextFrame_cont : Continuous (nextFrame (N := N)) :=
  continuous_pi fun _ ↦ continuous_apply _

omit [∀ i, NeZero (N i)] in
theorem gradient_cont : Continuous (gradient (N := N)) :=
  continuous_inv.mul nextFrame_cont

omit [∀ i, NeZero (N i)] in
theorem flow_cont : Continuous (Function.uncurry (flow (N := N))) :=
  (continuous_fst.inv.mul continuous_snd).mul (nextFrame_cont.comp continuous_fst)

omit [∀ i, NeZero (N i)] in
theorem flow_gradient (g h : X) : flow g (gradient h) = gradient (h * g) := by
  have he : nextFrame (h * g) = nextFrame h * nextFrame g := rfl
  rw [flow, gradient, gradient, he, mul_inv_rev]
  group

omit [∀ i, NeZero (N i)] in
theorem axis_flow (g U : X) (i : Fin 4) (x : Site4D N) (n : ℕ) :
    axisPathHolonomy (flow g U) i n x =
      (g (x, i))⁻¹ * axisPathHolonomy U i n x * g (iterShiftSite i n x, i) := by
  induction n with
  | zero => simp [axisPathHolonomy, iterShiftSite]
  | succ n ih =>
    rw [axisPathHolonomy, axisPathHolonomy, ih]
    simp only [flow, Pi.mul_apply, Pi.inv_apply, nextFrame, iterShiftSite]
    group

omit [∀ i, NeZero (N i)] in
theorem full_shift (i : Fin 4) (x : Site4D N) : iterShiftSite i (N i) x = x := by
  funext a
  by_cases h : a = i
  · subst a
    rw [iterShiftSite_self, ZMod.natCast_self, add_zero]
  exact iterShiftSite_of_ne h _ _

omit [∀ i, NeZero (N i)] in
theorem read_flow (g U : X) (p : Origins N) :
    read D (flow g U) p = (g p.val)⁻¹ * read D U p * g p.val := by
  change axisPathHolonomy (flow g U) p.val.2 (N p.val.2) p.val.1 =
    (g p.val)⁻¹ * axisPathHolonomy U p.val.2 (N p.val.2) p.val.1 * g p.val
  rw [axis_flow, full_shift]

theorem close_flow (g U : X) :
    prescribe D (flow g U) 1 = flow g (prescribe D U 1) := by
  have hl (p : Origins N) : 0 < (D).len p := NeZero.pos (N p.val.2)
  funext e
  by_cases h : ∃ p, first D p = e
  · obtain ⟨p, rfl⟩ := h
    have hx : first D p = p.val := rfl
    simp only [prescribe, flow, Pi.mul_apply, insertAt_first D hl, Pi.inv_apply,
      one_mul]
    have he : read D (g⁻¹ * U * nextFrame g) p = (g p.val)⁻¹ * read D U p * g p.val :=
      read_flow g U p
    rw [he, hx]
    group
  · simp only [prescribe, flow, Pi.mul_apply, insertAt, dite_eq_right h, one_mul]

def origin (x : Site4D N) (i : Fin 4) := Function.update x i 0

def primitive (U : X) (e : Link4D N) :=
  axisPathHolonomy U e.2 (e.1 e.2).val (origin e.1 e.2)

theorem reach (x : Site4D N) (i : Fin 4) :
    iterShiftSite i (x i).val (origin x i) = x := by
  funext a
  by_cases h : a = i
  · subst a
    rw [iterShiftSite_self, origin, Function.update_self, zero_add, ZMod.natCast_zmod_val]
  rw [iterShiftSite_of_ne h, origin, Function.update_of_ne h]

theorem primitive_next (U : X) (hu : read D U = 1) (x : Site4D N) (i : Fin 4) :
    primitive U (shiftSite4D x i, i) = primitive U (x, i) * U (x, i) := by
  have he : origin (shiftSite4D x i) i = origin x i := by
    rw [origin, shiftSite4D, Function.update_idem, origin]
  have h₁ : primitive U (x, i) * U (x, i) =
      axisPathHolonomy U i ((x i).val + 1) (origin x i) := by
    rw [axisPathHolonomy, reach]
    rfl
  rw [h₁]
  change axisPathHolonomy U i ((shiftSite4D x i) i).val (origin (shiftSite4D x i) i) = _
  rw [he, shiftSite4D, Function.update_self]
  have hc : x i + 1 = (↑((x i).val + 1 : ℕ) : ZMod (N i)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hc]
  have hx := ZMod.val_lt (x i)
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hx) with h | h
  · rw [ZMod.val_natCast_of_lt h]
  · change (x i).val + 1 = N i at h
    rw [h, ZMod.natCast_self, ZMod.val_zero, axisPathHolonomy]
    let p : Origins N := ⟨(origin x i, i), Function.update_self _ _ _⟩
    exact (congrFun hu p).symm

theorem gradient_primitive (U : X) (hu : read D U = 1) : gradient (primitive U) = U := by
  funext e
  obtain ⟨x, i⟩ := e
  change (primitive U (x, i))⁻¹ * primitive U (shiftSite4D x i, i) = U (x, i)
  rw [primitive_next U hu, inv_mul_cancel_left]

theorem gradient_range (U : X) : (∃ g, gradient g = U) ↔ read D U = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    have he : gradient g = flow g 1 := by rw [flow, mul_one, gradient]
    rw [he]
    funext p
    have ha (n : ℕ) : axisPathHolonomy (1 : X) p.val.2 n p.val.1 = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [axisPathHolonomy, ih, Pi.one_apply, one_mul]
    have h : read D 1 p = 1 := ha _
    rw [read_flow, h, mul_one, inv_mul_cancel, Pi.one_apply]
  · exact fun hu ↦ ⟨primitive U, gradient_primitive U hu⟩

private lemma mean_closed (F : X → ℝ) (g : X) :
    (∫ U, F (flow g (prescribe D U 1)) ∂Ω) = ∫ U, F (prescribe D U 1) ∂Ω := by
  simp_rw [← close_flow]
  let Q := fun U : X ↦ F (prescribe D U 1)
  change (∫ U, Q (g⁻¹ * U * nextFrame g) ∂Ω) = ∫ U, Q U ∂Ω
  unfold linkHaar4D
  exact (integral_mul_left_eq_self (μ := Measure.pi fun _ : Link4D N ↦ probHaar G)
    (fun U ↦ Q (U * nextFrame g)) g⁻¹).trans (integral_mul_right_eq_self Q _)

private lemma mean_orbit (F : X → ℝ) (U : X) :
    (∫ g, F (flow g (prescribe D U 1)) ∂Ω) = ∫ g, F (gradient g) ∂Ω := by
  have hl (p : Origins N) : 0 < (D).len p := NeZero.pos (N p.val.2)
  obtain ⟨h, he⟩ := (gradient_range _).mpr (prescribed D hl U 1)
  rw [← he]
  simp_rw [flow_gradient]
  unfold linkHaar4D
  exact integral_mul_left_eq_self (fun g ↦ F (gradient g)) h

private lemma avg {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {f : Z → Z → ℝ} (hc : Continuous (Function.uncurry f))
    {a b : ℝ} (ha : ∀ u, ∫ z, f u z ∂ν = a) (hb : ∀ z, ∫ u, f u z ∂ν = b) : a = b := by
  have h := integral_integral_swap (μ := ν) (ν := ν) (f := f) (cInt hc)
  simpa only [ha, hb, integral_const, probReal_univ, one_smul] using h

/-- On the identity fibre product Haar in the frames is the exact restricted law. -/
theorem haar_frames {F : X → ℝ} (hf : Continuous F) :
    (∫ U, F (prescribe D U 1) ∂Ω) = ∫ g, F (gradient g) ∂Ω := by
  have hu : Continuous (fun U : X ↦ prescribe D U 1) :=
    ((insertAt_cont D).comp
      ((continuous_const (y := (1 : Origins N → G))).mul (read_cont D).inv)).mul continuous_id'
  refine avg (ν := Ω) (f := fun g U ↦ F (flow g (prescribe D U 1))) ?_
    (mean_closed F) (mean_orbit F)
  have hd : Continuous (fun p : X × X ↦ (p.1, prescribe D p.2 1)) :=
    continuous_fst.prodMk (hu.comp continuous_snd)
  have hflow := (flow_cont (N := N)).comp hd
  exact hf.comp hflow

def temporal (g : X) (x : Site4D N) := g (x, 0)

def static (g : X) (e : Link4D N) := if e.2 = 0 then (1 : G) else g e

def align (g : X) (e : Link4D N) :=
  if e.2 = 0 then (1 : G) else (temporal g e.1)⁻¹

omit [∀ i, NeZero (N i)] in
theorem static_cont : Continuous (static (N := N)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : e.2 = 0
  · simp only [static, ite_eq_left h]
    exact continuous_const
  · simp only [static, ite_eq_right h]
    exact continuous_apply _

omit [∀ i, NeZero (N i)] in
theorem align_cont : Continuous (align (N := N)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : e.2 = 0
  · simp only [align, ite_eq_left h]
    exact continuous_const
  · simp only [align, ite_eq_right h]
    exact (continuous_apply _).inv

theorem shear : MeasurePreserving (fun g : X ↦ g * align g) Ω Ω := by
  refine measurePreserving_skewRightMul_pi (fun e : Link4D N ↦ e.2 = 0) align_cont
    (fun g e h ↦ ite_eq_left h) ?_
  intro g h he
  funext e
  simp only [align, temporal, he (e.1, 0) rfl]

omit [∀ i, NeZero (N i)] in
theorem static_aligned (g : X) (x : Site4D N) (i : Fin 4) :
    static (g * align g) (x, i) = g (x, i) * (temporal g x)⁻¹ := by
  by_cases h : i = 0
  · subst i
    simp [static, temporal]
  · simp only [static, h, ite_false, Pi.mul_apply, align]

omit [∀ i, NeZero (N i)] in
theorem static_gauge (g : X) :
    gradient (static (g * align g)) = gaugeTransform4D (temporal g) (gradient g) := by
  funext e
  obtain ⟨x, i⟩ := e
  simp only [gradient, nextFrame, Pi.inv_apply, Pi.mul_apply, gaugeTransform4D,
    static_aligned]
  group

theorem three_frames {F : X → ℝ} (hf : Continuous F)
    (h : ∀ g U, F (gaugeTransform4D g U) = F U) :
    (∫ U, F (prescribe D U 1) ∂Ω) = ∫ g, F (gradient (static g)) ∂Ω := by
  rw [haar_frames hf]
  have hF : Continuous (fun g : X ↦ F (gradient (static g))) :=
    hf.comp (gradient_cont.comp static_cont)
  have he := integral_map (shear (N := N)).measurable.aemeasurable
    (hF.measurable.aestronglyMeasurable (μ := (Ω).map (fun g : X ↦ g * align g)))
  rw [(shear (N := N)).map_eq] at he
  simp only [static_gauge, h] at he
  exact he.symm

/-- At x the i,j field is the relative orientation of the two frames. -/
def relative (g : X) (i j : Fin 4) (x : Site4D N) := g (x, i) * (g (x, j))⁻¹

def square (q : Site4D N → G) (x : Site4D N) (i j : Fin 4) :=
  q (shiftSite4D x i) * (q (shiftSite4D (shiftSite4D x i) j))⁻¹ *
    q (shiftSite4D x j) * (q x)⁻¹

def spinPlaquette (g : X) (p : Plaquette4D N) :=
  square (relative (static g) p.2.val.1 p.2.val.2) p.1 p.2.val.1 p.2.val.2

omit [∀ i, NeZero (N i)] in
theorem square_eq (g : X) (p : Plaquette4D N) :
    spinPlaquette g p = static g (p.1, p.2.val.1) *
      plaquetteHolonomy4D (gradient (static g)) p * (static g (p.1, p.2.val.1))⁻¹ := by
  obtain ⟨x, ⟨i, j⟩, hij⟩ := p
  change i < j at hij
  simp only [spinPlaquette, square, relative, plaquetteHolonomy4D, gradient,
    Pi.inv_apply, Pi.mul_apply, nextFrame]
  rw [shiftSite4D_comm x (ne_of_lt hij).symm]
  group

omit [∀ i, NeZero (N i)] in
theorem character_square (g : X) (p : Plaquette4D N) :
    chi (spinPlaquette g p) = chi (plaquetteHolonomy4D (gradient (static g)) p) := by
  rw [square_eq]
  exact charPlaq_conj G su2FundRep _ _

def spinWeight (t : ℝ) (g : X) :=
  Real.exp (t * ∑ p : Plaquette4D N, chi (spinPlaquette g p))

theorem spinWeight_eq (t : ℝ) (g : X) :
    spinWeight t g = wilsonBoltzmann4D chi t (gradient (static g)) := by
  simp only [spinWeight, character_square, wilsonBoltzmann4D, wilsonAction4D]

def spinZ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :=
  ∫ g, spinWeight t g ∂(linkHaar4D G N)

theorem pinnedZ_eq_spinZ (t : ℝ) : pinnedZ D t 1 = spinZ N t := by
  have hf := continuous_wilsonBoltzmann4D G (N := N) (continuous_charPlaq G su2FundRep) t
  have hg := wilsonBoltzmann4D_gauge_invariant (N := N) chi (charPlaq_conj G su2FundRep) t
  rw [pinnedZ, three_frames hf hg, spinZ]
  simp only [spinWeight_eq]

theorem spinZ_pos (t : ℝ) : 0 < spinZ N t := by
  rw [← pinnedZ_eq_spinZ]
  exact pinnedZ_pos D _ _

theorem spinZ_log {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (hn : ∀ i, 8192 * j ^ 2 ≤ N i) :
    |Real.log (spinZ N t) - Real.log (wilsonPartition4D G chi t N)| ≤
      Fintype.card (Link4D N) * loss j := by
  rw [← pinnedZ_eq_spinZ]
  exact all_windings_log N t hj ht hn _

open Aperanton.Ekpyrosis
open Aperanton.SU2HotWitness (Dmat Dmat_entry00 Dmat_entry10 rho rho_nonneg)
open Aperanton.HotOrbitAndSoftBlock4D (su2_conj_Dmat_arccos)

private lemma rho_zero_iff (x : G) : rho x = 0 ↔ x = 1 := by
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := su2_conj_Dmat_arccos x
    have he : chi x = 2 := by
      change 2 - chi x = 0 at hx
      exact (sub_eq_zero.mp hx).symm
    have hd : Dmat 0 = 1 := by
      rw [su2_eq_iff_col0, Dmat_entry00, Dmat_entry10]
      simp
    change u⁻¹ * x * u = Dmat (Real.arccos (chi x / 2)) at hu
    rw [he, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.arccos_one, hd] at hu
    calc
      x = u * (u⁻¹ * x * u) * u⁻¹ := by group
      _ = 1 := by rw [hu, mul_one, mul_inv_cancel]
  · rintro rfl
    change 2 - chi 1 = 0
    exact sub_eq_zero.mpr Aperanton.CentreFluxSU2Sectors4D.charPlaq_one.symm

omit [∀ i, NeZero (N i)] in
private lemma path_eq (U : X) (i : Fin 4) (n : ℕ) (x : Site4D N) :
    axisPath U i n x = axisPathHolonomy U i n x := by
  have hs (r : ℕ) : shiftN x i r = iterShiftSite i r x := by
    induction r with
    | zero => rw [shiftN_zero, iterShiftSite]
    | succ r ih => rw [shiftN_succ, ih, iterShiftSite]
  induction n with
  | zero => rfl
  | succ n ih => rw [axisPath, axisPathHolonomy, hs, ih]

theorem flat_pure {U : X} (hu : read D U = 1)
    (hf : ∀ p, plaquetteHolonomy4D U p = 1) :
    ∃ a : Site4D N → G, U = gaugeTransform4D a 1 := by
  let C : FlatConfig4D G N := ⟨U, (mem_flatConfig4D_iff_plaquetteHolonomy_one U).mpr hf⟩
  have hh (i : Fin 4) : (holonomyQuad C).val i = 1 := by
    change axisPath U i (N i) 0 = 1
    rw [path_eq]
    exact congrFun hu (⟨(0, i), rfl⟩ : Origins N)
  refine ⟨fun x ↦ (treePath U x)⁻¹, ?_⟩
  funext e
  obtain ⟨x, i⟩ := e
  have h := treePath_mul_link C x i
  have hz : cutConn (holonomyQuad C) (x, i) = 1 := by simp [cutConn, hh]
  rw [hz, one_mul] at h
  change treePath U x * U (x, i) = treePath U (shiftSite4D x i) at h
  simp only [gaugeTransform4D, Pi.one_apply, inv_inv, mul_one, ← h, inv_mul_cancel_left]

def cost (g : X) := ∑ p : Plaquette4D N, rho (spinPlaquette g p)

theorem cost_nonneg (g : X) : 0 ≤ cost g := sum_nonneg fun _ _ ↦ rho_nonneg _

theorem cost_zero (g : X) : cost g = 0 ↔
    ∃ a : Site4D N → G, (∀ x, a (shiftSite4D x 0) = a x) ∧
      gradient (static g) = gaugeTransform4D a 1 := by
  have hp (p : Plaquette4D N) : rho (spinPlaquette g p) = 0 ↔
      plaquetteHolonomy4D (gradient (static g)) p = 1 := by
    change 2 - chi (spinPlaquette g p) = 0 ↔ _
    rw [character_square]
    exact rho_zero_iff _
  unfold cost
  simp only [Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ ↦ rho_nonneg (spinPlaquette g p)), Finset.mem_univ, forall_const, hp]
  constructor
  · intro h
    have hu := (gradient_range _).mp ⟨static g, rfl⟩
    obtain ⟨a, ha⟩ := flat_pure hu h
    refine ⟨a, fun x ↦ ?_, ha⟩
    have he := congrFun ha (x, 0)
    simp only [gradient, Pi.mul_apply, Pi.inv_apply, nextFrame, static, ↓reduceIte, inv_one,
      gaugeTransform4D, Pi.one_apply, mul_one] at he
    exact (mul_inv_eq_one.mp he.symm).symm
  · rintro ⟨a, -, ha⟩ p
    rw [ha, plaquetteHolonomy4D_gaugeTransform]
    simp [plaquetteHolonomy4D]

theorem spinWeight_cost (t : ℝ) (g : X) :
    spinWeight t g = Real.exp (t * (Fintype.card (Plaquette4D N) * 2 - cost g)) := by
  simp only [spinWeight, cost, rho, chi, Finset.sum_sub_distrib, Finset.sum_const,
    card_univ, nsmul_eq_mul, sub_sub_cancel]

theorem spinWeight_max_iff {t : ℝ} (ht : 0 < t) (g : X) :
    spinWeight t g = Real.exp (t * (Fintype.card (Plaquette4D N) * 2)) ↔
    ∃ a : Site4D N → G, (∀ x, a (shiftSite4D x 0) = a x) ∧
      gradient (static g) = gaugeTransform4D a 1 := by
  rw [spinWeight_cost, Real.exp_eq_exp, mul_right_inj' ht.ne', sub_eq_self, cost_zero]

end Frames

section Comparison

variable (M : ℕ) [NeZero M]
local notation:max "L" j:max => (2 ^ (j : ℕ) * M)

def spinComparison (t : ℝ) (j : ℕ) :=
  2 * Real.log (spinZ (boxHalf4D (L j)) t) - Real.log (spinZ (boxFull4D (L j)) t)

theorem spinComparison_eq (t : ℝ) (j : ℕ) : spinComparison M t j = comparison M t j 1 1 := by
  rw [spinComparison, comparison, pinnedZ_eq_spinZ, pinnedZ_eq_spinZ]

theorem spin_error {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    |spinComparison M t j - swapDefect4D G su2GaugeCarrier.wilsonPlaq t (L j)| ≤ price M j := by
  rw [spinComparison_eq]
  exact zero_winding_bound M hj ht

theorem low_of_spin {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (he : matrixError M j ≤ 1 / 10000) (hp : price M j ≤ 1 / 10000)
    (h : spinComparison M t j ≤ 1 / 50) : lowTrace M j t ≤ 1 + 1 / 94 := by
  rw [spinComparison_eq] at h
  exact low_of_fibre M hj ht he hp h

end Comparison

end Aperanton.StraightWilsonConstraintsAsAMixedPlaquetteSpinIntegral4D
