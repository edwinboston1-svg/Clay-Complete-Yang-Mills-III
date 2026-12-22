import Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D

/-!
# One Wilson mode tested by all centered transport observations

Fix a bundle of long straight paths at each spatial link. These bundles
can overlap or coincide. If the retained bound fails, one excited mode
in the thermal cluster has small total squared correlation against every
choice of normalized tests, one for each bundle, with arbitrary data on
the links exterior to that bundle. The mode is selected before the tests.

The key estimate allows each Gram label to use a different test in the
same observation space, with no orthogonality or Bessel hypothesis.
Combine them with the relative eigenwaves on a second copy of the slice.
The signed prediction bound holds at every point of that second copy.
The eigenwaves separate the labels exactly when integrating it out.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (packet packet_cont packet_norm packet_inner mean)
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound localError)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)
open Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D
  (weight mass weight_cont mass_nonneg mass_linear pairing_swap pairing_linear
    component component_nn)
open Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D
  (power column column_cont column_nn column_test paired norm_column
    column_trace thermal_value Suppressed all_weights)

namespace Aperanton.ACommonWilsonModeForAllExteriorTransportTests4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Diagonal

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
local notation "X" => Config S
local notation "B" => Modes S k
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "u" => relative S t k b
local notation "P" => mean S t k b
local notation "q" =>
  Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing S t k b
local notation "m" => mass S t k b
local notation "w" => weight S t k b
local notation "H" => column S t k b
local notation "a" => power S t k
local notation "μS" => sliceHaar3D G S

theorem mass_swap {F : X → X → ℝ} (hf : Continuous (Function.uncurry F)) :
    m (fun x ↦ m (F x)) = m (fun y ↦ m (fun x ↦ F x y)) := by
  let T := fun x y ↦ w x * (w y * F x y)
  have hw := weight_cont S t k b
  have hi : Integrable (Function.uncurry T) ((μS).prod μS) :=
    cInt ((hw.comp continuous_fst).mul ((hw.comp continuous_snd).mul hf))
  unfold mass
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_left_comm _ _ _))

theorem mass_cont {F : X → X → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (fun x ↦ m (F x)) :=
  continuous_integral_compact μS _ (((weight_cont S t k b).comp continuous_snd).mul hf)

theorem coordinate (ht : 0 ≤ t) (hb : E b = Λ) (v : B → ℝ) (i : B) :
    q (u i) (packet S t k b v) = v i * E i := by
  classical
  let e := fun l : B ↦ if l = i then (1 : ℝ) else 0
  have he : packet S t k b e = u i := by
    funext x
    simp [packet, e]
  rw [← he]
  unfold Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing mass weight
  rw [packet_inner S t k ht hb]
  simp [e]

def synthesis (c : B → ℝ) (f : B → X → ℝ) (x y : X) :=
  ∑ i, c i * u i x * f i y

local notation "T" => synthesis S t k b

theorem synthesis_cont (ht : 0 ≤ t) (hb : E b = Λ)
    (c : B → ℝ) {f : B → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (Function.uncurry (T c f)) :=
  continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul ((relative_cont S t k ht hb i).comp continuous_fst)).mul
      ((hf i).comp continuous_snd)

theorem synthesis_norm (ht : 0 ≤ t) (hb : E b = Λ)
    (c : B → ℝ) {f : B → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    m (fun x ↦ m (fun y ↦ T c f x y ^ 2)) =
      ∑ i, c i ^ 2 * E i * m (fun y ↦ f i y ^ 2) := by
  have hv (y : X) : m (fun x ↦ T c f x y ^ 2) =
      ∑ i, c i ^ 2 * E i * f i y ^ 2 := by
    have he (x : X) : T c f x y = packet S t k b (fun i ↦ c i * f i y) x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _
    simp_rw [he]
    unfold mass weight
    rw [packet_norm S t k ht hb]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mass_swap S t k b (F := fun x y ↦ T c f x y ^ 2)
    (by exact (synthesis_cont S t k b ht hb c hf).pow 2)]
  simp_rw [hv]
  exact mass_linear S t k b (F := fun i y ↦ f i y ^ 2) (fun i ↦ (hf i).pow 2) _

theorem synthesis_pair (ht : 0 ≤ t) (hb : E b = Λ)
    (c : B → ℝ) {f : B → X → ℝ} (hf : ∀ i, Continuous (f i)) (n : ℕ) :
    m (fun x ↦ q (T c f x) (H n x)) =
      ∑ i, c i * (a n i * q (f i) (u i) * E i) := by
  let v := fun i r ↦ a n r * q (f i) (u r)
  have he (x : X) : q (T c f x) (H n x) =
      ∑ i, c i * (u i x * packet S t k b (v i) x) := by
    rw [pairing_swap S t k b]
    unfold synthesis
    rw [pairing_linear S t k b (column_cont S t k b ht hb n x) hf]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pairing_swap S t k b (H n x), paired S t k b ht hb (hf i), mul_assoc]
  simp_rw [he]
  rw [mass_linear S t k b (F := fun i x ↦ u i x * packet S t k b (v i) x)
    (fun i ↦ (relative_cont S t k ht hb i).mul (packet_cont S t k ht hb (v i)))]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) (coordinate S t k b ht hb _ _)

end Diagonal

section Independent

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
local notation "X" => Config S
local notation "B" => Modes S k
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "u" => relative S t k b
local notation "P" => mean S t k b
local notation "q" =>
  Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing S t k b
local notation "m" => mass S t k b
local notation "w" => weight S t k b
local notation "H" => column S t k b
local notation "a" => power S t k
local notation "μS" => sliceHaar3D G S
local notation "T" => synthesis S t k b

theorem young (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ}
    (hf : Continuous f) {d : ℝ} (hd : ∀ x, P f x ≤ d * P (fun y ↦ |f y|) x)
    (n : ℕ) (x : X) :
    2 * Λ * q f (H (n + 1) x) ≤
      m (fun y ↦ f y ^ 2) + (Λ * d) ^ 2 * m (fun y ↦ H (n + 1) x y ^ 2) := by
  have hp := gramTopEig_pos G R ht S k
  have hz := column_cont S t k b ht hb (n + 1) x
  have hw := weight_cont S t k b
  refine (mul_le_mul_of_nonneg_left (column_test S t k b ht hb hf hd n x)
    (by positivity : 0 ≤ 2 * Λ)).trans ?_
  unfold Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing mass
  have h₀ := cInt (μ := μS) (hw.mul (hf.pow 2))
  have h₁ := (cInt (μ := μS) (hw.mul (hz.pow 2))).const_mul ((Λ * d) ^ 2)
  have h₂ := ((cInt (μ := μS) (hw.mul (hf.abs.mul hz))).const_mul d).const_mul (2 * Λ)
  erw [← integral_const_mul d, ← integral_const_mul (2 * Λ), ← integral_const_mul,
    ← integral_add h₀ h₁]
  refine integral_mono h₂ (h₀.add h₁) fun y ↦ ?_
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  have ht' := mul_nonneg (show 0 ≤ w y from sq_nonneg _)
    (sq_nonneg (|f y| - Λ * d * H (n + 1) x y))
  rw [sub_sq, sq_abs] at ht'
  linarith only [ht']

theorem mass_young {F U : X → X → ℝ} (hf : Continuous (Function.uncurry F))
    (hu : Continuous (Function.uncurry U)) (C D : ℝ)
    (h : ∀ x, C * q (F x) (U x) ≤ m (fun y ↦ F x y ^ 2) + D * m (fun y ↦ U x y ^ 2)) :
    C * m (fun x ↦ q (F x) (U x)) ≤
      m (fun x ↦ m (fun y ↦ F x y ^ 2)) + D * m (fun x ↦ m (fun y ↦ U x y ^ 2)) := by
  let A := fun x ↦ m (fun y ↦ F x y ^ 2)
  let B' := fun x ↦ m (fun y ↦ U x y ^ 2)
  let W := fun x ↦ q (F x) (U x)
  have hw := weight_cont S t k b
  have ha : Integrable (fun x ↦ w x * A x) μS :=
    cInt (hw.mul (mass_cont S t k b (F := fun x y ↦ F x y ^ 2) (by exact hf.pow 2)))
  have hb' : Integrable (fun x ↦ w x * B' x) μS :=
    cInt (hw.mul (mass_cont S t k b (F := fun x y ↦ U x y ^ 2) (by exact hu.pow 2)))
  have he : Integrable (fun x ↦ w x * W x) μS :=
    cInt (hw.mul (mass_cont S t k b (F := fun x y ↦ F x y * U x y) (hf.mul hu)))
  change C * (∫ x, w x * W x ∂μS) ≤ (∫ x, w x * A x ∂μS) + D * ∫ x, w x * B' x ∂μS
  rw [← integral_const_mul C, ← integral_const_mul D, ← integral_add ha (hb'.const_mul D)]
  refine integral_mono (he.const_mul C) (ha.add (hb'.const_mul D)) fun x ↦ ?_
  dsimp only
  rw [mul_left_comm C, mul_left_comm D, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

theorem integrated_young (ht : 0 ≤ t) (hb : E b = Λ)
    {f : B → X → ℝ} (hf : ∀ i, Continuous (f i)) {d : ℝ}
    (hd : Suppressed S t k b f d) (c : B → ℝ) (n : ℕ) :
    2 * Λ * (∑ i, c i * (a (n + 1) i * q (f i) (u i) * E i)) ≤
      (∑ i, c i ^ 2 * E i * m (fun y ↦ f i y ^ 2)) +
      (Λ * d) ^ 2 * (Λ ^ 2 * ∑ i, a (2 * (n + 2)) i) := by
  have hv := synthesis_cont S t k b ht hb c hf
  have hu : Continuous (Function.uncurry (H (n + 1))) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_const.mul ((relative_cont S t k ht hb i).comp continuous_fst)).mul
        ((relative_cont S t k ht hb i).comp continuous_snd)
  rw [← synthesis_pair S t k b ht hb c hf, ← synthesis_norm S t k b ht hb c hf,
    ← column_trace S t k b ht hb (n + 1)]
  refine mass_young S t k b hv hu _ _ fun x ↦ ?_
  have hd' : ∀ y, P (T c f x) y ≤ d * P (fun z ↦ |T c f x z|) y :=
    hd (fun i ↦ c i * u i x)
  exact young S t k b ht hb
    (hv.comp (continuous_const.prodMk continuous_id')) hd' n x

def overlap (f : X → ℝ) (i : B) := component S t k b f i / Λ

theorem overlap_nn (ht : 0 ≤ t) (f : X → ℝ) (i : B) :
    0 ≤ overlap S t k b f i :=
  div_nonneg (component_nn S t k b f i) (gramTopEig_pos G R ht S k).le

theorem independent (ht : 0 ≤ t) (hb : E b = Λ)
    {f : B → X → ℝ} (hf : ∀ i, Continuous (f i))
    (hm : ∀ i, m (fun y ↦ f i y ^ 2) ≤ Λ)
    {d : ℝ} (hd : Suppressed S t k b f d) (n : ℕ) :
    ∑ i, a (2 * (n + 2)) i * overlap S t k b (f i) i ≤
      d ^ 2 * ∑ i, a (2 * (n + 2)) i := by
  let c := fun i ↦ a (n + 1) i * q (f i) (u i)
  let A := ∑ i, c i ^ 2 * E i
  have hp := gramTopEig_pos G R ht S k
  have hl : (∑ i, c i ^ 2 * E i * m (fun y ↦ f i y ^ 2)) ≤ A * Λ := by
    unfold A
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i)
      (mul_nonneg (sq_nonneg _) (gramEig_nonneg G S R t k i))
  have hu := integrated_young S t k b ht hb hf hd c n
  have he (i : B) : c i * (a (n + 1) i * q (f i) (u i) * E i) = c i ^ 2 * E i := by
    change c i * (c i * E i) = _
    rw [← mul_assoc, sq]
  simp_rw [he] at hu
  have hA : A ≤ Λ ^ 3 * (d ^ 2 * ∑ i, a (2 * (n + 2)) i) := by
    apply le_of_mul_le_mul_left _ hp
    change 2 * Λ * A ≤ _ at hu
    linarith only [hu, hl]
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  refine le_trans (le_of_eq ?_) hA
  unfold A
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq := thermal_value S t k ht (n + 1) i
  have ha : Λ ^ 3 * (a (2 * (n + 2)) i * overlap S t k b (f i) i) =
      (Λ ^ 2 * a (2 * (n + 2)) i) * Λ * overlap S t k b (f i) i := by ring
  rw [ha, ← hq, overlap, component]
  unfold c
  by_cases h : E i = 0
  · simp [h]
  field_simp

end Independent

section Count

open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D (loss)

def discount (B j : ℕ) := 264 * (B : ℝ) ^ 3 * Real.exp (j * (-7 / 6 : ℝ))

variable {I : Type} [Fintype I]

theorem by_volume (B : ℕ) [NeZero B] (j : ℕ)
    (D : Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle
      (cons4 3 (space (2 ^ j * B))) I) (hl : ∀ p, 0 < D.len p) :
    charge j (space (2 ^ j * B)) I ≤ discount B j := by
  have he : loss j ≤ 2 * Real.exp (j * (-7 / 6 : ℝ) - 3 * j * Real.log 2) := by
    unfold loss
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) j), Nat.cast_nonneg (α := ℝ) j]
  have hp : localError j ≤ Real.exp (j * (-7 / 6 : ℝ) - 3 * j * Real.log 2) / 2 := by
    unfold localError
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) j), Nat.cast_nonneg (α := ℝ) j]
  apply (volume_charge _ D hl j).trans
  have hr := add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 12))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 18))
  have hf : 0 ≤ ∏ i, (space (2 ^ j * B) i : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left hr hf).trans_eq ?_
  simp only [space, prod_const, card_univ, Fintype.card_fin, discount]
  have h₃ (x : ℝ) : Real.exp (3 * x) = Real.exp x ^ 3 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul x 3
  rw [Real.exp_sub, mul_assoc (3 : ℝ), h₃, Real.exp_nat_mul (Real.log 2) j,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  push_cast
  field_simp
  ring

def total (B j : ℕ) := 24 * (2 * 264 : ℝ) ^ 2 * (B : ℝ) ^ 9 *
  Real.exp (j * (3 * Real.log 2 - 7 / 3))

theorem total_nonneg (B j : ℕ) : 0 ≤ total B j := by unfold total; positivity

theorem total_summable (B : ℕ) : Summable (total B) := by
  have hs : 3 * Real.log 2 - 7 / 3 < 0 := by linarith only [Real.log_two_lt_d9]
  exact (Real.summable_exp_nat_mul_iff.mpr hs).mul_left _

theorem total_eq (B : ℕ) [NeZero B] (j : ℕ) :
    (Fintype.card (Link3D (space (2 ^ j * B))) : ℝ) * (2 * discount B j) ^ 2 = total B j := by
  have hm : (j : ℝ) * (3 * Real.log 2 - 7 / 3) =
      3 * (j * Real.log 2) + (j * (-7 / 6) + j * (-7 / 6)) := by ring
  have h₃ (x : ℝ) : Real.exp (3 * x) = Real.exp x ^ 3 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul x 3
  rw [total, hm, Real.exp_add, Real.exp_add, h₃, Real.exp_nat_mul (Real.log 2) j,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp only [discount, Link3D, Site3D, space, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    prod_const, card_univ, Fintype.card_fin]
  push_cast
  ring

end Count

section Probes

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {I : Type} [Fintype I]
variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) I)
variable (t : ℝ) {j : ℕ} (b : Modes S (4 * j))
local notation "X" => Config S
local notation "Y" => (I → G)
local notation "B" => Modes S (4 * j)
local notation "E" => gramEig G S R t (4 * j)
local notation "Λ" => gramTopEig G S R t (4 * j)
local notation "μI" => Measure.pi (fun _ : I ↦ probHaar G)

structure Test (F : X → Y → ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  outside : PrivateLinks D F
  centered : Centered F
  norm : mass S t (4 * j) b (fun x ↦ observed D F x ^ 2) ≤ Λ

theorem test_zero (ht : 0 ≤ t) : Test D t b (fun _ _ ↦ 0) := by
  refine ⟨continuous_const, ?_, ?_, ?_⟩
  · intro _ _ _ _ _
    rfl
  · intro x
    simp [washed]
  · simpa [mass, observed] using (gramTopEig_pos G R ht S (4 * j)).le

variable {D t b} {F : Modes S (4 * j) → Config S → (I → G) → ℝ}

theorem diagonal_tests (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    (hb : E b = Λ) (h : ∀ r, Test D t b (F r))
    {L : ℕ} (hn : 4 ≤ L) (he : 2 * (L / 2) = L) :
    ∑ i, (E i / Λ) ^ L * overlap S t (4 * j) b (observed D (F i)) i ≤
      contraction (charge j S I) ^ 2 * ∑ i, (E i / Λ) ^ L := by
  let f := fun i ↦ observed D (F i)
  have hu : Suppressed S t (4 * j) b f (contraction (charge j S I)) := by
    intro c x
    let g := fun (y : X) (z : Y) ↦ ∑ i, c i * F i y z
    have hc : Continuous (Function.uncurry g) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (h i).cont
    have hx : PrivateLinks D g := by
      intro p r hr U u'
      funext z
      exact Finset.sum_congr rfl fun i _ ↦
        congrArg (c i * ·) (congrFun ((h i).outside p r hr U u') z)
    have hz : Centered g := by
      intro y
      have hi (i : B) : Integrable (fun z ↦ c i * F i y z) μI :=
        cInt (continuous_const.mul ((h i).cont.comp (continuous_const.prodMk continuous_id')))
      change (∫ z, ∑ i, c i * F i y z ∂μI) = 0
      rw [integral_finsetSum _ fun i _ ↦ hi i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul]
      exact mul_eq_zero_of_right _ ((h i).centered y)
    exact (le_abs_self _).trans (centered_prediction D hj ht hS hd hl hb hc hx hz x)
  have hx := independent S t (4 * j) b (band_bound hj ht).1.le hb
    (f := f) (fun i ↦ observed_cont D (h i).cont) (fun i ↦ (h i).norm) hu (L / 2 - 2)
  rw [show 2 * (L / 2 - 2 + 2) = L by omega] at hx
  exact hx

end Probes

section Common

open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D
  (ratio thermal_eq cluster cluster_hot cluster_mode bandModes scale wave_sq)

variable (B : ℕ) [NeZero B] {j : ℕ} {t : ℝ}
local notation "L" => 2 ^ j * B
local notation "S" => space (2 ^ j * B)
local notation "E" => gramEig G (space (2 ^ j * B)) R t (4 * j)
local notation "Λ" => gramTopEig G (space (2 ^ j * B)) R t (4 * j)
local notation "X" => Config (space (2 ^ j * B))
local notation "Z" => Link3D (space (2 ^ j * B))
local notation "A" => label (2 ^ j * B) j
local notation "r" => ratio (2 ^ j * B) j t

variable {I : Type} [Fintype I]
local notation "Y" => (I → G)
variable {D : Link3D (space (2 ^ j * B)) →
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle
    (cons4 3 (space (2 ^ j * B))) I}
variable {b : label (2 ^ j * B) j}

theorem link_sum (hj : 120 ≤ j) (ht : t ∈ band j)
    (hd : ∀ e, Middle (D e)) (hl : ∀ e i, 8192 * j ^ 2 ≤ (D e).len i)
    (hb : E b = Λ) (F : A → Z → X → Y → ℝ)
    (h : ∀ i e, Test (D e) t b (F i e)) (s : Finset A) :
    ∑ i ∈ s, r i ^ L *
      (∑ e, overlap S t (4 * j) b (observed (D e) (F i e)) i) ≤
        total B j * (lowTrace B j t + Real.exp (-40 * ((L : ℕ) : ℝ) ^ 3)) := by
  have hu : j ≤ L := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos B))
  have hS : ∀ i, 2 ≤ S i := by intro i; change 2 ≤ 2 * (2 ^ j * B); omega
  have he : 2 * (L / 2) = L := Nat.mul_div_cancel'
    (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hp := (band_bound hj ht).1.le
  have hc (e : Z) :
      ∑ i ∈ s, r i ^ L * overlap S t (4 * j) b (observed (D e) (F i e)) i ≤
        (2 * discount B j) ^ 2 *
          (lowTrace B j t + Real.exp (-40 * ((L : ℕ) : ℝ) ^ 3)) := by
    have h₀ := diagonal_tests hj ht hS (hd e) (hl e) hb
      (F := fun i ↦ F i e) (fun i ↦ h i e) (by omega) he
    have h₁ := by_volume B j (D e) (fun p ↦ lt_of_lt_of_le (by positivity) (hl e p))
    have hz := charge_nn («S» := space (2 ^ j * B)) (P := I) j
    have ha := pow_le_pow_left₀ (contraction_nn hz) ((contraction_le hz).trans
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))) 2
    have hn (i : A) : 0 ≤ r i ^ L := pow_nonneg
      (div_nonneg (gramEig_nonneg G S R t _ i) (gramTopEig_pos G R hp S _).le) _
    refine (le_trans ?_ h₀).trans (mul_le_mul ha (all_weights B hj ht)
      (Finset.sum_nonneg fun i _ ↦ hn i) (sq_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦
      mul_nonneg (hn i) (overlap_nn S t _ b hp _ _)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun e _ ↦ hc e).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, total_eq]

theorem common_mode (hj : 120 ≤ j) (ht : t ∈ band j)
    (hd : ∀ e, Middle (D e)) (hl : ∀ e i, 8192 * j ^ 2 ≤ (D e).len i)
    (hb : E b = Λ) (hx : 1 + 1 / 94 < lowTrace B j t) :
    ∃ i ∈ cluster L j t b, i ≠ b ∧ i ∈ bandModes L j t ∧
      0 < r i ∧ r i < 1 ∧ (L : ℕ) * (1 - r i) < scale L j t ∧
      ∀ F : Z → X → Y → ℝ, (∀ e, Test (D e) t b (F e)) →
        ∑ e, overlap S t (4 * j) b (observed (D e) (F e)) i ≤ 380 * total B j := by
  classical
  let s := cluster L j t b
  have he : 2 * (L / 2) = L := Nat.mul_div_cancel'
    (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hu : j ≤ L := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos B))
  let _ : NeZero (L / 2) := ⟨by omega⟩
  have hp := (band_bound hj ht).1.le
  have hm : lowTrace B j t / 190 < ∑ i ∈ s, r i ^ L := by
    have hh := thermal_eq L j t B he rfl
    have ho := (cluster_hot L j t hp hb (hx.trans_eq hh.symm)).1
    unfold Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D.mass at ho
    simp_rw [hh, wave_sq L j t he] at ho
    exact ho
  by_contra hno
  have goal (i : A) : ∃ F : Z → X → Y → ℝ, (∀ e, Test (D e) t b (F e)) ∧
      (i ∈ s → 380 * total B j <
        ∑ e, overlap S t (4 * j) b (observed (D e) (F e)) i) := by
    by_cases hi : i ∈ s
    · obtain ⟨hne, hband, hv, hw, _, hd'⟩ := cluster_mode L j t hj ht he hb hi
      have hf : ¬ ∀ F : Z → X → Y → ℝ, (∀ e, Test (D e) t b (F e)) →
          ∑ e, overlap S t (4 * j) b (observed (D e) (F e)) i ≤ 380 * total B j :=
        fun hh ↦ hno ⟨i, hi, hne, hband, hv, hw, hd', hh⟩
      push Not at hf
      obtain ⟨F, hF, hq⟩ := hf
      exact ⟨F, hF, fun _ ↦ hq⟩
    · exact ⟨fun _ _ _ ↦ 0, fun e ↦ test_zero (D e) t b hp, fun hi' ↦ (hi hi').elim⟩
  choose F hF hlarge using goal
  have hs := link_sum B hj ht hd hl hb F hF s
  have hne : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hm
    linarith only [hx, hm]
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun i hi ↦
    mul_lt_mul_of_pos_left (hlarge i hi)
      (pow_pos (cluster_mode L j t hj ht he hb hi).2.2.1 L)
  rw [← Finset.sum_mul] at hlt
  have hd₀ := total_nonneg B j
  have hx' : Real.exp (-40 * ((L : ℕ) : ℝ) ^ 3) ≤ lowTrace B j t := by
    have hn : 0 ≤ ((L : ℕ) : ℝ) ^ 3 := by positivity
    exact (Real.exp_le_one_iff.mpr (by linarith only [hn])).trans (by linarith only [hx])
  have h₁ := mul_le_mul_of_nonneg_right hm.le hd₀
  have h₂ := mul_le_mul_of_nonneg_left hx' hd₀
  linarith only [hlt.trans_le hs, h₁, h₂]

end Common

end Aperanton.ACommonWilsonModeForAllExteriorTransportTests4D
