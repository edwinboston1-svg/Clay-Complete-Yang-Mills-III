import Aperanton.DeficitOfTheWilsonLawOnInterlacedSlices4D
import Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

/-!
# Periodic Wilson probability of large normalized rows

Compute the squared row norms of the finite transfer slab by the
vacuum column energies. Compare at each pair of endpoints with the
continuous exponential Wilson slab, accounting for the shift of
the character. All normalizing factors cancel in the pin law.

Large trace forces a set of large-energy pins of definite probability
under the periodic Wilson measure. The set is tested at a single
opposite cut. The estimate does not use a lower bound for a Haar
ball about a maximizer.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D (mean)
open Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D
  (initial norm_column column_trace power)
open Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D (pin pin_next)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (energy)
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D (raw raw_project raw_cont)
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D (gauge_half)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound localError matrixError matrixError_summable)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

namespace Aperanton.ThePeriodicWilsonMassOfRowsWithLargeColumnEnergy4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "C₀" => su2GaugeCarrier

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "X" => Config S
local notation "Γ" => Site3D S → G
local notation "μS" => sliceHaar3D G S
local notation "νS" => siteHaar3D G S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "L" => layer S t k
local notation "W" => wilsonLayer C₀ t S
local notation "P" => slab μS L
local notation "B" => wilsonSlab C₀ t S

variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)

theorem layer_joint (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) :
    Continuous (Function.uncurry (layer S t k)) :=
  continuous_finsetSum (univ : Finset (Modes S k)) fun i _ ↦
    ((continuous_avgSliceFeat G R t i).comp continuous_fst).mul
      ((continuous_avgSliceFeat G R t i).comp continuous_snd)

theorem slab_pin (m : ℕ) (x y : X) :
    P m y x = Λ ^ m * V x * V y * pin ht hb x m y := by
  induction m generalizing y with
  | zero =>
    have hi : pin ht hb x 0 y = L x y / (V x * V y) := initial S t k b x y
    rw [slab,hi,layer_symm S t k y x,pow_zero,one_mul,mul_div_cancel₀ _
      (mul_pos (vacuum_pos S t k ht hb x) (vacuum_pos S t k ht hb y)).ne']
  | succ m ih =>
    rw [slab,joinSlabs]
    have hn : pin ht hb x (m + 1) y = mean S t k b (pin ht hb x m) y :=
      congrFun (pin_next ht hb x m).symm y
    rw [hn,mean,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ih,transition,pow_succ]
    have h₁ := gramTopEig_pos G R ht S k
    have h₂ := vacuum_pos S t k ht hb y
    field_simp

theorem square_row (m : ℕ) (x : X) :
    (∫ y, P m x y ^ 2 ∂μS) = (Λ ^ m) ^ 2 * V x ^ 2 * energy t b (pin ht hb x m) := by
  have hs : ∀ x y : X, P m x y = P m y x := slab_symm μS
    (layer_joint S t k) (layer_symm S t k) m
  unfold energy
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hs x y,slab_pin ht hb]
  ring

def shift (t : ℝ) := Real.exp (t * ((2 : ℝ) + 1))

def scale (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) :=
  (Real.sqrt (shift t ^ Fintype.card (Plaquette3D S))) ^ 2 *
    shift t ^ Fintype.card (Link3D S)

theorem scale_pos (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) : 0 < scale S t :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (pow_pos (Real.exp_pos _) _)) _)
    (pow_pos (Real.exp_pos _) _)

theorem shift_identity (t : ℝ) (g : G) :
    wilson t g = shift t * Real.exp (t * su2GaugeCarrier.wilsonPlaq g) := by
  change Real.exp (t * ((↑(2 : ℕ) + 1) + charPlaq G R g)) =
    Real.exp (t * ((2 : ℝ) + 1)) * Real.exp (t * charPlaq G R g)
  norm_num only [Nat.cast_ofNat]
  rw [mul_add, Real.exp_add]

theorem half_shift (t : ℝ) (x : X) :
    half (wilson t) x = Real.sqrt (shift t ^ Fintype.card (Plaquette3D S)) *
      Real.sqrt (spatW G (wilsonP su2GaugeCarrier.wilsonPlaq t) x) := by
  unfold half
  simp_rw [shift_identity]
  rw [prod_mul_distrib, prod_const, card_univ,
    Real.sqrt_mul (pow_nonneg (show 0 ≤ shift t from (Real.exp_pos _).le) _)]
  rfl

theorem edge_shift (t : ℝ) (x y : X) (g : Γ) :
    edge (wilson t) (x,g) (y,1) =
      scale S t * (tempW G (wilsonP su2GaugeCarrier.wilsonPlaq t) g y x *
        (Real.sqrt (spatW G (wilsonP su2GaugeCarrier.wilsonPlaq t) y) *
          Real.sqrt (spatW G (wilsonP su2GaugeCarrier.wilsonPlaq t) x))) := by
  unfold edge factor
  rw [gauge_half t (x,g),half_shift,half_shift]
  have hu : (∏ e : Link3D S, wilson t (gauge3D g x e * (y e)⁻¹)) =
      shift t ^ Fintype.card (Link3D S) * tempW G (wilsonP su2GaugeCarrier.wilsonPlaq t) g y x := by
    simp_rw [shift_identity]
    rw [prod_mul_distrib,prod_const,card_univ]
    rfl
  dsimp only
  rw [hu,scale]
  ring

theorem integrated_shift (t : ℝ) (x y : X) :
    (∫ g, edge (wilson t) (x,g) (y,1) ∂νS) = scale S t * wilsonLayer C₀ t S x y := by
  rw [wilsonLayer_symm C₀ t S x y,wilsonLayer]
  simp_rw [edge_shift]
  rw [integral_const_mul,integral_mul_const]

def stepError (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (j : ℕ) :=
  ((Fintype.card (Plaquette3D S) : ℝ) + Fintype.card (Link3D S)) * localError j

private theorem integrate {D : Type*} [MeasurableSpace D] {μ : Measure D} {δ : ℝ}
    {f g : D → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : 0 < ∫ x, f x ∂μ) (h : ∀ x, Tube δ (f x) (g x)) :
    Tube δ (∫ x, f x ∂μ) (∫ x, g x ∂μ) := by
  refine ⟨hp, integral_mono hf hg fun x ↦ (h x).le,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hg (hf.const_mul _) fun x ↦ (h x).top

private theorem raw_bound {j : ℕ} (hj : 120 ≤ j) (ht' : t ∈ band j) (x y : X) (g : Γ) :
    Tube (stepError S j) (raw t (4 * j) (gauge3D g x) y)
      (edge (wilson t) (x,g) (y,1)) := by
  rw [poly_raw (band_bound hj ht').1.le]
  exact edge_tube hj ht' (x,g) (y,1)

private theorem integrable_of_pos {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D → ℝ} (h : 0 < ∫ a, f a ∂μ) : Integrable f μ := by
  by_contra hn
  exact h.ne' (integral_undef hn)

theorem step_tube {j : ℕ} (hj : 120 ≤ j) (ht' : t ∈ band j) (x y : X) :
    Tube (stepError S j) (layer S t (4 * j) x y) (scale S t * W x y) := by
  have h₀ := (band_bound hj ht').1.le
  have hp := layer_pos S t (4 * j) h₀ x y
  rw [raw_project t (4 * j) h₀ x y] at hp ⊢
  rw [← integrated_shift t x y]
  have hq := mul_pos (scale_pos S t) (wilsonLayer_pos C₀ t S x y)
  rw [← integrated_shift t x y] at hq
  exact integrate (integrable_of_pos hp) (integrable_of_pos hq) hp (raw_bound hj ht' x y)

theorem slab_tube {j : ℕ} (hj : 120 ≤ j) (ht' : t ∈ band j) (m : ℕ) (x y : X) :
    Tube (((m : ℝ) + 1) * stepError S j) (slab μS (layer S t (4 * j)) m x y)
      (scale S t ^ (m + 1) * B m x y) := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,pow_one]
    exact step_tube hj ht' x y
  | succ m ih =>
    let A := layer S t (4 * j)
    let P₀ := slab μS A
    let a := scale S t
    have hf : Continuous (fun z ↦ A x z * P₀ m z y) :=
      (layer_cont S t (4 * j) x).mul
        ((continuous_slab μS (layer_joint S t (4 * j)) m).comp
          (continuous_id.prodMk continuous_const))
    have hg : Continuous (fun z ↦ a ^ (m + 1 + 1) * (W x z * B m z y)) :=
      continuous_const.mul (((wilsonLayer_continuous C₀ t S).comp
        (continuous_const.prodMk continuous_id)).mul
          ((continuous_slab μS (wilsonLayer_continuous C₀ t S) m).comp
            (continuous_id.prodMk continuous_const)))
    have hp : 0 < (∫ z, A x z * P₀ m z y ∂μS) :=
      slab_pos μS (layer_joint S t (4 * j))
        (layer_pos S t (4 * j) (band_bound hj ht').1.le) (m + 1) x y
    change Tube _ (∫ z, A x z * P₀ m z y ∂μS)
      (a ^ (m + 1 + 1) * ∫ z, W x z * B m z y ∂μS)
    rw [← integral_const_mul]
    refine integrate (cInt hf) (cInt hg) hp fun z ↦ ?_
    have hz := (step_tube hj ht' x z).mul (ih z)
    change Tube _ (A x z * P₀ m z y) (a ^ (m + 1 + 1) * (W x z * B m z y))
    rw [show ((↑(m + 1 : ℕ) : ℝ) + 1) * stepError S j =
      stepError S j + ((m : ℝ) + 1) * stepError S j by push_cast; ring]
    rw [show a ^ (m + 1 + 1) * (W x z * B m z y) =
      (a * W x z) * (a ^ (m + 1) * B m z y) by rw [pow_succ a (m+1)]; ring]
    exact hz

def row (F : X → X → ℝ) (x : X) := ∫ y, F x y ^ 2 ∂μS

theorem row_cont {F : X → X → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (row F) := by
  exact continuous_integral_compact μS (fun x y ↦ F x y ^ 2) (hf.pow 2)

theorem mass_row {F : X → X → ℝ} (hf : Continuous (Function.uncurry F)) :
    mass μS F = ∫ x, row F x ∂μS :=
  integral_prod _ (cInt (hf.pow 2))

/-- The first marginal of a normalized cut law. -/
theorem row_event {F : X → X → ℝ} (hf : Continuous (Function.uncurry F))
    (hp : ∀ x y, 0 < F x y) {s : Set X} (hs : MeasurableSet s) :
    (∫ x, s.indicator (row F) x ∂μS) =
      (endpointLaw μS F).real (Prod.fst ⁻¹' s) * mass μS F := by
  let Z := mass μS F
  let A : Set (X × X) := Prod.fst ⁻¹' s
  let r := fun p : X × X ↦ F p.1 p.2 ^ 2
  have ha : MeasurableSet A := measurable_fst hs
  have hz : 0 < Z := mass_pos μS hf hp
  have hi : Integrable (A.indicator r) ((μS).prod μS) := (cInt (hf.pow 2)).indicator ha
  have hd : Measurable (fun p : X × X ↦ ENNReal.ofReal (F p.1 p.2 ^ 2 / Z)) :=
    ((hf.pow 2).div_const Z).measurable.ennreal_ofReal
  have he : (endpointLaw μS F).real A = ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p
      ∂endpointLaw μS F := by
    rw [integral_indicator ha, setIntegral_const, smul_eq_mul, mul_one]
  rw [he,endpointLaw,integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),← integral_mul_const]
  trans ∫ p, A.indicator r p ∂(μS).prod μS
  · rw [integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp [A,hx,r,row]
    · simp [A,hx]
  · refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hz.le),smul_eq_mul]
    by_cases h : p ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      exact (div_mul_cancel₀ _ hz.ne').symm
    · simp [h]

/-- Compare the mass of a set of rows with a probability in the
untruncated Wilson law. The distortion in squared weights is at most two. -/
theorem row_transfer {F H : X → X → ℝ} (hf : Continuous (Function.uncurry F))
    (hh : Continuous (Function.uncurry H)) (hp : ∀ x y, 0 < H x y)
    {a : ℝ} (h : ∀ x y, F x y ^ 2 ≤ a * H x y ^ 2 ∧ a * H x y ^ 2 ≤ 2 * F x y ^ 2)
    {s : Set X} (hs : MeasurableSet s) :
    (∫ x, s.indicator (row F) x ∂μS) ≤
      (endpointLaw μS H).real (Prod.fst ⁻¹' s) * (2 * mass μS F) := by
  have hu (x) : row F x ≤ a * row H x := by
    unfold row
    rw [← integral_const_mul]
    exact integral_mono (cInt ((hf.comp (continuous_const.prodMk continuous_id)).pow 2))
      ((cInt ((hh.comp (continuous_const.prodMk continuous_id)).pow 2)).const_mul _)
      fun y ↦ (h x y).1
  have hm : a * mass μS H ≤ 2 * mass μS F := by
    unfold mass
    rw [← integral_const_mul,← integral_const_mul]
    exact integral_mono ((cInt (hh.pow 2)).const_mul _) ((cInt (hf.pow 2)).const_mul _)
      fun p ↦ (h p.1 p.2).2
  calc
    _ ≤ ∫ x, a * s.indicator (row H) x ∂μS := by
      refine integral_mono ((cInt (row_cont hf)).indicator hs)
        (((cInt (row_cont hh)).indicator hs).const_mul _) fun x ↦ ?_
      by_cases hx : x ∈ s
      · simpa only [Set.indicator_of_mem hx] using hu x
      · simp [hx]
    _ = (endpointLaw μS H).real (Prod.fst ⁻¹' s) * (a * mass μS H) := by
      rw [integral_const_mul,row_event hh hp hs,mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm measureReal_nonneg

def highSet (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ)
    (b : Modes S k) (m : ℕ) : Set (Config S) :=
  let e := gramTopEig G S R t k
  {x | (e ^ m) ^ 2 * vacuum S t k b x ^ 2 * ((1 + 1 / 94) * e) ≤
    row (slab (sliceHaar3D G S) (layer S t k) m) x}

local notation "H" => highSet S t k b

theorem high_measurable (m : ℕ) : MeasurableSet (H m) :=
  (isClosed_le ((continuous_const.mul ((vacuum_cont S t k b).pow 2)).mul continuous_const)
    (row_cont (continuous_slab μS (layer_joint S t k) m))).measurableSet

theorem high_iff (m : ℕ) (x : X) :
    x ∈ H m ↔ (1 + 1 / 94) * Λ ≤ energy t b (pin ht hb x m) := by
  change (Λ ^ m) ^ 2 * V x ^ 2 * ((1 + 1 / 94) * Λ) ≤ (∫ y, P m x y ^ 2 ∂μS) ↔ _
  have hp := gramTopEig_pos G R ht S k
  have hv := vacuum_pos S t k ht hb x
  rw [square_row ht hb, mul_le_mul_iff_right₀ (show 0 < (Λ ^ m) ^ 2 * V x ^ 2 by positivity)]

include ht hb in
theorem poly_mass (m : ℕ) :
    mass μS (P m) = (Λ ^ m) ^ 2 * Λ ^ 2 * ∑ i, (E i / Λ) ^ (2 * (m + 1)) := by
  have he : ∫ x, V x ^ 2 * energy t b (pin ht hb x m) ∂μS =
      Λ ^ 2 * ∑ i, (E i / Λ) ^ (2 * (m + 1)) := column_trace S t k b ht hb m
  rw [mass_row (continuous_slab μS (layer_joint S t k) m),mul_assoc,← he,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [row]
  rw [square_row ht hb,mul_assoc]

include hb in
theorem below_cost (m : ℕ) :
    mass μS (P m) ≤ (1 + 1 / 94) * ((Λ ^ m) ^ 2 * Λ ^ 2) +
      ∫ x, (H m).indicator (row (P m)) x ∂μS := by
  let r := row (P m)
  let v := fun x ↦ (Λ ^ m) ^ 2 * V x ^ 2 * ((1 + 1 / 94) * Λ)
  have hr : Continuous r := row_cont (continuous_slab μS (layer_joint S t k) m)
  have hv : Continuous v := (continuous_const.mul ((vacuum_cont S t k b).pow 2)).mul
    continuous_const
  have hv' : ∫ x, v x ∂μS = (1 + 1 / 94) * ((Λ ^ m) ^ 2 * Λ ^ 2) := by
    have he : ∫ x, V x ^ 2 ∂μS = Λ := by simp_rw [sq]; rw [vacuum_norm, hb]
    unfold v
    rw [integral_mul_const,integral_const_mul,he]
    ring
  have hn : 0 ≤ Λ := (gramEig_nonneg G S R t k b).trans_eq hb
  have hi : Integrable ((H m).indicator r) μS := (cInt hr).indicator (high_measurable m)
  rw [mass_row (continuous_slab μS (layer_joint S t k) m),← hv',
    ← integral_add (cInt hv) hi]
  refine integral_mono (cInt hr) ((cInt hv).add hi) fun x ↦ ?_
  change r x ≤ v x + (H m).indicator r x
  by_cases hx : x ∈ H m
  · rw [Set.indicator_of_mem hx]
    exact le_add_of_nonneg_left (by unfold v; positivity)
  · rw [Set.indicator_of_notMem hx,add_zero]
    exact le_of_not_ge hx

theorem fraction_arithmetic {c p u : ℝ} (hc : 0 < c)
    (hu : (1 + 1 / 93) * c < u) (h : u ≤ (1 + 1 / 94) * c + p * (2 * u)) :
    1 / 17672 < p := by
  by_contra! hn
  have hh : 0 < u := (by positivity : 0 < (1 + 1 / 93) * c).trans hu
  linarith only [h,hu,mul_le_mul_of_nonneg_right hn hh.le]

include ht hb in
theorem high_probability (m : ℕ)
    (hu : 1 + 1 / 93 < ∑ i, (E i / Λ) ^ (2 * (m + 1)))
    {a : ℝ} (ha : ∀ x y, P m x y ^ 2 ≤ a * B m x y ^ 2 ∧
      a * B m x y ^ 2 ≤ 2 * P m x y ^ 2) :
    1 / 17672 < (endpointLaw μS (B m)).real (Prod.fst ⁻¹' H m) := by
  have h₀ := gramTopEig_pos G R ht S k
  have hc : 0 < (Λ ^ m) ^ 2 * Λ ^ 2 := by positivity
  have hf := continuous_slab μS (layer_joint S t k) m
  have hw := wilsonLayer_continuous C₀ t S
  have hh := row_transfer hf (continuous_slab μS hw m)
    (slab_pos μS hw (wilsonLayer_pos C₀ t S) m) ha (high_measurable (b := b) (t := t) m)
  refine fraction_arithmetic hc (u := mass μS (P m)) ?_
    ((below_cost hb m).trans (add_le_add le_rfl hh))
  rw [poly_mass ht hb,mul_comm (1 + 1 / 93)]
  exact mul_lt_mul_of_pos_left hu hc

section Intervals

variable (M : ℕ) [NeZero M] {j : ℕ}
local notation "L₀" => (2 ^ j * M)
local notation "T" => space L₀
local notation "n₀" => (L₀ / 2 - 1 : ℕ)
local notation "K" => layer T t (4 * j)
local notation "D" => slab (sliceHaar3D G T) K n₀
local notation "J" => wilsonSlab C₀ t T n₀

theorem two_squares (hj : 120 ≤ j) (hβ : t ∈ band j)
    (he : matrixError M j < Real.log 2 / 4) (x y : Config T) :
    D x y ^ 2 ≤ (scale T t ^ (n₀ + 1)) ^ 2 * J x y ^ 2 ∧
      (scale T t ^ (n₀ + 1)) ^ 2 * J x y ^ 2 ≤ 2 * D x y ^ 2 := by
  have hl : 4 ≤ L₀ := (by decide : 4 ≤ 2 ^ 2).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j by omega)).trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos M)))
  have hp : 0 ≤ stepError T j := by unfold stepError localError; positivity
  have hn : 1 ≤ (n₀ : ℝ) := by exact_mod_cast (show 1 ≤ n₀ by omega)
  have hc : (n₀ : ℝ) * stepError T j ≤ matrixError M j := budget M j
  have ha : 2 * (((n₀ : ℝ) + 1) * stepError T j) ≤ Real.log 2 := by
    linarith only [hc, he,mul_le_mul_of_nonneg_right hn hp]
  have hz := slab_tube hj hβ n₀ x y
  have hq := hz.mul hz
  rw [← sq,← sq,mul_pow] at hq
  have hu : Real.exp (((n₀ : ℝ) + 1) * stepError T j + ((n₀ : ℝ) + 1) * stepError T j)
      ≤ 2 := by
    rw [← two_mul,← Real.log_le_log_iff (Real.exp_pos _) (by norm_num),Real.log_exp]
    exact ha
  exact ⟨hq.le,hq.top.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))⟩

def highChance (M j : ℕ) [NeZero M] (t : ℝ) (b : label (2 ^ j * M) j) : ℝ :=
  let s := space (2 ^ j * M)
  let r := (2 ^ j * M) / 2 - 1
  (endpointLaw (sliceHaar3D G s) (wilsonSlab C₀ t s r)).real
    (Prod.fst ⁻¹' highSet s t (4 * j) b r)

theorem frequent_rows :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 93 < lowTrace M j t →
      ∀ b : label (2 ^ j * M) j,
        gramEig G (space (2 ^ j * M)) R t (4 * j) b =
          gramTopEig G (space (2 ^ j * M)) R t (4 * j) →
            1 / 17672 < highChance M j t b := by
  have hv := (matrixError_summable M).tendsto_atTop_zero
  have hl : 0 < Real.log 2 / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  filter_upwards [eventually_ge_atTop (120 : ℕ),hv.eventually (gt_mem_nhds hl)]
    with i hi he β hβ h c hc
  let r := 2 ^ i * M
  have hr : 2 * (r / 2 - 1 + 1) = r := by
    have hd : 2 ∣ r := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : i ≠ 0)) _
    have hp : 0 < r := Nat.mul_pos (by positivity) (NeZero.pos M)
    omega
  have ht' := (band_bound hi hβ).1.le
  refine high_probability ht' hc (r / 2 - 1) ?_ (two_squares M hi hβ he)
  rw [hr]
  refine h.trans_le ?_
  unfold lowTrace
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦
    pow_nonneg (div_nonneg (gramEig_nonneg G (space r) R β (4 * i) v)
      (gramTopEig_pos G R ht' (space r) _).le) _

end Intervals

open Aperanton.DeficitOfTheWilsonLawOnInterlacedSlices4D (deficit strip_deficit)
open Aperanton.MixedWilsonSweepsOnTheTwoLoopIntervals4D (length_identity)
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D (variance_ge)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
  (tailCost tailCost_summable wall1_of_retained)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (retained_low)
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

/-- A single measurable set of pins works for all periods and offsets.
The probability is evaluated under the normalized periodic Wilson cut law. -/
def positiveDeficit (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let s := space l
  let n := 2 ^ (j - 3) * M
  let m := l / 2 - 1
  let μ := sliceHaar3D G s
  let ν := endpointLaw μ (wilsonSlab C₀ t s m)
  ∀ (ht' : 0 ≤ t) (c : label l j)
    (hc : gramEig G s R t (4 * j) c = gramTopEig G s R t (4 * j)),
    ∃ A : Set (Config s), MeasurableSet A ∧ 1 / 17672 < ν.real (Prod.fst ⁻¹' A) ∧
      ∀ u ∈ A, ∀ d i a b : ℕ, n = d * i → a < d → b < d → a ≠ b →
        ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 12000000 ≤ θ * (i : ℝ) ^ 2 →
          θ / 4800000 ≤ deficit ht' hc u m n d a b θ

theorem pin_obstruction (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 93 < lowTrace M j t →
      positiveDeficit M j t := by
  have hv := (matrixError_summable M).tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop (120 : ℕ),frequent_rows M,hv.eventually
    (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))] with i hi hh he β hβ h
  intro ht' c hc
  let l := 2 ^ i * M
  let n := 2 ^ (i - 3) * M
  let m := l / 2 - 1
  have hl : l = 8 * n := length_identity (by omega : 3 ≤ i) M
  have hn : 0 < n := Nat.mul_pos (by positivity) (NeZero.pos M)
  have hm : m = 4 * n - 1 := by omega
  refine ⟨highSet (space l) β (4 * i) c m,high_measurable m,hh β hβ h c hc,?_⟩
  intro u hu d r a b hr ha hb hab θ hθ ho hs
  have hp := (high_iff ht' hc m u).mp hu
  have hq := fun y ↦ (physical_tube M hi hβ hc u y).enlarge he.le
  exact strip_deficit ht' hc u m hq hn hm (variance_ge ht' hc u m hp m)
    hr ha hb hab hθ ho hs

theorem wall1_of_pin_obstruction_excluded (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, ¬ positiveDeficit M j t) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_retained 0 (show (0 : ℝ) < 1 by norm_num) M
  have hs : Summable (fun j : ℕ ↦ 4 * tailCost M 1 j + matrixError M j +
      2 * Real.exp (j * (-1 : ℝ))) :=
    (((tailCost_summable M one_pos).mul_left 4).add (matrixError_summable M)).add
      ((Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 : ℝ) < 0)).mul_left _)
  filter_upwards [h,pin_obstruction M,retained_low M 0 one_pos,
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5000))]
    with j hj hi he hδ
  obtain ⟨β,hβ,hn⟩ := hj
  have hl : lowTrace M j β ≤ 1 + 1 / 93 := le_of_not_gt (fun h' ↦ hn (hi β hβ h'))
  exact ⟨β,hβ,by linarith only [he β hβ,hl,hδ]⟩

theorem periodic_deficit_if_failure (M : ℕ) [NeZero M]
    (h : ¬ TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F)) :
    ∃ᶠ j in atTop, ∀ t ∈ band j, positiveDeficit M j t := by
  intro hn
  refine h (wall1_of_pin_obstruction_excluded M ?_)
  filter_upwards [hn] with j hj
  push Not at hj
  exact hj

end Aperanton.ThePeriodicWilsonMassOfRowsWithLargeColumnEnergy4D
