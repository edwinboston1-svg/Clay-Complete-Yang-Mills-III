import Aperanton.TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D
import Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
import Aperanton.FloorOfTheWeightedSecondMomentsOfTheCyclesOfTheLengthsFourAndSix4D
import Aperanton.SecondRungOfSU2FromTheCentredQuantityAtARaisedTimeCouplingOnTheSliceOfSideFour4D

/-!
# A spatial Wilson insertion outside the null space at every finite cutoff

The cap uses the fundamental character, in the two first spatial directions.
All sites in the profile use the same orientation. The profile may depend on
the cutoff and the volume. The dual test divides out one spatial half-weight,
and the eigenvalue calculation concerns the temporal factor only.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
open Aperanton.SecondRungOfSU2FromARaisedTimeCoupling4D (shiftSite3D_ne_self)
open Aperanton.FloorOfTheFamilyFourSix4D (level_one_window_ge)

namespace Aperanton.WilsonSquareSignal

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
local notation "G" => SU2Group
local notation "X" => (Link3D S → G)
local notation "σ" => sliceHaar3D G S
local notation "K" t:max => wilsonLayer su2GaugeCarrier t S
local notation "χ" => charPlaq G su2FundRep
local notation "H" t:max => halfOf G (wilsonP χ t)
local notation "J" t:max => layerOf G S (wilsonP χ t)
local notation "Z" t:max => vacLevel G S (wilsonP χ t)

def tour (z : Site3D S) : List (Link3D S × Bool) :=
  [((z,0),false), ((shiftSite3D z 0,1),false),
    ((shiftSite3D z 1,0),true), ((z,1),true)]

omit [∀ j, NeZero (S j)] in
theorem closed (z : Site3D S) : Chained z (tour z) z := by
  exact ⟨rfl,rfl,shiftSite3D_comm z (show (1 : Fin 3) ≠ 0 by decide),rfl,rfl⟩

omit [∀ j, NeZero (S j)] in
theorem simple (hs : ∀ j, 2 ≤ S j) (z : Site3D S) :
    ((tour z).map Prod.fst).Nodup := by
  simp [tour, shiftSite3D_ne_self hs z 0, (shiftSite3D_ne_self hs z 1).symm]

def cap (z : Site3D S) (x : X) := χ (walkVal (tour z) x)

omit [∀ j, NeZero (S j)] in
theorem cap_ct (z : Site3D S) : Continuous (cap z) :=
  (continuous_charPlaq G su2FundRep).comp (continuous_walkVal (tour z))

def probe (p : Site3D S → ℝ) (x : X) := ∑ z, p z * cap z x

theorem probe_ct (p : Site3D S → ℝ) : Continuous (probe p) :=
  continuous_finsetSum _ fun z _ ↦ continuous_const.mul (cap_ct z)

theorem invariant (p : Site3D S → ℝ) (g : Site3D S → G) (x : X) :
    probe p (gauge3D g x) = probe p x := by
  unfold probe cap
  simp_rw [charPlaq_walkVal_gauge3D g x (closed _)]

theorem varies (hs : ∀ j, 2 ≤ S j) {p : Site3D S → ℝ} (hp : ∑ z, p z ≠ 0)
    (c : ℝ) : ∃ x, probe p x ≠ c := by
  have hz (z : Site3D S) : (∫ x, cap z x ∂σ) = 0 := by
    have he : (z, (0 : Fin 3)) ∈ (tour z).map Prod.fst := by simp [tour]
    simpa only [cap, mul_one] using integral_charPlaq_walk_mul_eq_zero (simple hs z) he
      (Φ := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  have h : (∫ x, probe p x ∂σ) = 0 := by
    unfold probe
    erw [integral_finsetSum _ (fun z _ ↦ integrable_of_continuous_compact _
      ((continuous_const (y := p z)).mul (cap_ct z)))]
    simp [Pi.mul_apply, integral_const_mul, hz]
  by_contra! hc
  simp only [hc, integral_const, probReal_univ, one_smul] at h
  have h1 (z : Site3D S) : cap z (fun _ ↦ 1) = 2 := by
    simp [cap, tour, walkVal, dirVal, charPlaq_one]
  have hu := hc (fun _ ↦ 1)
  simp only [probe, h1, ← Finset.sum_mul, h] at hu
  exact hp (by linarith)

private theorem row_ct {Y : Type*} [TopologicalSpace Y] {w : Y → Y → ℝ}
    (hw : Continuous (Function.uncurry w)) (x : Y) : Continuous (w x) :=
  hw.comp ((continuous_const (y := x)).prodMk continuous_id)

theorem temporal (hs : ∀ j, 2 ≤ S j) (t : ℝ) (p : Site3D S → ℝ) (x : X) :
    (∫ y, (J t) x y * probe p y ∂σ) = Z t * spinLevel 1 t ^ 4 * probe p x := by
  have hj₀ : Continuous (Function.uncurry (J t)) :=
    continuous_layerOf G (fun _ ↦ continuous_weight t)
  have hj : Continuous ((J t) x) := row_ct hj₀ x
  have he (z : Site3D S) : (∫ y, (J t) x y * cap z y ∂σ) =
      Z t * spinLevel 1 t ^ 4 * cap z x :=
    integral_layerOf_mul_charPlaq_walk_right t (closed z) (simple hs z) x
  unfold probe
  simp only [Finset.mul_sum]
  erw [integral_finsetSum _ (fun z _ ↦ integrable_of_continuous_compact _
    (hj.mul ((continuous_const (y := p z)).mul (cap_ct z))))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Pi.mul_apply]
  simp_rw [mul_left_comm ((J t) x _) (p z), integral_const_mul, he]
  ring

def mean (v : X → ℝ) (p : Site3D S → ℝ) := ∫ x, v x ^ 2 * probe p x ∂σ

def seed (v : X → ℝ) (p : Site3D S → ℝ) (x : X) :=
  v x * (probe p x - mean v p)

theorem seed_ct {v : X → ℝ} (hv : Continuous v) (p : Site3D S → ℝ) :
    Continuous (seed v p) := hv.mul ((probe_ct p).sub continuous_const)

theorem centered {v : X → ℝ} (hv : Continuous v) (hn : energy σ v = 1)
    (p : Site3D S → ℝ) : (∫ x, v x * seed v p x ∂σ) = 0 := by
  have h (x : X) : v x * seed v p x = v x ^ 2 * probe p x - v x ^ 2 * mean v p := by
    unfold seed
    ring
  simp_rw [h]
  erw [integral_sub (integrable_of_continuous_compact _ ((hv.pow 2).mul (probe_ct p)))
    (integrable_of_continuous_compact _ ((hv.pow 2).mul (continuous_const (y := mean v p))))]
  simp only [Pi.mul_apply, Pi.pow_apply, integral_mul_const]
  change mean v p - energy σ v * mean v p = 0
  rw [hn, one_mul, sub_self]

def dual (t c : ℝ) (p : Site3D S → ℝ) (x : X) :=
  (probe p x - spinLevel 1 t ^ 4 * c) / (H t) x

theorem dual_image (hs : ∀ j, 2 ≤ S j) (t c : ℝ) (p : Site3D S → ℝ) (x : X) :
    evolve σ (K t) (dual t c p) x =
      (H t) x * (Z t * spinLevel 1 t ^ 4) * (probe p x - c) := by
  have hj₀ : Continuous (Function.uncurry (J t)) :=
    continuous_layerOf G (fun _ ↦ continuous_weight t)
  have hj : Continuous ((J t) x) := row_ct hj₀ x
  have h (y : X) : (K t) x y * dual t c p y = (H t) x *
      ((J t) x y * probe p y - (J t) x y * (spinLevel 1 t ^ 4 * c)) := by
    have hy : 0 < (H t) y := halfOf_pos (fun _ _ ↦ Real.exp_pos _) _
    rw [← kernelOf_wilsonP G]
    change (H t) x * (H t) y * (J t) x y * ((probe p y - spinLevel 1 t ^ 4 * c) / (H t) y) = _
    field_simp
  unfold evolve
  simp_rw [h]
  erw [integral_const_mul, integral_sub (integrable_of_continuous_compact _ (hj.mul (probe_ct p)))
    (integrable_of_continuous_compact _ (hj.mul (continuous_const (y := spinLevel 1 t ^ 4 * c))))]
  simp only [Pi.mul_apply]
  rw [temporal hs, integral_mul_const,
    integral_layerOf_right G (w := wilsonP χ t) (fun _ ↦ continuous_weight t)]
  ring

/-- A strict overlap with an explicit dual vector. The multiplier includes
the vacuum level of the temporal factor, before division by the true top. -/
theorem detected (hs : ∀ j, 2 ≤ S j) {t : ℝ} (ht : 32956 / 100000 ≤ t)
    {v : X → ℝ} (hv : Continuous v) (hv' : ∀ x, 0 < v x)
    {p : Site3D S → ℝ} (hp : ∑ z, p z ≠ 0) :
    0 < ∫ x, dual t (mean v p) p x * evolve σ (K t) (seed v p) x ∂σ := by
  let : (σ).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  have hH (x : X) : 0 < (H t) x := halfOf_pos (fun _ _ ↦ Real.exp_pos _) _
  have hZ : 0 < Z t := vacLevel_pos G (fun _ ↦ continuous_weight t) (fun _ _ ↦ Real.exp_pos _)
  have hl : 0 < spinLevel 1 t := lt_of_lt_of_le (by norm_num) (level_one_window_ge ht)
  have hd : Continuous (dual t (mean v p) p) :=
    ((probe_ct p).sub continuous_const).div (continuous_halfOf_wilsonP t) fun x ↦ (hH x).ne'
  have hw := wilsonLayer_continuous su2GaugeCarrier t S
  rw [symmetry σ hw (wilsonLayer_symm su2GaugeCarrier t S) hd (seed_ct hv p)]
  obtain ⟨y,hy⟩ := varies hs hp (mean v p)
  have hc := (evolve_cont σ hw hd).mul (seed_ct hv p)
  have eq (x : X) : evolve σ (K t) (dual t (mean v p) p) x * seed v p x =
      (H t) x * (Z t * spinLevel 1 t ^ 4) * v x * (probe p x - mean v p) ^ 2 := by
    rw [dual_image hs, seed]
    ring
  refine integral_pos_of_integrable_nonneg_nonzero (x := y) hc
    (integrable_of_continuous_compact _ hc) (fun x ↦ ?_) ?_
  · rw [eq]
    exact mul_nonneg (mul_pos (mul_pos (hH x) (mul_pos hZ (pow_pos hl _))) (hv' x)).le
      (sq_nonneg _)
  · rw [eq]
    exact (mul_pos (mul_pos (mul_pos (hH y) (mul_pos hZ (pow_pos hl _))) (hv' y))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))).ne'

theorem first_energy (hs : ∀ j, 2 ≤ S j) {t : ℝ} (ht : 32956 / 100000 ≤ t)
    {v : X → ℝ} (hv : Continuous v) (hv' : ∀ x, 0 < v x)
    {p : Site3D S → ℝ} (hp : ∑ z, p z ≠ 0) :
    0 < energy σ (evolve σ (K t) (seed v p)) := by
  have hH (x : X) : 0 < (H t) x := halfOf_pos (fun _ _ ↦ Real.exp_pos _) _
  have hd : Continuous (dual t (mean v p) p) :=
    ((probe_ct p).sub continuous_const).div (continuous_halfOf_wilsonP t) fun x ↦ (hH x).ne'
  have hc := evolve_cont σ (wilsonLayer_continuous su2GaugeCarrier t S) (seed_ct hv p)
  have h : 0 < energy σ (dual t (mean v p) p) * energy σ (evolve σ (K t) (seed v p)) := by
    apply lt_of_lt_of_le (sq_pos_of_pos (detected hs ht hv hv' hp))
    simpa only [energy, sq] using integral_mul_sq_le σ hd hc
  exact pos_of_mul_pos_right h (energy_nonneg σ _)

theorem positive_form {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : Continuous f) :
    0 ≤ ∫ x, f x * evolve σ (K t) f x ∂σ := by
  have h := kernelForm_wilsonP_nonneg G su2FundRep ht S hf
  change 0 ≤ ∫ x, f x * ∫ y, kernelOf G S (wilsonP su2GaugeCarrier.wilsonPlaq t) x y *
    f y ∂σ ∂σ at h
  simp_rw [kernelOf_wilsonP G su2GaugeCarrier t S] at h
  exact h

end Aperanton.WilsonSquareSignal
