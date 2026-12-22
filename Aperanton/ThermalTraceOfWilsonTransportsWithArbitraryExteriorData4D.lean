import Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D

/-!
# The thermal fraction carried by straight Wilson transports given the exterior

The tests may depend on every link outside the chosen straight segments.
Their dependence on the segments is through the vector of their transports,
with Haar mean zero at each fixed exterior. The tests satisfy a Bessel
inequality in the vacuum measure. There is no bound on their number.

Take a column of the positive kernel at half the thermal time. The signed
transport estimate applies to the linear combination whose coefficients
are the pairings of this column against the tests. Positivity preserves
the relative estimate through all further steps. Integrating the resulting
sum of squares gives the full spectral weights with their multiplicities.
This avoids both a mode count and a loss of two powers of each eigenvalue.
-/

noncomputable section

open MeasureTheory Filter Finset Matrix Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D (gramEigVec)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (packet packet_cont packet_norm mean_packet mean mean_cont)
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)
open Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D
  (weight mass weight_cont mass_nonneg mass_linear pairing_swap pairing_linear pairing_step
    schwarz relative_mass component visibility visibility_nn detected remaining seen exact_trace)

namespace Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Columns

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
local notation "X" => Config S
local notation "B" => Modes S k
local notation "V" => vacuum S t k b
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "u" => relative S t k b
local notation "P" => mean S t k b
local notation "q" =>
  Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing S t k b
local notation "m" => mass S t k b
local notation "μS" => sliceHaar3D G S

theorem spectral_layer (x y : X) :
    ∑ i, wave S t k i x * wave S t k i y = layer S t k x y := by
  let _ : DecidableEq B := Classical.decEq _
  let h := gramSlice_isHermitian G S R t (K := k)
  let U : Matrix B B ℝ := h.eigenvectorUnitary.1
  have hu : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp h.eigenvectorUnitary.2).2
  let v := fun x : X ↦ fun i : B ↦ avgSliceFeat G R t i x
  change (Uᵀ *ᵥ v x) ⬝ᵥ (Uᵀ *ᵥ v y) = v x ⬝ᵥ v y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hu,
    Matrix.one_mulVec]

def power (n : ℕ) (i : B) := (E i / Λ) ^ n

def column (n : ℕ) (x : X) :=
  packet S t k b (fun i ↦ power S t k n i * u i x)

local notation "H" => column S t k b
local notation "a" => power S t k

theorem initial (x y : X) :
    H 0 x y = layer S t k x y / (V x * V y) := by
  simp only [column, packet, power, pow_zero, one_mul, relative]
  rw [← spectral_layer, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ div_mul_div_comm _ _ _ _

theorem column_cont (ht : 0 ≤ t) (hb : E b = Λ) (n : ℕ) (x : X) :
    Continuous (H n x) := packet_cont S t k ht hb _

theorem next_column (ht : 0 ≤ t) (hb : E b = Λ) (n : ℕ) (x : X) :
    P (H n x) = H (n + 1) x := by
  unfold column
  rw [mean_packet S t k ht hb]
  congr 1
  funext i
  unfold power Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D.ratio
  rw [pow_succ, mul_right_comm]

theorem column_nn (ht : 0 ≤ t) (hb : E b = Λ) (n : ℕ) (x y : X) :
    0 ≤ H n x y := by
  induction n generalizing y with
  | zero =>
    rw [initial]
    exact div_nonneg (layer_pos S t k ht x y).le
      (mul_nonneg (vacuum_pos S t k ht hb x).le (vacuum_pos S t k ht hb y).le)
  | succ n ih =>
    rw [← next_column S t k b ht hb]
    exact integral_nonneg fun z ↦ mul_nonneg (transition_pos S t k ht hb y z).le (ih z)

theorem paired (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (n : ℕ) (x : X) :
    q f (H n x) = packet S t k b (fun i ↦ a n i * q f (u i)) x := by
  unfold column packet
  rw [pairing_linear S t k b hf (relative_cont S t k ht hb)]
  exact Finset.sum_congr rfl fun i _ ↦ mul_right_comm _ _ _

theorem paired_step (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (n : ℕ) (x : X) : q f (H (n + 1) x) = q (P f) (H n x) := by
  rw [paired S t k b ht hb hf, paired S t k b ht hb (mean_cont S t k ht hb hf)]
  apply congrArg (fun c ↦ packet S t k b c x)
  funext i
  rw [pairing_step S t k b ht hb hf]
  unfold power
  rw [pow_succ, mul_assoc]

end Columns

section Suppression

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
variable {ι : Type} [Fintype ι]
local notation "X" => Config S
local notation "B" => Modes S k
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "u" => relative S t k b
local notation "P" => mean S t k b
local notation "q" =>
  Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing S t k b
local notation "m" => mass S t k b
local notation "H" => column S t k b
local notation "μS" => sliceHaar3D G S

def Bessel (f : ι → X → ℝ) :=
  ∀ c : ι → ℝ, m (fun y ↦ (∑ i, c i * f i y) ^ 2) ≤ Λ * ∑ i, c i ^ 2

def Suppressed (f : ι → X → ℝ) (d : ℝ) :=
  ∀ c : ι → ℝ, ∀ x, P (fun y ↦ ∑ i, c i * f i y) x ≤
    d * P (fun y ↦ |∑ i, c i * f i y|) x

theorem column_test (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    {d : ℝ} (h : ∀ x, P f x ≤ d * P (fun y ↦ |f y|) x)
    (n : ℕ) (x : X) :
    q f (H (n + 1) x) ≤ d * q (fun y ↦ |f y|) (H (n + 1) x) := by
  rw [paired_step S t k b ht hb hf, paired_step S t k b ht hb hf.abs]
  let w := weight S t k b
  have hc := column_cont S t k b ht hb n x
  have hw := weight_cont S t k b
  have hi : Integrable (fun y ↦ w y * (P f y * H n x y)) μS :=
    cInt (hw.mul ((mean_cont S t k ht hb hf).mul hc))
  have hi' : Integrable (fun y ↦ w y * (P (fun z ↦ |f z|) y * H n x y)) μS :=
    cInt (hw.mul ((mean_cont S t k ht hb hf.abs).mul hc))
  unfold Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing mass
  rw [← integral_const_mul]
  refine integral_mono hi (hi'.const_mul d) fun y ↦ ?_
  dsimp only
  rw [mul_left_comm d, ← mul_assoc d]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h y)
    (column_nn S t k b ht hb n x y)) (sq_nonneg _)

theorem column_bessel (ht : 0 ≤ t) (hb : E b = Λ)
    {f : ι → Config S → ℝ} (hf : ∀ i, Continuous (f i))
    (hc : Bessel S t k b f) {d : ℝ} (hd : Suppressed S t k b f d) (n : ℕ) (x : X) :
    ∑ i, q (f i) (H (n + 1) x) ^ 2 ≤
      d ^ 2 * Λ * m (fun y ↦ H (n + 1) x y ^ 2) := by
  let z := H (n + 1) x
  let c := fun i ↦ q (f i) z
  let A := ∑ i, c i ^ 2
  let F := fun y ↦ ∑ i, c i * f i y
  have hz := column_cont S t k b ht hb (n + 1) x
  have ha : q F z = A := by
    rw [pairing_swap S t k b]
    unfold F
    rw [pairing_linear S t k b hz hf]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pairing_swap S t k b z, sq]
  have hF : Continuous F := continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hf i)
  have he : A ≤ d * q (fun y ↦ |F y|) z :=
    ha.symm.le.trans (column_test S t k b ht hb hF (hd c) n x)
  have hp := mass_nonneg S t k b (f := fun y ↦ z y ^ 2) (fun y ↦ sq_nonneg _)
  have hs := schwarz S t k b hF.abs hz
  simp only [sq_abs] at hs
  have hg : q (fun y ↦ |F y|) z ^ 2 ≤ (Λ * A) * m (fun y ↦ z y ^ 2) :=
    hs.trans (mul_le_mul_of_nonneg_right (hc c) hp)
  change A ≤ d ^ 2 * Λ * m (fun y ↦ z y ^ 2)
  rcases (show 0 ≤ A from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).eq_or_lt with ha₀ | ha₀
  · rw [← ha₀]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (gramTopEig_pos G R ht S k).le) hp
  have hu := pow_le_pow_left₀ ha₀.le he 2
  rw [mul_pow] at hu
  apply le_of_mul_le_mul_right _ ha₀
  linarith only [hu.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg d))]

end Suppression

section Thermal

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
variable {ι : Type} [Fintype ι]
local notation "X" => Config S
local notation "B" => Modes S k
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "u" => relative S t k b
local notation "q" =>
  Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D.pairing S t k b
local notation "m" => mass S t k b
local notation "H" => column S t k b
local notation "a" => power S t k
local notation "μS" => sliceHaar3D G S

theorem norm_column (ht : 0 ≤ t) (hb : E b = Λ) (n : ℕ) (x : X) :
    m (fun y ↦ H n x y ^ 2) = ∑ i, (a n i ^ 2 * E i) * u i x ^ 2 := by
  unfold column mass weight
  rw [packet_norm S t k ht hb]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem thermal_value (ht : 0 ≤ t) (n : ℕ) (i : B) :
    a n i ^ 2 * E i * E i = Λ ^ 2 * a (2 * (n + 1)) i := by
  unfold power
  rw [mul_comm 2 (n + 1), pow_mul, pow_succ _ n, mul_pow, div_pow _ _ 2]
  have hp := gramTopEig_pos G R ht S k
  field_simp

theorem column_trace (ht : 0 ≤ t) (hb : E b = Λ) (n : ℕ) :
    m (fun x ↦ m (fun y ↦ H n x y ^ 2)) = Λ ^ 2 * ∑ i, a (2 * (n + 1)) i := by
  simp_rw [norm_column S t k b ht hb]
  rw [mass_linear S t k b (F := fun i y ↦ u i y ^ 2)
    (fun i ↦ (relative_cont S t k ht hb i).pow 2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [relative_mass S t k b ht hb i, thermal_value S t k ht]

theorem paired_trace (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (n : ℕ) :
    m (fun x ↦ q f (H n x) ^ 2) =
      Λ ^ 2 * ∑ i, a (2 * (n + 1)) i * component S t k b f i := by
  simp_rw [paired S t k b ht hb hf]
  unfold mass weight
  rw [packet_norm S t k ht hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← thermal_value S t k ht, component]
  by_cases he : E i = 0
  · simp [he]
  field_simp

theorem family_trace (ht : 0 ≤ t) (hb : E b = Λ) {f : ι → Config S → ℝ}
    (hf : ∀ i, Continuous (f i)) (n : ℕ) :
    m (fun x ↦ ∑ i, q (f i) (H n x) ^ 2) =
      Λ ^ 3 * detected S t k b f univ (2 * (n + 1)) := by
  have hc (i : ι) : Continuous (fun x ↦ q (f i) (H n x) ^ 2) := by
    simp_rw [paired S t k b ht hb (hf i)]
    exact (packet_cont S t k ht hb _).pow 2
  have he := mass_linear S t k b hc (fun _ ↦ 1)
  simp only [one_mul] at he
  rw [he]
  simp_rw [paired_trace S t k b ht hb (hf _)]
  rw [← Finset.mul_sum, sum_comm]
  unfold detected visibility
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  unfold power
  have hp := gramTopEig_pos G R ht S k
  field_simp

theorem thermal_suppression (ht : 0 ≤ t) (hb : E b = Λ) {f : ι → Config S → ℝ}
    (hf : ∀ i, Continuous (f i)) (hc : Bessel S t k b f) {d : ℝ}
    (hd : Suppressed S t k b f d) (n : ℕ) :
    detected S t k b f univ (2 * (n + 2)) ≤ d ^ 2 * ∑ i, a (2 * (n + 2)) i := by
  have h₁ : Continuous (fun x ↦ ∑ i, q (f i) (H (n + 1) x) ^ 2) := by
    apply continuous_finsetSum
    intro i _
    simp_rw [paired S t k b ht hb (hf i)]
    exact (packet_cont S t k ht hb _).pow 2
  have h₂ : Continuous (fun x ↦ m (fun y ↦ H (n + 1) x y ^ 2)) := by
    simp_rw [norm_column S t k b ht hb]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((relative_cont S t k ht hb i).pow 2)
  have h : m (fun x ↦ ∑ i, q (f i) (H (n + 1) x) ^ 2) ≤
      d ^ 2 * Λ * m (fun x ↦ m (fun y ↦ H (n + 1) x y ^ 2)) := by
    unfold mass
    rw [← integral_const_mul]
    refine integral_mono (cInt ((weight_cont S t k b).mul h₁))
      (cInt (continuous_const.mul ((weight_cont S t k b).mul h₂))) fun x ↦ ?_
    dsimp only
    rw [mul_left_comm (d ^ 2 * Λ)]
    exact mul_le_mul_of_nonneg_left (column_bessel S t k b ht hb hf hc hd n x) (sq_nonneg _)
  rw [family_trace S t k b ht hb hf, column_trace S t k b ht hb] at h
  apply le_of_mul_le_mul_left _ (pow_pos (gramTopEig_pos G R ht S k) 3)
  exact h.trans_eq (by ring)

end Thermal

section Exterior

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {I ι : Type} [Fintype I] [Fintype ι]
variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) I)
variable (t : ℝ) {j : ℕ} (b : Modes S (4 * j))
local notation "X" => Config S
local notation "Y" => (I → G)
local notation "σ" => Measure.pi (fun _ : I ↦ probHaar G)
local notation "E" => gramEig G S R t (4 * j)
local notation "Λ" => gramTopEig G S R t (4 * j)

def tests (F : ι → X → Y → ℝ) (r : ι) := observed D (F r)

structure ExteriorTests (F : ι → X → Y → ℝ) : Prop where
  cont : ∀ r, Continuous (Function.uncurry (F r))
  outside : ∀ r, PrivateLinks D (F r)
  centered : ∀ r, Centered (F r)
  bessel : Bessel S t (4 * j) b (tests D F)

variable {D t b} {F : ι → Config S → (I → G) → ℝ}

theorem ExteriorTests.read (h : ExteriorTests D t b F) (i : ι) :
    Continuous (tests D F i) := observed_cont D (h.cont i)

theorem ExteriorTests.suppressed (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ i, 8192 * j ^ 2 ≤ D.len i)
    (hb : E b = Λ) (h : ExteriorTests D t b F) :
    Suppressed S t (4 * j) b (tests D F) (contraction (charge j S I)) := by
  intro c x
  let T := fun (y : X) (z : Y) ↦ ∑ i, c i * F i y z
  have hc : Continuous (Function.uncurry T) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (h.cont i)
  have he : PrivateLinks D T := by
    intro p r hr U g
    funext z
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (c i * ·) (congrFun (h.outside i p r hr U g) z)
  have hz : Centered T := by
    intro y
    have hi (i : ι) : Integrable (fun z ↦ c i * F i y z) σ :=
      cInt (continuous_const.mul ((h.cont i).comp (continuous_const.prodMk continuous_id')))
    unfold washed T
    rw [integral_finsetSum _ fun i _ ↦ hi i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (h.centered i y)
  exact (le_abs_self _).trans (centered_prediction D hj ht hS hd hl hb hc he hz x)

theorem exterior_detected (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ i, 8192 * j ^ 2 ≤ D.len i)
    (hb : E b = Λ) (h : ExteriorTests D t b F) (s : Finset (Modes S (4 * j)))
    {L : ℕ} (hL : 4 ≤ L) (he : 2 * (L / 2) = L) :
    detected S t (4 * j) b (tests D F) s L ≤
      contraction (charge j S I) ^ 2 * ∑ i, (E i / Λ) ^ L := by
  have hp := (band_bound hj ht).1.le
  have hm := thermal_suppression S t (4 * j) b hp hb h.read h.bessel
    (h.suppressed hj ht hS hd hl hb) (L / 2 - 2)
  rw [show 2 * (L / 2 - 2 + 2) = L by omega] at hm
  refine le_trans ?_ hm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦
    mul_nonneg (pow_nonneg (div_nonneg (gramEig_nonneg G S R t _ i)
      (gramTopEig_pos G R hp S _).le) _) (visibility_nn hp i)

end Exterior

section Scale

open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (trace_tail)
open Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D (excited)

variable (B : ℕ) [NeZero B] {j : ℕ} {t : ℝ}
local notation "L" => 2 ^ j * B
local notation "S" => space (2 ^ j * B)
local notation "E" => gramEig G (space (2 ^ j * B)) R t (4 * j)
local notation "Λ" => gramTopEig G (space (2 ^ j * B)) R t (4 * j)

theorem all_weights (hj : 120 ≤ j) (ht : t ∈ band j) :
    ∑ i, (E i / Λ) ^ L ≤ lowTrace B j t + Real.exp (-40 * ((L : ℕ) : ℝ) ^ 3) := by
  let r := fun i ↦ E i / Λ
  let cut := fun i ↦ r i ≤ Real.exp (-512 * ((L : ℕ) : ℝ) ^ 2)
  have hu : j ≤ L := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos B))
  rw [← sum_filter_add_sum_filter_not univ cut (fun i ↦ r i ^ L), add_comm]
  exact add_le_add le_rfl (trace_tail hj hu ht)

variable {I ι : Type} [Fintype I] [Fintype ι]
variable {D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle
    (cons4 3 (space (2 ^ j * B))) I}
variable {b : label (2 ^ j * B) j} {F : ι → Config (space (2 ^ j * B)) → (I → G) → ℝ}

theorem exterior_fraction (hj : 120 ≤ j) (ht : t ∈ band j)
    (hd : Middle D) (hl : ∀ i, 8192 * j ^ 2 ≤ D.len i)
    (hb : E b = Λ) (h : ExteriorTests D t b F) :
    seen L j t b (tests D F) ≤ (2 * price B j) ^ 2 *
      (lowTrace B j t + Real.exp (-40 * ((L : ℕ) : ℝ) ^ 3)) := by
  have hu : j ≤ L := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos B))
  have hS : ∀ i, 2 ≤ S i := by intro i; change 2 ≤ 2 * (2 ^ j * B); omega
  have he : 2 * (L / 2) = L := by
    have hdv : 2 ∣ 2 ^ j * B := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    exact Nat.mul_div_cancel' hdv
  refine (exterior_detected hj ht hS hd hl hb h (excited L j t b) (by omega) he).trans ?_
  have hc := at_scale B j D (fun r ↦ lt_of_lt_of_le (by positivity) (hl r))
  have hz := charge_nn («S» := space (2 ^ j * B)) (P := I) j
  have ha := pow_le_pow_left₀ (contraction_nn hz) ((contraction_le hz).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))) 2
  have hp := (band_bound hj ht).1.le
  exact mul_le_mul ha (all_weights B hj ht)
    (Finset.sum_nonneg fun i _ ↦ pow_nonneg (div_nonneg
      (gramEig_nonneg G S R t _ i) (gramTopEig_pos G R hp S _).le) _) (sq_nonneg _)

theorem missed_fraction (hj : 120 ≤ j) (ht : t ∈ band j)
    (hp : price B j ≤ 1 / 300) (hd : Middle D) (hl : ∀ i, 8192 * j ^ 2 ≤ D.len i)
    (hb : E b = Λ) (h : ExteriorTests D t b F)
    (hx : 1 + 1 / 94 < lowTrace B j t) :
    lowTrace B j t / 96 < remaining L j t b (tests D F) ∧
    1 / 95 < remaining L j t b (tests D F) := by
  have h₀ := exterior_fraction B hj ht hd hl hb h
  have he := exact_trace B (f := tests D F) (band_bound hj ht).1.le hb
  have h₁ : 0 ≤ price B j := by unfold price; positivity
  have h₂ : (2 * price B j) ^ 2 ≤ (1 / 150 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hp]) _
  have h₃ : Real.exp (-40 * ((L : ℕ) : ℝ) ^ 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hn : 0 ≤ ((L : ℕ) : ℝ) ^ 3 := by positivity
      linarith only [hn])
  have h₄ : 0 ≤ lowTrace B j t + Real.exp (-40 * ((L : ℕ) : ℝ) ^ 3) :=
    add_nonneg (by linarith only [hx]) (Real.exp_pos _).le
  have hv := h₀.trans (mul_le_mul h₂ (add_le_add le_rfl h₃) h₄ (sq_nonneg _))
  constructor <;> linarith only [hv, he, hx]

theorem late_exterior :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ band n,
      ∀ {I' ι' : Type} [Fintype I'] [Fintype ι']
        {D' : Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle
          (cons4 3 (space (2 ^ n * B))) I'},
        Middle D' → (∀ i, 8192 * n ^ 2 ≤ D'.len i) →
        ∀ {c : label (2 ^ n * B) n} {T : ι' → Config (space (2 ^ n * B)) → (I' → G) → ℝ},
        gramEig G (space (2 ^ n * B)) R s (4 * n) c =
          gramTopEig G (space (2 ^ n * B)) R s (4 * n) →
        ExteriorTests D' s c T → 1 + 1 / 94 < lowTrace B n s →
        lowTrace B n s / 96 < remaining (2 ^ n * B) n s c (tests D' T) ∧
        1 / 95 < remaining (2 ^ n * B) n s c (tests D' T) := by
  filter_upwards [eventually_ge_atTop 120, (price_summable B).tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 300))] with n hn hp
  intro s hs I' ι' inst₁ inst₂ D' hd hl c T hc h hx
  exact missed_fraction B hn hs (le_of_lt hp) hd hl hc h hx

end Scale

end Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D
