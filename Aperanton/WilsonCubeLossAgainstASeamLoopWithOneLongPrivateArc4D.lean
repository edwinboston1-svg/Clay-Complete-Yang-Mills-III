/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
import Aperanton.ContinuumO4Restoration4D
import Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
import Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
import Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Normalized response to a Wilson loop with a private straight piece

In the full-trace periodic SU(2) law a straight product of length 2^(k+b),
2^k ≥ 768 β, has conditional Haar error δ=(1/2)^(2^b). We turn the actual
conditional integral into a bound on squared correlations with every
centered continuous exterior insertion, with factor 4δ². The closing
transport is allowed to depend on all the other links. In particular this
applies to arbitrary signed smearings of the rescaled 24-face cube.
Along the specified two-loop schedule m=2j+q one may take k=b=j for all
large j. The physical length is fixed. The loss beats every power of 1/a.

The estimate is an upper bound on this choice of seam probe. It says
nothing against a signal on the full seam or from flowed observables.

A separate estimate for the full Wilson slab uses a partition defect at
the same coupling. It gives one actual row and a bound on the entire
orthogonal complement, conditional on that finite-volume test.
-/

noncomputable section
namespace Aperanton.WilsonCubeLossAgainstASeamLoopWithOneLongPrivateArc4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
  (wire Outside line_identity line_cont lineDensity line_density line_decay path_cont)
open Aperanton.ContinuumO4Restoration4D Aperanton.ClayMillenniumSpec4D
open Aperanton.WilsonTimeSymmetries4D

set_option autoImplicit false

local notation "G" => SU2Group
local notation "μ₀" => probHaar SU2Group

/-- The error of each doubling is squared. -/
def loss (b : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 ^ b : ℕ)

theorem loss_half (b : ℕ) : loss b ≤ 1 / 2 := by
  unfold loss
  calc
    _ ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
    _ = _ := pow_one _

/-- A quadratic test before integration. The term on the left is integrated
against Haar, with no Wilson density remaining in it. -/
theorem row_quadratic {d δ : ℝ} (hd : |d - 1| ≤ δ) (hs : δ ≤ 1 / 2) (a y t : ℝ) :
    (-2 * t) * (a * y) ≤ d * ((t * t) * a ^ 2 + (4 * δ ^ 2) * y ^ 2 +
      (-2 * t) * (a * y)) := by
  have hh : (1 / 2 : ℝ) ≤ d := by linarith [(abs_le.mp hd).1]
  have hd2 : (d - 1) ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hm := mul_le_mul_of_nonneg_right hh
    (by rw [← sq]; positivity : (0 : ℝ) ≤ (t * t) * a ^ 2 + 4 * δ ^ 2 * y ^ 2)
  have hn := mul_le_mul_of_nonneg_right hd2 (sq_nonneg y)
  linear_combination hm + 2 * hn + (1 / 2) * sq_nonneg (t * a - 2 * (d - 1) * y)

variable {N : Fin 4 → ℕ} [∀ j, NeZero (N j)]
local notation "X" => (Link4D N → G)
variable (β : ℝ) (i : Fin 4) (x : Site4D N)
local notation "E" => ymExpect4D G chi β N

private theorem cont_chi : Continuous chi := continuous_charPlaq G su2FundRep

/-- The Wilson marginal, with all orientations and the whole exterior retained.
The Haar mean of the reading must be constant in the exterior. -/
theorem arc_response (hN : ∀ j, 2 ≤ N j) (hβ : 0 ≤ β) {k b : ℕ}
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hl : 2 ^ (k + b) ≤ N i)
    {A : X → ℝ} (ca : Continuous A) (za : E A = 0)
    (oa : ∀ r < 2 ^ (k+b), ∀ U : X, ∀ z : G,
      A (Function.update U (wire i x r) z) = A U)
    {h : X → G → ℝ} (ch : Continuous (Function.uncurry h))
    (oh : Outside i x (2 ^ (k+b)) h) {m : ℝ} (mh : ∀ U, (∫ z, h U z ∂μ₀) = m) :
    (E (fun U ↦ A U * h U (axisPathHolonomy U i (2 ^ (k+b)) x))) ^ 2 ≤
    4 * loss b ^ 2 * E (fun U ↦ A U ^ 2) *
      E (fun U ↦ h U (axisPathHolonomy U i (2 ^ (k+b)) x) ^ 2) := by
  let H : X → ℝ := fun U ↦ h U (axisPathHolonomy U i (2 ^ (k+b)) x)
  have cH : Continuous H := ch.comp (continuous_id'.prodMk (path_cont i x _))
  let α := E (fun U ↦ A U ^ 2)
  let γ := E (fun U ↦ A U * H U)
  let σ := E (fun U ↦ H U ^ 2)
  have pol (t : ℝ) : 0 ≤ α * (t * t) + (-2 * γ) * t + (4 * loss b ^ 2) * σ := by
    let F : X → G → ℝ := fun U z ↦
      (t * t) * A U ^ 2 + (4 * loss b ^ 2) * h U z ^ 2 + (-2 * t) * (A U * h U z)
    have cf : Continuous (Function.uncurry F) :=
      ((continuous_const.mul ((ca.comp continuous_fst).pow 2)).add
        (continuous_const.mul (ch.pow 2))).add
          (continuous_const.mul ((ca.comp continuous_fst).mul ch))
    have ofree : Outside i x (2 ^ (k+b)) F := by
      intro r hr U z
      funext y
      unfold F
      rw [oa r hr, oh r hr]
    have low : E (fun U ↦ ((-2 * t) * m) * A U) ≤
        E (fun U ↦ F U (axisPathHolonomy U i (2 ^ (k+b)) x)) := by
      rw [line_identity β i x hl cf ofree]
      refine ymExpect4D_mono G cont_chi β N (continuous_const.mul ca)
        (continuous_integral_compact μ₀ (fun U z ↦ lineDensity β i x (k+b) U z * F U z)
          ((line_cont β i x (k+b)).mul cf)) ?_
      intro U
      have huc : Continuous (h U) := ch.comp (continuous_const.prodMk continuous_id')
      have fuc : Continuous (F U) := cf.comp (continuous_const.prodMk continuous_id')
      calc
        _ = ∫ z, (-2 * t) * (A U * h U z) ∂μ₀ := by
          rw [integral_const_mul, integral_const_mul, mh]
          ring
        _ ≤ _ := by
          refine integral_mono
            ((continuous_const.mul (continuous_const.mul huc)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (((line_density β i x (k+b) U).cont.mul fuc).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) ?_
          intro z
          exact row_quadratic (line_decay β i x hN hβ hk b U z) (loss_half b) (A U) (h U z) t
    rw [ymExpect4D_const_mul, za, mul_zero] at low
    change 0 ≤ E (fun U ↦ (t * t) * A U ^ 2 + (4 * loss b ^ 2) * H U ^ 2 +
      (-2 * t) * (A U * H U)) at low
    have c₁ : Continuous (fun U ↦ (t * t) * A U ^ 2) := continuous_const.mul (ca.pow 2)
    have c₂ : Continuous (fun U ↦ (4 * loss b ^ 2) * H U ^ 2) :=
      continuous_const.mul (cH.pow 2)
    have c₃ : Continuous (fun U ↦ (-2 * t) * (A U * H U)) :=
      continuous_const.mul (ca.mul cH)
    have c₁₂ : Continuous (fun U ↦ (t * t) * A U ^ 2 + (4 * loss b ^ 2) * H U ^ 2) :=
      c₁.add c₂
    rw [ymExpect4D_add G cont_chi β N c₁₂ c₃, ymExpect4D_add G cont_chi β N c₁ c₂,
      ymExpect4D_const_mul, ymExpect4D_const_mul, ymExpect4D_const_mul] at low
    change 0 ≤ (t * t) * α + (4 * loss b ^ 2) * σ + (-2 * t) * γ at low
    linear_combination low
  have hd := discrim_le_zero pol
  unfold discrim at hd
  change γ ^ 2 ≤ 4 * loss b ^ 2 * α * σ
  linear_combination (1 / 4) * hd

/-- The closure R is a function of the other links. A constant R is allowed. -/
def closedReading (n : ℕ) (R : X → G) (ψ : G → ℝ) (U : X) : ℝ :=
  ψ (axisPathHolonomy U i n x * R U)

/-- Subtract the actual normalized Wilson expectation. -/
def centre (F : X → ℝ) (U : X) : ℝ := F U - E F

theorem centred_arc (hN : ∀ j, 2 ≤ N j) (hβ : 0 ≤ β) {k b : ℕ}
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hl : 2 ^ (k + b) ≤ N i)
    {A : X → ℝ} (ca : Continuous A)
    (oa : ∀ r < 2 ^ (k+b), ∀ U : X, ∀ z : G,
      A (Function.update U (wire i x r) z) = A U)
    {R : X → G} (cr : Continuous R)
    (hr : ∀ r < 2 ^ (k+b), ∀ U : X, ∀ z : G,
      R (Function.update U (wire i x r) z) = R U)
    {ψ : G → ℝ} (cp : Continuous ψ) :
    let L := closedReading i x (2 ^ (k+b)) R ψ
    (E (fun U ↦ centre β A U * centre β L U)) ^ 2 ≤
      4 * loss b ^ 2 * E (fun U ↦ centre β A U ^ 2) * E (fun U ↦ centre β L U ^ 2) := by
  let L := closedReading i x (2 ^ (k+b)) R ψ
  let f : G → ℝ := fun z ↦ ψ z - E L
  have cf : Continuous f := cp.sub continuous_const
  have cz : E (centre β A) = 0 := by
    unfold centre
    rw [ymExpect4D_sub G cont_chi β N ca continuous_const, ymExpect4D_const G cont_chi, sub_self]
  have cA : Continuous (centre β A) := ca.sub continuous_const
  refine arc_response β i x hN hβ hk hl cA cz ?_
    (h := fun U z ↦ f (z * R U)) ?_ ?_ (m := ∫ z, f z ∂μ₀) ?_
  · intro r hlt U z
    unfold centre
    rw [oa r hlt U z]
  · exact cf.comp (continuous_snd.mul (cr.comp continuous_fst))
  · intro r hlt U z
    funext y
    change f (y * R (Function.update U (wire i x r) z)) = f (y * R U)
    rw [hr r hlt U z]
  · intro U
    exact integral_mul_right_eq_self (μ := μ₀) f (R U)

/-- Signed cell weights can include the exact integrals of a spacetime test. -/
def cubeSum {ι : Type} (s : Finset ι) (w : ι → ℝ) (y : ι → Site4D N)
    (a : ℝ) (U : X) : ℝ :=
  ∑ j ∈ s, w j * plaqCubeCellField chi (y j) U / (4 * a ^ 4)

theorem cubeSum_away {ι : Type} (s : Finset ι) (w : ι → ℝ) (y : ι → Site4D N)
    (a : ℝ) {n : ℕ}
    (sep : ∀ j ∈ s, ∀ r < n, ¬ SiteNear4D N 1 (y j) (wire i x r).1)
    (r : ℕ) (hr : r < n) (U : X) (z : G) :
    cubeSum s w y a (Function.update U (wire i x r) z) = cubeSum s w y a U := by
  unfold cubeSum
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have he := plaqCubeCellField_local chi (y j) (Function.update U (wire i x r) z) U
    (fun e h ↦ by
      have hn : e ≠ wire i x r := by
        intro heq
        subst e
        exact sep j hj r hr h
      exact Function.update_of_ne hn _ _)
  rw [he]

/-- An unconditional finite Wilson upper bound. The left side is the squared
seam response and the last two factors on the right are ordinary variances.
No estimate on a reflected covariance is assumed. -/
theorem cube_response (hN : ∀ j, 2 ≤ N j) (hβ : 0 ≤ β) {k b : ℕ}
    (hk : 768 * β ≤ (2 : ℝ) ^ k) (hl : 2 ^ (k + b) ≤ N i)
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (y : ι → Site4D N) (a : ℝ)
    (sep : ∀ j ∈ s, ∀ r < 2 ^ (k+b), ¬ SiteNear4D N 1 (y j) (wire i x r).1)
    {R : X → G} (cr : Continuous R)
    (hr : ∀ r < 2 ^ (k+b), ∀ U : X, ∀ z : G,
      R (Function.update U (wire i x r) z) = R U)
    {ψ : G → ℝ} (cp : Continuous ψ) :
    let L := centre β (closedReading i x (2 ^ (k+b)) R ψ)
    let F := centre β (cubeSum s w y a)
    (E (fun U ↦ F U * L U)) ^ 2 ≤
      4 * loss b ^ 2 * E (fun U ↦ F U ^ 2) * E (fun U ↦ L U ^ 2) := by
  have ca : Continuous (cubeSum s w y a) := by
    unfold cubeSum
    exact continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_plaqCubeCellField cont_chi (y j))).div_const _
  exact centred_arc β i x hN hβ hk hl ca (cubeSum_away i x s w y a sep) cr hr cp

omit [∀ j, NeZero (N j)] in
/-- The rescaling costs at most the total absolute cell mass divided by
4a⁴, before centering. This bound is deliberately insensitive to contact terms. -/
theorem cubeSum_abs {ι : Type} (s : Finset ι) (w : ι → ℝ) (y : ι → Site4D N)
    (a : ℝ) (U : X) :
    |cubeSum s w y a U| ≤ (∑ j ∈ s, |w j|) / (4 * a ^ 4) := by
  have ho : chi 1 = 2 := Aperanton.CentreFluxSU2Sectors4D.charPlaq_one
  have hf : ∀ z, |chi z| ≤ chi 1 := by
    intro z
    rw [ho]
    simpa only [Nat.cast_ofNat] using abs_charPlaq_le_dim G su2FundRep z
  unfold cubeSum
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * a ^ 4)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _)
      (abs_plaqCubeCellField_le chi hf (by rw [ho]; norm_num) (y j) U)) (by positivity)

/-- A crude variance bound for the actual centered insertion. -/
theorem cube_variance {ι : Type} (s : Finset ι) (w : ι → ℝ) (y : ι → Site4D N)
    (a : ℝ) :
    E (fun U ↦ centre β (cubeSum s w y a) U ^ 2) ≤
      (2 * ((∑ j ∈ s, |w j|) / (4 * a ^ 4))) ^ 2 := by
  let F := cubeSum s w y a
  let B := (∑ j ∈ s, |w j|) / (4 * a ^ 4)
  have cf : Continuous F := by
    unfold F cubeSum
    exact continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_plaqCubeCellField cont_chi (y j))).div_const _
  have hm : |E F| ≤ B := abs_ymExpect4D_le G cont_chi β N cf (cubeSum_abs s w y a)
  have hc : Continuous (centre β F) := cf.sub continuous_const
  have h := ymExpect4D_mono G cont_chi β N (hc.pow 2) (continuous_const (y := (2*B)^2))
    (fun U ↦ by
      change (F U - E F) ^ 2 ≤ (2 * B) ^ 2
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (cubeSum_abs s w y a U) hm))
  rw [ymExpect4D_const G cont_chi] at h
  exact h

open Filter Topology
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)

local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-- An elementary estimate with a fixed shift of the refinement level. -/
theorem linear_shift (C : ℝ) (q : ℕ) :
    ∀ᶠ j : ℕ in atTop, C * (((j + j + q : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ j := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (3 * |C|)
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (q+1), eventually_ge_atTop J]
    with j hj hq hjJ
  have hs : (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := by
    clear hq hjJ
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h4 : (4 : ℝ) ≤ j := by exact_mod_cast hj
      rw [pow_succ (2 : ℝ)]
      push_cast
      nlinarith [sq_nonneg ((j : ℝ) - 2)]
  have hC : 3 * |C| ≤ j := hJ.le.trans (Nat.cast_le.mpr hjJ)
  have hq' : (q : ℝ) + 1 ≤ j := by exact_mod_cast hq
  push_cast
  calc
    _ ≤ |C| * ((j : ℝ) + j + q + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * (3 * (j : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = 3 * |C| * j := by ring
    _ ≤ (j : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ _ := hs

/-- On the prescribed SU(2) coupling sequence the hypotheses for k=b=j hold
eventually at level j+j+q, with no cold-box assumption. -/
theorem schedule_ready {β₁ : ℝ} {e : ℕ → ℝ}
    (hc : 2 * faithfulOneLoopSlope F₂ ≤ β₁)
    (he : ∀ m : ℕ, -faithfulOneLoopSlope F₂ ≤ e m) (hz : Tendsto e atTop (𝓝 0))
    (q : ℕ) {M : ℕ} [NeZero M] (K : ℕ → ℕ) :
    ∀ᶠ j : ℕ in atTop,
      0 ≤ faithfulTwoLoopBetaSchedule F₂ β₁ e (j+j+q) ∧
      768 * faithfulTwoLoopBetaSchedule F₂ β₁ e (j+j+q) ≤ (2 : ℝ) ^ j ∧
      2 ^ (j+j) ≤ twoLoopTorusSide M K (j+j+q) ∧ 2 ≤ twoLoopTorusSide M K (j+j+q) := by
  let C := 2 * (faithfulOneLoopSlope F₂ * Real.log 2) + β₁
  have ht : Tendsto (fun j : ℕ ↦ j+j+q) atTop atTop :=
    tendsto_atTop_mono (f := fun j : ℕ ↦ j) (fun j ↦ by omega) tendsto_id
  have hp : 0 < faithfulOneLoopSlope F₂ := by
    have hpos := (F₂).hc_R_pos
    unfold faithfulOneLoopSlope
    positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [ht.eventually (faithfulTwoLoopBetaSchedule_eventually_linear_band F₂ hc he hz),
    linear_shift (768*C) q] with j hband hbound
  refine ⟨le_trans (by positivity) hband.1, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hband.2 (by norm_num : (0 : ℝ) ≤ 768)
    rw [mul_assoc] at hbound
    exact h.trans hbound
  · have h₁ : 2 ^ (j+j) ≤ dyadicConfBase M (j+j+q) := by
      unfold dyadicConfBase
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+j ≤ j+j+q)).trans
        (Nat.le_mul_of_pos_right _ (NeZero.pos M))
    unfold twoLoopTorusSide
    exact (h₁.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (K (j+j+q))))).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  · unfold twoLoopTorusSide
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _)
      (dyadicConfBase_pos (NeZero.pos M) _))

/-- The lattice arc used in schedule_ready has a fixed positive physical
length for positive ell. -/
theorem arc_length (ℓ : ℝ) (M j q : ℕ) :
    (2 : ℝ) ^ (j+j) * twoLoopSpacing ℓ M (j+j+q) =
      ℓ / ((2 : ℝ) ^ q * M) := by
  unfold twoLoopSpacing dyadicConfBase
  push_cast
  rw [pow_add (2 : ℝ) (j+j) q, mul_assoc, ← mul_div_assoc]
  exact mul_div_mul_left _ _ (by positivity)


/-- For every fixed power of the inverse mesh, even after that power is
charged, the straight-piece bound is eventually at most 2^(-j). -/
theorem loss_after_scaling (q d : ℕ) :
    ∀ᶠ j : ℕ in atTop, loss j * ((2 : ℝ) ^ (j+j+q)) ^ d ≤ (1/2 : ℝ) ^ j := by
  filter_upwards [linear_shift ((d : ℝ) + 1) q] with j hj
  have hn : (d + 1) * ((j+j+q) + 1) ≤ 2 ^ j := by exact_mod_cast hj
  have hl : j + (j+j+q)*d ≤ 2 ^ j := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm d] at hn
    omega
  have he : loss j ≤ (1/2 : ℝ) ^ (j + (j+j+q)*d) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  calc
    _ ≤ (1/2 : ℝ) ^ (j + (j+j+q)*d) * ((2 : ℝ) ^ (j+j+q)) ^ d :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      rw [pow_add, one_div_pow (2 : ℝ) ((j+j+q)*d), ← pow_mul, mul_assoc,
        one_div_mul_cancel (by positivity), mul_one]

/-! ## The full slice test at the same coupling

The private line is only one choice of reading. Here the quantifier runs over
all continuous slice waves orthogonal to one actual row. The estimate uses
the exponential kernel, with no character cutoff or sector selection.
-/

section Slab
open Aperanton.BondMoveDecimation4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

omit [SecondCountableTopology Y] in
private theorem subtract_projection {r f : Y → ℝ} (hr : Continuous r) (hf : Continuous f)
    (hf₀ : 0 < energy μ f) :
    let a := ∫ y, r y * f y ∂μ
    energy μ (fun y ↦ r y - (a / energy μ f) * f y) =
      energy μ r - a ^ 2 / energy μ f := by
  let a := ∫ y, r y * f y ∂μ
  let c := a / energy μ f
  have h : (fun y ↦ (r y - c * f y) ^ 2) =
      (fun y ↦ (r y ^ 2 - (2*c) * (r y * f y)) + c ^ 2 * f y ^ 2) := by
    funext y
    ring
  have i₁ : Integrable (fun y ↦ r y ^ 2) μ := integrable_of_continuous_compact μ (hr.pow 2)
  have i₂ : Integrable (fun y ↦ 2*c*(r y * f y)) μ :=
    (integrable_of_continuous_compact μ (hr.mul hf)).const_mul (2*c)
  have i₃ : Integrable (fun y ↦ c^2 * f y ^ 2) μ :=
    (integrable_of_continuous_compact μ (hf.pow 2)).const_mul (c^2)
  have i₄ : Integrable (fun y ↦ r y ^ 2 - 2*c*(r y * f y)) μ := i₁.sub i₂
  change (∫ y, (r y - c * f y) ^ 2 ∂μ) = energy μ r - a ^ 2 / energy μ f
  rw [h, integral_add i₄ i₃, integral_sub i₁ i₂, integral_const_mul, integral_const_mul]
  change energy μ r - 2*c*a + c^2 * energy μ f = _
  unfold c
  field_simp <;> ring

omit [SecondCountableTopology Y] in
private theorem row_bessel {r f g : Y → ℝ}
    (hr : Continuous r) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : 0 < energy μ f) (hg₀ : 0 < energy μ g)
    (ho : (∫ y, f y * g y ∂μ) = 0) :
    (∫ y, r y * f y ∂μ) ^ 2 / energy μ f +
      (∫ y, r y * g y ∂μ) ^ 2 / energy μ g ≤ energy μ r := by
  let c := (∫ y, r y * f y ∂μ) / energy μ f
  let p : Y → ℝ := fun y ↦ r y - c * f y
  have hp : Continuous p := hr.sub (continuous_const.mul hf)
  have he : (∫ y, p y * g y ∂μ) = ∫ y, r y * g y ∂μ := by
    simp only [p, sub_mul, mul_assoc c]
    have h₁ : Integrable (fun y ↦ r y * g y) μ := integrable_of_continuous_compact μ (hr.mul hg)
    have h₂ : Integrable (fun y ↦ c * (f y * g y)) μ :=
      (integrable_of_continuous_compact μ (hf.mul hg)).const_mul c
    rw [integral_sub h₁ h₂, integral_const_mul, ho, mul_zero, sub_zero]
  have hh := integral_mul_sq_le μ hp hg
  rw [he] at hh
  have hh' : (∫ y, r y * g y ∂μ) ^ 2 / energy μ g ≤ energy μ p :=
    (div_le_iff₀ hg₀).mpr (by simpa only [energy, sq] using hh)
  have hm : energy μ p = energy μ r - (∫ y, r y * f y ∂μ) ^ 2 / energy μ f :=
    subtract_projection μ hr hf hf₀
  rw [hm] at hh'
  exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp hh')

theorem capture_pair {w : Y → Y → ℝ} (hw : Continuous (Function.uncurry w))
    (hp : ∀ x y, 0 < w x y) {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : 0 < energy μ f) (hg₀ : 0 < energy μ g)
    (ho : (∫ y, f y * g y ∂μ) = 0) : capture μ w f + capture μ w g ≤ 1 := by
  have hg₁ := ((evolve_cont μ hw hg).pow 2).div_const (energy μ g)
  have hf₁ := ((evolve_cont μ hw hf).pow 2).div_const (energy μ f)
  have hi : Integrable (fun x ↦ evolve μ w f x ^ 2 / energy μ f) μ :=
    integrable_of_continuous_compact μ hf₁
  have hj : Integrable (fun x ↦ evolve μ w g x ^ 2 / energy μ g) μ :=
    integrable_of_continuous_compact μ hg₁
  have h : (∫ x, (evolve μ w f x ^ 2 / energy μ f + evolve μ w g x ^ 2 / energy μ g) ∂μ)
      ≤ ∫ x, energy μ (w x) ∂μ :=
    integral_mono (hi.add hj) (integrable_of_continuous_compact μ (rows_cont μ hw))
      (fun x ↦ row_bessel μ (hw.comp (continuous_const.prodMk continuous_id)) hf hg hf₀ hg₀ ho)
  rw [integral_add hi hj, integral_div, integral_div, rows_total μ hw] at h
  have hm := mass_pos μ hw hp
  calc
    _ = (energy μ (evolve μ w f) / energy μ f +
        energy μ (evolve μ w g) / energy μ g) / mass μ w := by
      unfold capture
      field_simp <;> ring
    _ ≤ _ := (div_le_one hm).mpr h


omit [SecondCountableTopology Y] [IsProbabilityMeasure μ] [TopologicalSpace Y]
  [CompactSpace Y] [BorelSpace Y] in
private theorem mode_capture {w : Y → Y → ℝ} {u : Y → ℝ} (hu : 0 < energy μ u)
    {l : ℝ} (he : ∀ x, evolve μ w u x = l * u x) :
    capture μ w u = l ^ 2 / mass μ w := by
  have h : energy μ (evolve μ w u) = l^2 * energy μ u := by
    unfold energy
    simp_rw [he, mul_pow, integral_const_mul]
  rw [capture, h, mul_div_mul_right _ _ hu.ne']

private theorem positive_mode {w : Y → Y → ℝ} (hw : Continuous (Function.uncurry w))
    (hp : ∀ x y, 0 < w x y) (hs : ∀ x y, w x y = w y x)
    {f g : Y → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x)
    (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    {l : ℝ} (hl : 0 < l) (he : ∀ x, evolve μ w g x = l * g x) :
    capture μ w f ≤ capture μ w g := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hf.div hg fun x ↦ (hg₀ x).ne').continuousOn
  let c := f a / g a
  have hle (x) : f x ≤ c * g x := (div_le_iff₀ (hg₀ x)).mp (ha (Set.mem_univ x))
  have hm := mass_pos μ hw hp
  have hf' := energy_pos μ hf hf₀
  have hg' := energy_pos μ hg hg₀
  have he' (n : ℕ) : ∀ x, evolve μ w ((evolve μ w)^[n] g) x = l * (evolve μ w)^[n] g x := by
    induction n with
    | zero => exact he
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      have h : evolve μ w ((evolve μ w)^[n] g) = fun y ↦ l * (evolve μ w)^[n] g y :=
        funext ih
      change (∫ y, w x y * evolve μ w ((evolve μ w)^[n] g) y ∂μ) = _
      calc
        _ = ∫ y, l * (w x y * (evolve μ w)^[n] g y) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [h]
          exact mul_left_comm _ _ _
        _ = _ := by rw [integral_const_mul]; rfl
  have hpos : 0 < capture μ w g := by rw [mode_capture μ hg' he]; positivity
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_between ((one_lt_div hpos).mpr h)
  obtain ⟨n,hn,hcost⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
      (eventually_ge_atTop (c ^ 2 * energy μ g / energy μ f)))).exists
  have hq₀ : 0 ≤ q := le_trans zero_le_one hq.le
  have hit := power_comparison μ hw hp hs hf hf₀ hg hg₀ hle hn hq₀
    ((div_le_iff₀ hf').mp hcost)
  obtain ⟨hc,hc₀⟩ := orbit_pos μ hw hp hg hg₀ n
  rw [mode_capture μ (energy_pos μ hc hc₀) (he' n), ← mode_capture μ hg' he] at hit
  exact (not_lt_of_ge hit) ((lt_div_iff₀ hpos).mp hq')

open Aperanton.FifteenDoubles4D
open Aperanton.BarThirtyOneTwoHundredths4D Aperanton.EachZoom4D
local notation "σ" m:max => sliceHaar3D SU2Group (spatial m)
local notation "W" t:max m:max => wilsonSlab su2GaugeCarrier t (spatial m) m

/-- Exact half-period 2(m+1) and spatial side 4(m+1). The defect determines
a single row which works simultaneously for every orthogonal wave. -/
theorem slab_complement {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ∃ y : WilsonSlice G m,
      Real.exp (-swapDefect4D G chi t (2 * (m+1))) ≤
        capture (σ m) (W t m) ((W t m) y) ∧
      ∀ g : WilsonSlice G m → ℝ, Continuous g → 0 < energy (σ m) g →
      (∫ z, (W t m) y z * g z ∂(σ m)) = 0 →
      capture (σ m) (W t m) ((W t m) y) + capture (σ m) (W t m) g ≤ 1 := by
  obtain ⟨y,hy⟩ := wilson_pin_exists su2GaugeCarrier t m ht
  have hc := wilsonLayer_continuous su2GaugeCarrier t (spatial m)
  have hw : Continuous (Function.uncurry (W t m)) := continuous_slab (σ m) hc m
  have hp : ∀ x z, 0 < (W t m) x z :=
    slab_pos (σ m) hc (wilsonLayer_pos su2GaugeCarrier t (spatial m)) m
  have hf : Continuous ((W t m) y) := hw.comp (continuous_const.prodMk continuous_id)
  have hs := slab_symm (σ m) hc (wilsonLayer_symm su2GaugeCarrier t (spatial m)) m
  rw [wilsonPin, pinned_eq (σ m) (w := W t m) hs] at hy
  exact ⟨y, hy, fun _ hg hg₀ ho ↦
    capture_pair (σ m) hw hp hf hg (energy_pos (σ m) hf (hp y)) hg₀ ho⟩

/-- On the actual exponential Wilson slab the comparison with a normalized
row costs (2/25)^(2^k) in squared norm. The small defect is required only
at the base side b at this very coupling. -/
theorem slab_at_scale {t : ℝ} (ht : 0 ≤ t) {b : ℕ}
    (hbase : swapDefect4D G chi t b ≤ 1 / 80)
    (k m : ℕ) (hside : 2 * (m+1) = 2 ^ k * b) :
    ∃ y : WilsonSlice G m,
      1 - 5/32 * (2/25 : ℝ) ^ (2 ^ k : ℕ) ≤ capture (σ m) (W t m) ((W t m) y) ∧
      27/32 ≤ capture (σ m) (W t m) ((W t m) y) ∧
      ∀ g : WilsonSlice G m → ℝ, Continuous g → 0 < energy (σ m) g →
      (∫ z, (W t m) y z * g z ∂(σ m)) = 0 →
      capture (σ m) (W t m) g ≤ (2/25 : ℝ) ^ (2 ^ k : ℕ) *
        capture (σ m) (W t m) ((W t m) y) := by
  obtain ⟨y,hy,hg⟩ := slab_complement ht m
  have hs := reached_wilson su2FundRep ht
  have h₀ : swapDefect4D G (fun z ↦ t * chi z) 1 b < 31 / 200 := by
    rw [defect_setting chi ht b]
    linarith
  have h := (kept_squares_mirrors hs h₀ k).2
  change 32 / 5 * swapDefect4D G (fun z ↦ t * chi z) 1 (2 ^ k * b) ≤
    (32 / 5 * swapDefect4D G (fun z ↦ t * chi z) 1 b) ^ (2 ^ k : ℕ) at h
  have hn := defect_nonneg hs b
  change 0 ≤ swapDefect4D G (fun z ↦ t * chi z) 1 b at hn
  rw [defect_setting chi ht b] at hn
  rw [defect_setting chi ht, defect_setting chi ht, ← hside] at h
  let r := (2/25 : ℝ) ^ (2 ^ k : ℕ)
  have hd : 32 / 5 * swapDefect4D G chi t (2 * (m+1)) ≤ r :=
    h.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hr : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh : 1 - 5/32 * r ≤ capture (σ m) (W t m) ((W t m) y) := by
    refine le_trans ?_ hy
    linarith only [hd, Real.add_one_le_exp (-swapDefect4D G chi t (2 * (m+1)))]
  have hl : 27/32 ≤ capture (σ m) (W t m) ((W t m) y) := by linarith only [hh, hr]
  refine ⟨y, hh, hl, fun g h₁ h₂ h₃ ↦ ?_⟩
  have h₄ := hg g h₁ h₂ h₃
  have h₅ : 5/32 ≤ capture (σ m) (W t m) ((W t m) y) := by linarith only [hl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₅ (show 0 ≤ r by unfold r; positivity))
  linarith only [h₄, hh]


/-- Test every wave orthogonal to a positive eigenfunction of the exact
slab, including waves without any sector label. Existence of that eigenpair
is not part of this assertion. -/
theorem full_slab_bound {t : ℝ} (ht : 0 ≤ t) {b : ℕ}
    (hbase : swapDefect4D G chi t b ≤ 1 / 80)
    (k m : ℕ) (hside : 2 * (m+1) = 2 ^ k * b)
    {v : WilsonSlice G m → ℝ} (hv : Continuous v) (hpv : ∀ x, 0 < v x)
    {l : ℝ} (hl : 0 < l) (he : ∀ x, evolve (σ m) (W t m) v x = l * v x)
    {u : WilsonSlice G m → ℝ} (hu : Continuous u) (hu₀ : 0 < energy (σ m) u)
    (ho : (∫ z, v z * u z ∂(σ m)) = 0) :
    energy (σ m) (evolve (σ m) (W t m) u) ≤
      (2/25 : ℝ) ^ (2 ^ k : ℕ) * l ^ 2 * energy (σ m) u := by
  have hc := wilsonLayer_continuous su2GaugeCarrier t (spatial m)
  have hw : Continuous (Function.uncurry (W t m)) := continuous_slab (σ m) hc m
  have hp : ∀ x z, 0 < (W t m) x z :=
    slab_pos (σ m) hc (wilsonLayer_pos su2GaugeCarrier t (spatial m)) m
  have hs := slab_symm (σ m) hc (wilsonLayer_symm su2GaugeCarrier t (spatial m)) m
  have hm := mass_pos (σ m) hw hp
  obtain ⟨y,hy,-,-⟩ := slab_at_scale ht hbase k m hside
  have hf : Continuous ((W t m) y) := hw.comp (continuous_const.prodMk continuous_id)
  have hmax := positive_mode (σ m) hw hp hs hf (hp y) hv hpv hl he
  have hv₀ := energy_pos (σ m) hv hpv
  have hpair := capture_pair (σ m) hw hp hv hu hv₀ hu₀ ho
  let r := (2/25 : ℝ) ^ (2 ^ k : ℕ)
  have h₁ : 1 - 5/32 * r ≤ capture (σ m) (W t m) v := hy.trans hmax
  have hr : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl' : 5/32 ≤ capture (σ m) (W t m) v := by linarith only [hr,h₁]
  have h₂ : capture (σ m) (W t m) u ≤ r * capture (σ m) (W t m) v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl' (show 0 ≤ r by unfold r; positivity))
    linarith only [h₁,hpair]
  rw [mode_capture (σ m) hv₀ he, capture, div_le_iff₀ (mul_pos hm hu₀)] at h₂
  refine le_trans h₂ ?_
  apply le_of_eq
  field_simp <;> ring

/-- Conversion to physical units. The slab has m+1 time steps while the
half-period used for the defect has 2(m+1) steps. -/
theorem physical_lower {t : ℝ} (ht : 0 ≤ t) {b : ℕ}
    (hbase : swapDefect4D G chi t b ≤ 1 / 80)
    (k m : ℕ) (hside : 2 * (m+1) = 2 ^ k * b)
    {v : WilsonSlice G m → ℝ} (hv : Continuous v) (hpv : ∀ x, 0 < v x)
    {l : ℝ} (hl : 0 < l) (he : ∀ x, evolve (σ m) (W t m) v x = l * v x)
    {u : WilsonSlice G m → ℝ} (hu : Continuous u) (hu₀ : 0 < energy (σ m) u)
    (ho : (∫ z, v z * u z ∂(σ m)) = 0)
    {a ℓ e : ℝ} (hℓ : 0 < ℓ) (ha : (b : ℝ) * a = ℓ)
    (hu' : ∀ x, evolve (σ m) (W t m) u x =
      (l * Real.exp (-((m : ℝ) + 1) * a * e)) * u x) :
    Real.log (25 / 2) / ℓ ≤ e := by
  have h := full_slab_bound ht hbase k m hside hv hpv hl he hu hu₀ ho
  let d := -((m : ℝ) + 1) * a * e
  have hi : energy (σ m) (evolve (σ m) (W t m) u) =
      (l * Real.exp d)^2 * energy (σ m) u := by
    unfold energy
    simp_rw [hu', mul_pow, integral_const_mul]
    rfl
  rw [hi, mul_pow, mul_comm ((2/25 : ℝ) ^ (2 ^ k : ℕ))] at h
  have h' := le_of_mul_le_mul_left (le_of_mul_le_mul_right h hu₀) (sq_pos_of_pos hl)
  have hs : (2 : ℝ) * (m + 1 : ℝ) = 2 ^ k * b := by exact_mod_cast hside
  have hd : d + d = -((2 : ℝ)^k * ℓ * e) := by
    unfold d
    rw [← ha, ← mul_assoc ((2 : ℝ)^k), ← hs]
    ring
  have hr : (2/25 : ℝ) ^ (2 ^ k : ℕ) = Real.exp (-((2 : ℝ)^k * Real.log (25/2))) := by
    rw [Real.exp_neg, show (2 : ℝ)^k = ((2 ^ k : ℕ) : ℝ) by norm_cast,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 25/2), ← inv_pow]
    norm_num
  rw [sq, ← Real.exp_add, hd, hr, Real.exp_le_exp, neg_le_neg_iff, mul_assoc] at h'
  exact (div_le_iff₀' hℓ).mpr (le_of_mul_le_mul_left h' (by positivity))


/-- A separate route at arbitrary spatial aspect ratio. The test p uses
two independent copies of the true opposite-cut law, each in a Wilson circle
of length 2(m+1). No ground state enters this test. -/
theorem replica_bound (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (t : ℝ) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) :
    let ν := sliceHaar3D G S
    let B := wilsonSlab su2GaugeCarrier t S m
    let P := endpointLaw ν B
    let p := ∫ z, 2 * eta B z ^ 2 / (1 + eta B z ^ 2) ∂(P.prod P)
    p ≤ q * (1 - p) →
    ∀ v : (Link3D S → G) → ℝ, Continuous v → (∀ x, 0 < v x) →
    ∀ l : ℝ, 0 < l → (∀ x, evolve ν B v x = l * v x) →
    ∀ u : (Link3D S → G) → ℝ, Continuous u → 0 < energy ν u →
    (∫ z, v z * u z ∂ν) = 0 →
    energy ν (evolve ν B u) ≤ q * l ^ 2 * energy ν u := by
  intro ν B P p ht v hv hv₀ l hl he u hu hu₀ ho
  have hc := wilsonLayer_continuous su2GaugeCarrier t S
  have hw : Continuous (Function.uncurry B) := continuous_slab ν hc m
  have hp : ∀ x z, 0 < B x z :=
    slab_pos ν hc (wilsonLayer_pos su2GaugeCarrier t S) m
  have hs : ∀ x z, B x z = B z x :=
    slab_symm ν hc (wilsonLayer_symm su2GaugeCarrier t S) m
  have hm := mass_pos ν hw hp
  obtain ⟨y,hy⟩ := pinned_witness ν hw hp
  rw [pinned_eq ν (w := B) hs] at hy
  have hf : Continuous (B y) := hw.comp (continuous_const.prodMk continuous_id)
  have hmax := positive_mode ν hw hp hs hf (hp y) hv hv₀ hl he
  have hv' := energy_pos ν hv hv₀
  have hpair := capture_pair ν hw hp hv hu hv' hu₀ ho
  have heq : p = 1 - mass ν (joinSlabs ν B B) / mass ν B ^ 2 := replica_identity ν hw hp hs
  have hvp : 1 - p ≤ capture ν B v := by linarith only [hy, hmax, heq]
  have hu' : capture ν B u ≤ q * capture ν B v := by
    refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left hvp hq))
    linarith only [hpair, hvp]
  rw [mode_capture ν hv' he, capture, div_le_iff₀ (mul_pos hm hu₀)] at hu'
  refine le_trans hu' ?_
  apply le_of_eq
  field_simp <;> ring

end Slab

end Aperanton.WilsonCubeLossAgainstASeamLoopWithOneLongPrivateArc4D
end
