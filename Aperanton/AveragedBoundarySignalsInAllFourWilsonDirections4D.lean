import Aperanton.LocalConditionalProjectionsOfABoundedWilsonSignal4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D

/-!
# A time average of a bounded Wilson signal

Keep the temporal bonds as well as the spatial slices. On each triple
align the two neighbors with its middle slice. A whole outer star
contains the effects of changing one temporal bond.

The conditional projections preserve correlations with the future.
Averaging over the middle slices keeps a fixed variance and gives a
bound of order inverse length squared on the sum of the prediction
errors for all spatial and temporal bonds.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D (raw_same)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (pair Invariant patch)
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D
open Aperanton.LocalConditionalProjectionsOfABoundedWilsonSignal4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)

namespace Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Path

variable {D : Type} {N : ℕ}

abbrev Path (D : Type) (N : ℕ) := Fin (N + 1) → D

def tick (N i : ℕ) : Fin (N + 1) := ⟨min i N, by omega⟩

def coord (i : ℕ) (x : Path D N) := x (tick N i)

theorem tick_inj {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    tick N i = tick N j ↔ i = j := by
  simp [tick, Fin.ext_iff, min_eq_left hi, min_eq_left hj]

def Early (n : ℕ) (f : Path D N → ℝ) :=
  ∀ x y, (∀ i ≤ n, coord i x = coord i y) → f x = f y

def densityTo (init : D → ℝ) (p : ℕ → D → D → ℝ) (n : ℕ) (x : Path D N) :=
  init (coord 0 x) * ∏ i ∈ range n, p i (coord i x) (coord (i + 1) x)

theorem densityTo_early (init : D → ℝ) (p : ℕ → D → D → ℝ) (n : ℕ) :
    Early (N := N) n (densityTo init p n) := by
  intro x y h
  unfold densityTo
  rw [h _ (Nat.zero_le _)]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by
    have := Finset.mem_range.mp hi
    rw [h i (by omega), h (i + 1) (by omega)]

theorem update_early {i : ℕ} (hi : i < N) {f : Path D N → ℝ} (hf : Early i f)
    (x : Path D N) (y : D) : f (Function.update x (tick N (i + 1)) y) = f x := by
  refine hf _ _ fun j hj ↦ ?_
  have hne : tick N j ≠ tick N (i + 1) := by
    rw [Ne, tick_inj (by omega) (by omega)]
    omega
  exact Function.update_of_ne hne _ _

variable [TopologicalSpace D]

theorem coord_cont (i : ℕ) : Continuous (coord (D := D) (N := N) i) := continuous_apply _

variable [MeasurableSpace D]

def product (μ : Measure D) (N : ℕ) : Measure (Path D N) := Measure.pi fun _ ↦ μ

instance (μ : Measure D) [IsProbabilityMeasure μ] : IsProbabilityMeasure (product μ N) :=
  by unfold product; infer_instance

structure Chain (μ : Measure D) (N : ℕ) (init : D → ℝ) (p : ℕ → D → D → ℝ) : Prop where
  start : Continuous init
  cont : ∀ n, Continuous (Function.uncurry (p n))
  prob : ∀ i < N, ∀ x, (∫ y, p i x y ∂μ) = 1

variable {μ : Measure D} {init : D → ℝ} {p : ℕ → D → D → ℝ}

theorem densityTo_cont (c : Chain μ N init p) (n : ℕ) :
    Continuous (densityTo (N := N) init p n) :=
  (c.start.comp (coord_cont 0)).mul (continuous_finsetProd _ fun i _ ↦
    (c.cont i).comp ((coord_cont i).prodMk (coord_cont (i + 1))))

def evalAt (μ : Measure D) (init : D → ℝ) (p : ℕ → D → D → ℝ)
    (i : ℕ) (f : Path D N → ℝ) :=
  ∫ x, densityTo init p i x * f x ∂product μ N

variable [CompactSpace D] [SecondCountableTopology D] [BorelSpace D]
    [IsProbabilityMeasure μ]

theorem peel (c : Chain μ N init p) {i : ℕ} (hi : i < N) {f : Path D N → ℝ}
    (hf : Continuous f) :
    evalAt μ init p (i + 1) f = evalAt μ init p i
      (fun x ↦ ∫ y, p i (coord i x) y * f (Function.update x (tick N (i + 1)) y) ∂μ) := by
  unfold evalAt product
  have hc := (densityTo_cont c (i + 1)).mul hf
  rw [integral_eq_integral_integral_update μ (tick N (i + 1))
    (H := fun x ↦ densityTo init p (i + 1) x * f x) hc.measurable (cInt hc)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (∫ y, densityTo init p (i + 1) (Function.update x (tick N (i + 1)) y) *
      f (Function.update x (tick N (i + 1)) y) ∂μ) = densityTo init p i x *
    ∫ y, p i (coord i x) y * f (Function.update x (tick N (i + 1)) y) ∂μ
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hd (z : Path D N) : densityTo init p (i + 1) z =
      densityTo init p i z * p i (coord i z) (coord (i + 1) z) := by
    rw [densityTo, densityTo, Finset.prod_range_succ, mul_assoc]
  have he : coord i (Function.update x (tick N (i + 1)) y) = coord i x :=
    Function.update_of_ne ((tick_inj hi.le hi).not.mpr (by omega)) _ _
  have ha : coord (i + 1) (Function.update x (tick N (i + 1)) y) = y :=
    Function.update_self _ _ _
  dsimp only
  rw [hd, update_early hi (densityTo_early init p i), he, ha, mul_assoc]

theorem cut_at (c : Chain μ N init p) {i n : ℕ} (hi : i ≤ n) (hn : n ≤ N)
    {f : Path D N → ℝ} (hf : Continuous f) (he : Early i f) :
    evalAt μ init p n f = evalAt μ init p i f := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn' ih =>
    rw [peel c hn hf]
    have h : Early n f := fun x y h ↦ he x y fun j hj ↦ h j (hj.trans hn')
    simp_rw [update_early hn h, integral_mul_const, c.prob _ hn, one_mul]
    exact ih (by omega)

theorem at_zero {g : D → ℝ} (c : Chain μ N init p) (hg : Continuous g) :
    evalAt μ init p 0 (fun x : Path D N ↦ g (coord 0 x)) = ∫ y, init y * g y ∂μ := by
  unfold evalAt product
  simp only [densityTo, range_zero, prod_empty, mul_one]
  have hc := (c.start.mul hg).comp (coord_cont (N := N) 0)
  rw [integral_eq_integral_integral_update μ (tick N 0)
    (H := fun x ↦ init (coord 0 x) * g (coord 0 x)) hc.measurable (cInt hc)]
  simp only [coord, Function.update_self, integral_const, probReal_univ, one_smul]

end Path

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}

abbrev Field (S : Fin 3 → ℕ) := Config S × (Site3D S → G)

local notation "Γ" => (Site3D S → G)
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "D" => Field S
local notation "μS" => sliceHaar3D G S
local notation "νS" => siteHaar3D G S
local notation "μD" => Measure.prod μS νS
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k

variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)
    (x : Config S) (N : ℕ)

local notation "W" => law ht hb x N
local notation "J" => link ht hb x N
local notation "U" => signal ht hb x N

theorem gauge_change (g : Γ) (f : X → ℝ) :
    ∫ y, f (gauge3D g y) ∂μS = ∫ y, f y ∂μS := by
  let e := (gaugeHomeomorph3D G (M := S) g).toMeasurableEquiv
  have h : MeasurePreserving e μS μS := measurePreserving_gauge3D G g
  conv_rhs => rw [← h.map_eq, e.measurableEmbedding.integral_map]
  rfl

theorem law_inv (n) : Invariant (W n) := by
  intro g y
  simp only [law, vacuum, wave_gauge, forward_inv ht hb x N n g y,
    backward_inv ht hb x N n g y]

theorem score_inv (n) : Invariant (U n) := by
  intro g y
  simp only [signal,
    Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D.pin_invariant ht hb x n g y]

theorem link_inv (n) (g : Γ) (y z : X) :
    J n (gauge3D g y) (gauge3D g z) = J n y z := by
  simp only [link, pair, vacuum, wave_gauge, raw_same t k ht, forward_inv ht hb x N n g y,
    backward_inv ht hb x N (n + 1) g z]

theorem shift_link (n) (g : Γ) (y z : X) :
    J n (gauge3D g y) z = J n y (gauge3D g⁻¹ z) := by
  simpa only [← gauge3D_mul, mul_inv_cancel, gauge3D_one] using
    link_inv ht hb x N n g y (gauge3D g⁻¹ z)

def align (p q r : D) : Triple S :=
  ((gauge3D p.2 p.1, gauge3D q.2⁻¹ r.1), q.1)

def transport (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N i : ℕ) (p q : D) :=
  link ht hb x N i (gauge3D p.2 p.1) q.1

def jump (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N i : ℕ) (p q : D) :=
  transport ht hb x N i p q / law ht hb x N i p.1

def startMass (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N : ℕ) (p : D) :=
  law ht hb x N 0 p.1

local notation "T" => transport ht hb x N
local notation "K" => jump ht hb x N
local notation "A" => startMass ht hb x N

theorem trans_cont (i) : Continuous (Function.uncurry (T i)) := by
  have h : Continuous (fun p : D ↦ gauge3D p.2 p.1) :=
    (continuous_gauge3D_pair G (M := S)).comp (f := Prod.swap) continuous_swap
  have h' : Continuous (fun r : D × D ↦ (gauge3D r.1.2 r.1.1, r.2.1)) :=
    (h.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  unfold transport Function.uncurry
  have hc := (link_cont ht hb x N i).comp h'
  exact hc

theorem jump_cont (i) : Continuous (Function.uncurry (K i)) :=
  (trans_cont ht hb x N i).div ((law_cont ht hb x N i).comp
    (continuous_fst.comp continuous_fst)) fun _ ↦ (law_pos ht hb x N i _).ne'

omit [∀ i, NeZero (S i)] in
theorem align_cont : Continuous (fun r : D × D × D ↦ align r.1 r.2.1 r.2.2) :=
  (((continuous_gauge3D_pair G).comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst))).prodMk
    ((continuous_gauge3D_pair G).comp
      (((continuous_snd.comp (continuous_fst.comp continuous_snd)).inv).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).prodMk
    (continuous_fst.comp (continuous_fst.comp continuous_snd))

theorem transport_first {i : ℕ} (hi : i < N) (p : D) :
    (∫ q, T i p q ∂μD) = W i p.1 := by
  have hc : Continuous (T i p) :=
    (trans_cont ht hb x N i).comp (f := fun q : D ↦ (p,q))
      (continuous_const.prodMk continuous_id)
  rw [integral_prod _ (cInt hc)]
  simp only [transport, integral_const, probReal_univ, one_smul]
  rw [first ht hb x N hi, law_inv ht hb x N i p.2 p.1]

theorem chain_rule : Chain μD N A K := by
  refine ⟨(law_cont ht hb x N 0).comp continuous_fst, jump_cont ht hb x N, ?_⟩
  intro i hi p
  simp only [jump, integral_div]
  rw [transport_first ht hb x N hi, div_self (law_pos ht hb x N i _).ne']

theorem transport_second (i) (q : D) : ∫ p, T i p q ∂μD = W (i + 1) q.1 := by
  have hc : Continuous (fun p ↦ T i p q) :=
    (trans_cont ht hb x N i).comp (f := fun p : D ↦ (p,q))
      (continuous_id.prodMk continuous_const)
  rw [integral_prod_symm _ (cInt hc)]
  have he (g : Γ) : ∫ u, T i (u,g) q ∂μS = W (i + 1) q.1 :=
    (gauge_change g (fun v ↦ J i v q.1)).trans (second ht hb x N i q.1)
  simp_rw [he, integral_const, probReal_univ, one_smul]

theorem transport_predict (i) (q : D) :
    ∫ p, T i p q * U i p.1 ∂μD = W (i + 1) q.1 * U (i + 1) q.1 := by
  have hc : Continuous (fun p ↦ T i p q * U i p.1) :=
    ((trans_cont ht hb x N i).comp (continuous_id.prodMk continuous_const)).mul
      ((signal_cont ht hb x N i).comp continuous_fst)
  rw [integral_prod_symm _ (cInt hc)]
  have he (g : Γ) : ∫ u, T i (u,g) q * U i u ∂μS = W (i + 1) q.1 * U (i + 1) q.1 := by
    have h := gauge_change g (fun v ↦ J i v q.1 * U i v)
    simp only [score_inv ht hb x N i g] at h
    exact h.trans (predict ht hb x N i q.1)
  simp_rw [he, integral_const, probReal_univ, one_smul]

local notation "Ω" => Path D N
local notation "avg" => evalAt (N := N) μD A K

/-- The weighted terminal marginal of a path observable. -/
def Carries (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N i : ℕ)
    (f : Path D N → ℝ) (v : X → ℝ) : Prop :=
  ∀ g : D → ℝ, Continuous g →
    evalAt μD (startMass ht hb x N) (jump ht hb x N) i
      (fun u ↦ f u * g (coord i u)) =
    ∫ p, law ht hb x N i p.1 * v p.1 * g p ∂μD

theorem advance {i : ℕ} (hi : i < N) {f : Ω → ℝ} (hf : Continuous f) (he : Early i f)
    {v v' : X → ℝ} (hv : Continuous v)
    (h : Carries ht hb x N i f v)
    (ha : ∀ q, ∫ p, T i p q * v p.1 ∂μD = W (i + 1) q.1 * v' q.1) :
    Carries ht hb x N (i + 1) f v' := by
  intro g hg
  let w (p : D) := ∫ q, K i p q * g q ∂μD
  have hw : Continuous w := continuous_integral_compact μD _
    ((jump_cont ht hb x N i).mul (hg.comp continuous_snd))
  have hs : avg (i + 1) (fun u ↦ f u * g (coord (i + 1) u)) =
      avg i (fun u ↦ f u * w (coord i u)) := by
    rw [peel (chain_rule ht hb x N) hi (f := fun u ↦ f u * g (coord (i + 1) u))
      (hf.mul (hg.comp (coord_cont (i + 1))))]
    apply congrArg (avg i)
    funext u
    unfold w
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hh : coord (i + 1) (Function.update u (tick N (i + 1)) y) = y :=
      Function.update_self _ _ _
    dsimp only
    rw [update_early hi he, hh, mul_left_comm]
  rw [hs, h _ hw]
  have hq (p : D) : W i p.1 * v p.1 * w p =
      ∫ q, T i p q * v p.1 * g q ∂μD := by
    unfold w
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have h₀ := (law_pos ht hb x N i p.1).ne'
    dsimp only
    unfold jump
    field_simp
  have hc : Continuous (fun r : D × D ↦ T i r.1 r.2 * v r.1.1 * g r.2) :=
    ((trans_cont ht hb x N i).mul (hv.comp (continuous_fst.comp continuous_fst))).mul
      (hg.comp continuous_snd)
  simp_rw [hq]
  rw [integral_integral_swap (cInt hc)]
  simp_rw [integral_mul_const, ha]

theorem terminal {i : ℕ} (hi : i ≤ N) (g : D → ℝ) (hg : Continuous g) :
    avg i (fun u ↦ g (coord i u)) = ∫ p, W i p.1 * g p ∂μD := by
  have h : Carries ht hb x N i (fun _ ↦ 1) (fun _ ↦ 1) := by
    induction i with
    | zero =>
      intro v hv
      simpa only [one_mul, mul_one, startMass] using!
        at_zero (chain_rule ht hb x N) hv
    | succ i ih =>
      apply advance ht hb x N hi continuous_const (fun _ _ _ ↦ rfl)
        continuous_const (ih (by omega))
      intro q
      simpa only [mul_one] using transport_second ht hb x N i q
  simpa only [one_mul, mul_one] using h g hg

theorem carry_to_end {i : ℕ} (hi : i ≤ N) {f : Ω → ℝ} (hf : Continuous f) (he : Early i f)
    (h : Carries ht hb x N i f (U i)) :
    Carries ht hb x N N f (U N) := by
  have hn (n) (hn : i ≤ n) (hm : n ≤ N) : Carries ht hb x N n f (U n) := by
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      have he' : Early n f := fun a b hab ↦ he a b fun j hj ↦ hab j (hj.trans hn)
      exact advance ht hb x N hm hf he' (signal_cont ht hb x N n) (ih (by omega))
        (transport_predict ht hb x N n)
  exact hn N hi le_rfl

theorem on_three {i : ℕ} (hi : i + 1 < N) {f : D → D → D → ℝ}
    (hf : Continuous (fun r : D × D × D ↦ f r.1 r.2.1 r.2.2)) :
    avg (i + 2) (fun u ↦ f (coord i u) (coord (i + 1) u) (coord (i + 2) u)) =
      ∫ p, ∫ q, ∫ r, density ht hb x N i (align p q r) * f p q r ∂μD ∂μD ∂μD := by
  let v (p q : D) := ∫ r, K (i + 1) q r * f p q r ∂μD
  let z (p : D) := ∫ q, K i p q * v p q ∂μD
  have hv : Continuous (Function.uncurry v) := by
    refine continuous_integral_compact μD (fun a : D × D ↦ fun r ↦
      K (i + 1) a.2 r * f a.1 a.2 r) ?_
    exact ((jump_cont ht hb x N (i + 1)).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hz : Continuous z := continuous_integral_compact μD _
    ((jump_cont ht hb x N i).mul hv)
  have h₁ : avg (i + 2) (fun u ↦ f (coord i u) (coord (i + 1) u) (coord (i + 2) u)) =
      avg (i + 1) (fun u ↦ v (coord i u) (coord (i + 1) u)) := by
    have hc : Continuous (fun u : Ω ↦ f (coord i u) (coord (i + 1) u) (coord (i + 2) u)) :=
      hf.comp ((coord_cont _).prodMk ((coord_cont _).prodMk (coord_cont _)))
    rw [peel (chain_rule ht hb x N) hi hc]
    apply congrArg (avg (i + 1))
    funext u
    have hne : tick N i ≠ tick N (i + 2) :=
      (tick_inj (by omega) hi).not.mpr (by omega)
    have hne' : tick N (i + 1) ≠ tick N (i + 2) :=
      (tick_inj hi.le hi).not.mpr (by omega)
    simp only [v, coord, Function.update_self, Function.update_of_ne hne,
      Function.update_of_ne hne']
  have h₂ : avg (i + 1) (fun u ↦ v (coord i u) (coord (i + 1) u)) =
      avg i (fun u ↦ z (coord i u)) := by
    have hc : Continuous (fun u : Ω ↦ v (coord i u) (coord (i + 1) u)) :=
      hv.comp (f := fun u : Ω ↦ (coord i u, coord (i + 1) u))
        ((coord_cont i).prodMk (coord_cont (i + 1)))
    rw [peel (chain_rule ht hb x N) (show i < N by omega) hc]
    apply congrArg (avg i)
    funext u
    have hne : tick N i ≠ tick N (i + 1) :=
      (tick_inj (by omega) hi.le).not.mpr (by omega)
    simp only [z, coord, Function.update_self, Function.update_of_ne hne]
  rw [h₁, h₂, terminal ht hb x N (by omega) z hz]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  change W i p.1 * (∫ q, K i p q * v p q ∂μD) = _
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  unfold v
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  have hu := (law_pos ht hb x N i p.1).ne'
  change W i p.1 * (K i p q * (K (i + 1) q r * f p q r)) =
    J i (gauge3D p.2 p.1) q.1 * J (i + 1) q.1 (gauge3D q.2⁻¹ r.1) / W (i + 1) q.1 * f p q r
  unfold jump transport
  rw [shift_link ht hb x N (i + 1)]
  field_simp

def readout (g : Γ) (h : D → ℝ) (z : X) :=
  ∫ a, h (gauge3D g z,a) ∂νS

theorem readout_cont (g : Γ) {h : D → ℝ} (hh : Continuous h) :
    Continuous (readout g h) := by
  have hc : Continuous (fun z : X ↦ gauge3D g z) :=
    (continuous_gauge3D_pair G (M := S)).comp (f := fun z : X ↦ (g,z))
      (continuous_const.prodMk continuous_id)
  exact continuous_integral_compact νS (fun z a ↦ h (gauge3D g z,a))
    (hh.comp ((hc.comp continuous_fst).prodMk continuous_snd))

theorem align_last {f : Triple S → ℝ} (hf : Continuous f)
    {h : D → ℝ} (hh : Continuous h) (p q : D) :
    ∫ r, f (align p q r) * h r ∂μD =
      ∫ z, f ((gauge3D p.2 p.1,z),q.1) * readout q.2 h z ∂μS := by
  have hc : Continuous (fun r ↦ f (align p q r) * h r) :=
    (hf.comp (align_cont.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))).mul hh
  rw [integral_prod _ (cInt hc), ← gauge_change q.2]
  simp only [align, ← gauge3D_mul, inv_mul_cancel, gauge3D_one, integral_const_mul, readout]

theorem align_read {f : Triple S → ℝ} (hf : Continuous f)
    {h : D → ℝ} (hh : Continuous h) :
    ∫ p, ∫ q, ∫ r, f (align p q r) * h r ∂μD ∂μD ∂μD =
      ∫ g, ∫ u, f u * readout g h u.1.2 ∂haar S ∂νS := by
  let v (u : X) (q : D) := ∫ z, f ((u,z),q.1) * readout q.2 h z ∂μS
  have hr : Continuous (fun r : Γ × X ↦ readout r.1 h r.2) := by
    refine continuous_integral_compact νS (fun r : Γ × X ↦ fun a ↦
      h (gauge3D r.1 r.2,a)) ?_
    exact hh.comp (((continuous_gauge3D_pair G).comp continuous_fst).prodMk continuous_snd)
  have hv : Continuous (Function.uncurry v) := by
    refine continuous_integral_compact μS (fun r : X × D ↦ fun z ↦
      f ((r.1,z),r.2.1) * readout r.2.2 h z) ?_
    have hz : Continuous (fun a : (X × D) × X ↦ ((a.1.1,a.2),a.1.2.1)) :=
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have hg : Continuous (fun a : (X × D) × X ↦ (a.1.2.2,a.2)) :=
      (continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    have he := (hf.comp hz).mul (hr.comp hg)
    exact he
  have hp : Continuous (fun p : D ↦ gauge3D p.2 p.1) :=
    (continuous_gauge3D_pair G (M := S)).comp (f := Prod.swap) continuous_swap
  have ha : Continuous (fun p : D ↦ ∫ q, v (gauge3D p.2 p.1) q ∂μD) :=
    (continuous_integral_compact μD v hv).comp hp
  simp_rw [align_last hf hh]
  change (∫ p : D, ∫ q, v (gauge3D p.2 p.1) q ∂μD ∂μD) = _
  rw [integral_prod_symm _ (cInt ha)]
  have hi (g : Γ) : (∫ u, ∫ q, v (gauge3D g u) q ∂μD ∂μS) =
      ∫ u, ∫ q, v u q ∂μD ∂μS := gauge_change g (fun u ↦ ∫ q, v u q ∂μD)
  simp_rw [hi, integral_const, probReal_univ, one_smul]
  have hc : Continuous (fun r : X × D ↦ v r.1 r.2) := hv
  rw [← integral_prod _ (cInt hc), integral_prod_symm _ (cInt hc)]
  have hq : Continuous (fun q ↦ ∫ u, v u q ∂μS) :=
    continuous_integral_compact μS (fun q u ↦ v u q) (hv.comp continuous_swap)
  rw [integral_prod_symm _ (cInt hq)]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  have hu : Continuous (fun u : Triple S ↦ f u * readout g h u.1.2) :=
    hf.mul ((readout_cont g hh).comp (continuous_snd.comp continuous_fst))
  dsimp only
  rw [haar, integral_prod_symm _ (cInt hu)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hx : Continuous (fun a : X × X ↦ f (a,y) * readout g h a.2) :=
    hu.comp (continuous_id.prodMk continuous_const)
  change (∫ u, v u (y,g) ∂μS) = ∫ a : X × X, f (a,y) * readout g h a.2 ∂(μS).prod μS
  rw [integral_prod _ (cInt hx)]

def block (i : ℕ) (a : Path D N) :=
  align (coord i a) (coord (i + 1) a) (coord (i + 2) a)

omit [∀ i, NeZero (S i)] in
theorem block_cont (i) : Continuous (block (S := S) N i) :=
  by
    have hc : Continuous (fun a : Ω ↦ (coord i a, coord (i + 1) a, coord (i + 2) a)) :=
      (coord_cont i).prodMk ((coord_cont (i + 1)).prodMk (coord_cont (i + 2)))
    have he := align_cont.comp hc
    exact he

omit [∀ i, NeZero (S i)] in
theorem block_early (i) (f : Triple S → ℝ) :
    Early (N := N) (i + 2) (fun a ↦ f (block N i a)) := by
  intro a b h
  simp only [block, h i (by omega), h (i + 1) (by omega), h (i + 2) le_rfl]

theorem block_read {i : ℕ} (hi : i + 1 < N) {f : Triple S → ℝ} (hf : Continuous f)
    {h : D → ℝ} (hh : Continuous h) :
    avg (i + 2) (fun u ↦ f (block N i u) * h (coord (i + 2) u)) =
      ∫ g, ∫ r, density ht hb x N i r * f r * readout g h r.1.2 ∂haar S ∂νS := by
  have hh' : Continuous (fun v : D × D × D ↦
      f (align v.1 v.2.1 v.2.2) * h v.2.2) :=
    (hf.comp align_cont).mul (hh.comp (continuous_snd.comp continuous_snd))
  unfold block
  rw [on_three ht hb x N hi (f := fun p q r ↦ f (align p q r) * h r) hh']
  simp only [← mul_assoc]
  exact align_read (f := fun r ↦ density ht hb x N i r * f r)
    ((density ht hb x N i).continuous.mul hf) hh

theorem block_avg {i : ℕ} (hi : i + 1 < N) {f : Triple S → ℝ} (hf : Continuous f) :
    avg N (fun u ↦ f (block N i u)) = ∫ r, density ht hb x N i r * f r ∂haar S := by
  rw [cut_at (chain_rule ht hb x N) hi le_rfl (hf.comp' (block_cont N i)) (block_early N i f)]
  simpa only [readout, mul_one, integral_const, probReal_univ, one_smul] using
    block_read ht hb x N hi hf (h := fun _ ↦ 1) continuous_const

theorem block_terminal {i : ℕ} (hi : i + 1 < N) {f : Obs S}
    (hf : Keeps (density ht hb x N i) (current ht hb x N i) f) :
    Carries ht hb x N (i + 2) (fun u ↦ f (block N i u)) (U (i + 2)) := by
  intro g hg
  have ha : avg (i + 2) (fun u ↦ f (block N i u) * g (coord (i + 2) u)) =
      avg (i + 2) (fun u ↦ current ht hb x N i (block N i u) * g (coord (i + 2) u)) := by
    rw [block_read ht hb x N hi f.continuous hg,
      block_read ht hb x N hi (current ht hb x N i).continuous hg]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    exact hf.2 ⟨fun r ↦ readout a g r.1.2,
      (readout_cont a hg).comp (continuous_snd.comp continuous_fst)⟩ (fun _ _ ↦ rfl)
  rw [ha]
  have h : Carries ht hb x N (i + 1) (fun u ↦ U (i + 1) (coord (i + 1) u).1)
      (U (i + 1)) := by
    intro v hv
    rw [terminal ht hb x N hi.le (fun r ↦ U (i + 1) r.1 * v r)
      (((signal_cont ht hb x N _).comp continuous_fst).mul hv)]
    simp only [mul_assoc]
  have he : Early (N := N) (i + 1) (fun u : Ω ↦ U (i + 1) (coord (i + 1) u).1) := by
    intro a b h'
    dsimp only
    rw [h' _ le_rfl]
  exact advance ht hb x N hi
    ((signal_cont ht hb x N _).comp (continuous_fst.comp (coord_cont _))) he
      (signal_cont ht hb x N _) h (transport_predict ht hb x N _) _ hg

def terminalScore (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N : ℕ) (u : Path D N) :=
  signal ht hb x N N (coord N u).1

local notation "B" => terminalScore ht hb x N

theorem terminal_cont : Continuous B :=
  (signal_cont ht hb x N _).comp (continuous_fst.comp (coord_cont _))

theorem terminal_variance : avg N (fun u ↦ B u ^ 2) = variance ht hb x N N := by
  have he := terminal ht hb x N le_rfl (fun p ↦ U N p.1 ^ 2)
    (((signal_cont ht hb x N _).comp continuous_fst).pow 2)
  change avg N (fun u ↦ U N (coord N u).1 ^ 2) = _
  rw [he, integral_prod _ (cInt (f := fun p : D ↦ W N p.1 * U N p.1 ^ 2)
    (((law_cont ht hb x N _).comp continuous_fst).mul
      (((signal_cont ht hb x N _).comp continuous_fst).pow 2)))]
  simp only [integral_const, probReal_univ, one_smul, variance]

theorem block_cross {i : ℕ} (hi : i + 1 < N) {f : Obs S}
    (hf : Keeps (density ht hb x N i) (current ht hb x N i) f) :
    avg N (fun u ↦ f (block N i u) * B u) = variance ht hb x N N := by
  have h := carry_to_end ht hb x N hi (f.continuous.comp (block_cont N i))
    (block_early N i f) (block_terminal ht hb x N hi hf)
  have he := h (fun p ↦ U N p.1) ((signal_cont ht hb x N _).comp continuous_fst)
  refine he.trans ?_
  rw [integral_prod _ (cInt (f := fun p : D ↦ W N p.1 * U N p.1 * U N p.1)
    ((((law_cont ht hb x N _).comp continuous_fst).mul
      ((signal_cont ht hb x N _).comp continuous_fst)).mul
        ((signal_cont ht hb x N _).comp continuous_fst)))]
  simp only [integral_const, probReal_univ, one_smul, variance, sq, mul_assoc]

theorem block_centered {i : ℕ} (hi : i + 1 < N) {f : Obs S}
    (hf : Keeps (density ht hb x N i) (current ht hb x N i) f) :
    avg N (fun u ↦ f (block N i u)) = 0 := by
  rw [block_avg ht hb x N hi f.continuous]
  have h := (hf.2 1 (fun _ _ ↦ rfl)).trans (current_mean ht hb x N i hi)
  simpa only [test, ContinuousMap.one_apply, mul_one] using h

/-- A spatial link and a temporal bond are tested separately. The
temporal test at a site is repeated for its three outgoing directions. -/
abbrev Bond (S : Fin 3 → ℕ) (N : ℕ) := Fin (N + 1) × Bool × Link3D S

def replaceField (b : Bool) (e : Z) (p q : D) : D :=
  if b then (p.1, Function.update p.2 e.1 (q.2 e.1))
  else (Function.update p.1 e (q.1 e), p.2)

def alter (d : Bond S N) (a : Ω) (q : D) : Ω :=
  Function.update a d.1 (replaceField d.2.1 d.2.2 (a d.1) q)

def Hidden (d : Bond S N) (f : Ω → ℝ) := ∀ a q, f (alter N d a q) = f a

omit [∀ i, NeZero (S i)] in
theorem unchanged {d : Bond S N} {j : ℕ} (hj : j ≤ N) (hne : j ≠ d.1.val)
    (a : Ω) (q : D) : coord j (alter N d a q) = coord j a := by
  have hh : tick N j ≠ d.1 := by
    intro h
    apply hne
    simpa only [tick, min_eq_left hj] using congrArg Fin.val h
  exact Function.update_of_ne hh _ _

omit [∀ i, NeZero (S i)] in
theorem changed {d : Bond S N} {j : ℕ} (hj : j = d.1.val)
    (a : Ω) (q : D) :
    coord j (alter N d a q) = replaceField d.2.1 d.2.2 (coord j a) q := by
  have hh : tick N j = d.1 := Fin.ext (by simp [tick, hj, min_eq_left (Nat.le_of_lt_succ d.1.isLt)])
  simp only [coord, alter, hh, Function.update_self]

theorem outside_star {e j : Z} (hj : j ∈ outside e) :
    j.1 ≠ e.1 ∧ shiftSite3D j.1 j.2 ≠ e.1 := by
  exact ⟨fun h ↦ stars (Or.inl h) hj, fun h ↦ stars (Or.inr h) hj⟩

theorem patch_keep (e : Z) (a b : X) (h : ∀ j ∈ outside e, b j = a j) :
    patch (outside e) a b = b := by
  funext j
  by_cases hj : j ∈ outside e
  · simp only [patch, ite_eq_left hj, h j hj]
  · simp only [patch, ite_eq_right hj]

theorem left_change (e : Z) (p q r v : D) (d : Bool) :
    let u := replaceField d e p v
    align u q r = changeAt (.inr (false,e)) (align p q r) (gauge3D u.2 u.1) := by
  intro u
  have he : patch (outside e) (gauge3D p.2 p.1) (gauge3D u.2 u.1) = gauge3D u.2 u.1 := by
    apply patch_keep
    intro j hj
    obtain ⟨ha,hb'⟩ := outside_star hj
    have hn : j ≠ e := by rintro rfl; contradiction
    cases d <;> simp [u, replaceField, gauge3D, hn, ha, hb']
  simp only [align, changeAt, he]

theorem middle_temporal (e : Z) (p q r v : D) :
    let u := replaceField true e q v
    align p u r = changeAt (.inr (true,e)) (align p q r) (gauge3D u.2⁻¹ r.1) := by
  intro u
  have he : patch (outside e) (gauge3D q.2⁻¹ r.1) (gauge3D u.2⁻¹ r.1) = gauge3D u.2⁻¹ r.1 := by
    apply patch_keep
    intro j hj
    obtain ⟨ha,hb'⟩ := outside_star hj
    simp [u, replaceField, gauge3D, ha, hb']
  simp only [align, changeAt, he]
  rfl

theorem middle_spatial (e : Z) (p q r v : D) :
    align p (replaceField false e q v) r = changeAt (.inl e) (align p q r) v.1 := by
  have he : patch (univ.erase e) q.1 v.1 = Function.update q.1 e (v.1 e) := by
    funext j
    by_cases hj : j = e <;> simp [patch, hj]
  simp [align, changeAt, release, replaceField, he]

theorem right_change (e : Z) (p q r v : D) (d : Bool) :
    let u := replaceField d e r v
    align p q u = changeAt (.inr (true,e)) (align p q r) (gauge3D q.2⁻¹ u.1) := by
  intro u
  have he : patch (outside e) (gauge3D q.2⁻¹ r.1) (gauge3D q.2⁻¹ u.1) = gauge3D q.2⁻¹ u.1 := by
    apply patch_keep
    intro j hj
    obtain ⟨ha,_⟩ := outside_star hj
    have hn : j ≠ e := by rintro rfl; contradiction
    cases d <;> simp [u, replaceField, gauge3D, hn]
  simp only [align, changeAt, he]

def slot (i : ℕ) (d : Bond S N) : Slot S :=
  if d.1.val = i then .inr (false,d.2.2)
  else if d.1.val = i + 1 ∧ d.2.1 = false then .inl d.2.2 else .inr (true,d.2.2)

def hits (i : ℕ) (d : Bond S N) := i ≤ d.1.val ∧ d.1.val ≤ i + 2

instance (i) (d : Bond S N) : Decidable (hits N i d) := by unfold hits; infer_instance

def localTest (i : ℕ) (d : Bond S N) (f : Obs S) (v : Slot S → Obs S) : Obs S :=
  if hits N i d then v (slot N i d) else f

theorem test_hidden {i : ℕ} (hi : i + 1 < N) (d : Bond S N) (f : Obs S)
    {v : Slot S → Obs S} (hv : ∀ e, Free e (v e)) :
    Hidden N d (fun a ↦ localTest N i d f v (block N i a)) := by
  intro a q
  dsimp only [block]
  by_cases h₀ : d.1.val = i
  · have h : hits N i d := by unfold hits; omega
    rw [changed N h₀.symm, unchanged N (by omega) (by omega),
      unchanged N (by omega) (by omega)]
    simp only [localTest, h, ite_true, slot, h₀, left_change]
    exact hv _ _ _
  by_cases h₁ : d.1.val = i + 1
  · have h : hits N i d := by unfold hits; omega
    rw [unchanged N (by omega) (Ne.symm h₀), changed N h₁.symm,
      unchanged N (by omega) (by omega)]
    have hne : i + 1 ≠ i := by omega
    cases hd : d.2.1
    · simp only [localTest, h, ite_true, slot, hd, hne, h₁, ite_false, and_self, middle_spatial]
      exact hv _ _ _
    · simp only [localTest, h, ite_true, slot, hd, hne, h₁, ite_false, Bool.true_eq_false,
        and_false, middle_temporal]
      exact hv _ _ _
  by_cases h₂ : d.1.val = i + 2
  · have h : hits N i d := by unfold hits; omega
    rw [unchanged N (by omega) (Ne.symm h₀), unchanged N (by omega) (Ne.symm h₁), changed N h₂.symm]
    simp only [localTest, h, ite_true, slot, h₀, h₁, false_and, ite_false, right_change]
    exact hv _ _ _
  rw [unchanged N (by omega) (Ne.symm h₀), unchanged N (by omega) (Ne.symm h₁),
    unchanged N (by omega) (Ne.symm h₂)]

def base (c : Slot S) : Z := Sum.elim id Prod.snd c

omit [∀ i, NeZero (S i)] in
theorem slot_base (i) (d : Bond S N) : base (slot N i d) = d.2.2 := by
  unfold slot
  split
  · rfl
  · split <;> rfl

theorem fiber_size (i : ℕ) (c : Slot S) :
    (((univ : Finset (Bond S N)).filter (hits N i)).filter
      (fun d ↦ slot N i d = c)).card ≤ 6 := by
  let s := (range 3) ×ˢ (univ : Finset Bool)
  let make (r : ℕ × Bool) : Bond S N := (tick N (i + r.1), r.2, base c)
  have hc : (s.image make).card ≤ 6 := by
    apply card_image_le.trans
    simp [s]
  apply le_trans _ hc
  refine card_le_card fun d hd ↦ ?_
  obtain ⟨h, he⟩ := mem_filter.mp hd
  have ht := (mem_filter.mp h).2
  unfold hits at ht
  refine mem_image.mpr ⟨(d.1.val - i, d.2.1), mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega), mem_univ _⟩, ?_⟩
  have ha : tick N (i + (d.1.val - i)) = d.1 :=
    Fin.ext (by simp only [tick]; omega)
  dsimp only [make]
  rw [ha, ← he, slot_base]

theorem slot_sum (i) {w : Slot S → ℝ} (hw : ∀ c, 0 ≤ w c) :
    ∑ d : Bond S N, (if hits N i d then w (slot N i d) else 0) ≤
      6 * ∑ c, w c := by
  rw [← sum_filter, ← sum_fiberwise' _ (slot N i) w, Finset.mul_sum]
  refine sum_le_sum fun c _ ↦ ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_size N i c) (hw c)

omit [∀ i, NeZero (S i)] in
theorem times_size (d : Bond S N) (s : Finset ℕ) :
    (s.filter (fun i ↦ hits N i d)).card ≤ 3 := by
  have hc : ((range 3).image (fun k ↦ d.1.val - k)).card ≤ 3 :=
    card_image_le.trans (by simp)
  apply le_trans _ hc
  refine card_le_card fun i hi ↦ ?_
  have hh := (mem_filter.mp hi).2
  unfold hits at hh
  exact mem_image.mpr ⟨d.1.val - i, mem_range.mpr (by omega), by omega⟩

omit [∀ i, NeZero (S i)] in
theorem three_terms (d : Bond S N) (s : Finset ℕ) (u : ℕ → ℝ)
    (h : ∀ i, ¬ hits N i d → u i = 0) :
    (∑ i ∈ s, u i) ^ 2 ≤ 3 * ∑ i ∈ s, u i ^ 2 := by
  have hs : ∑ i ∈ s, u i = ∑ i ∈ s with hits N i d, u i := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    exact fun i hi hh ↦ h i fun he ↦ hh (mem_filter.mpr ⟨hi,he⟩)
  rw [hs]
  refine (sq_sum_le_card_mul_sum_sq (s := s.filter (fun i ↦ hits N i d)) (f := u)).trans ?_
  exact mul_le_mul (by exact_mod_cast times_size N d s)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)

def pathWeight (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N : ℕ) (a : Path D N) :=
  densityTo (startMass ht hb x N) (jump ht hb x N) N a

local notation "P" => pathWeight ht hb x N
local notation "πN" => product μD N

theorem path_cont : Continuous P := densityTo_cont (chain_rule ht hb x N) N

theorem path_pos (a : Ω) : 0 < P a :=
  mul_pos (law_pos ht hb x N _ _) (Finset.prod_pos fun _ _ ↦ div_pos
    (link_pos ht hb x N _ _ _) (law_pos ht hb x N _ _))

theorem path_mass : ∫ a, P a ∂πN = Λ := by
  have h := terminal ht hb x N le_rfl (fun _ ↦ 1) continuous_const
  rw [integral_prod _ (cInt (f := fun p : D ↦ W N p.1 * 1)
    (((law_cont ht hb x N N).comp continuous_fst).mul continuous_const))] at h
  simp only [evalAt, mul_one, integral_const, probReal_univ, one_smul,
    law_mass ht hb x N le_rfl] at h
  exact h

theorem avg_mono {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, f a ≤ g a) : avg N f ≤ avg N g := by
  have hc := path_cont ht hb x N
  exact integral_mono (cInt (hc.mul hf)) (cInt (hc.mul hg)) fun a ↦
    mul_le_mul_of_nonneg_left (h a) (path_pos ht hb x N a).le

theorem avg_scale (f : Ω → ℝ) (c : ℝ) : avg N (fun a ↦ c * f a) = c * avg N f := by
  change (∫ a, P a * (c * f a) ∂πN) = _
  simp_rw [mul_left_comm (P _) c, integral_const_mul]
  rfl

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) (hc : ∀ i, Continuous (f i)) :
    avg N (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, avg N (f i) := by
  change (∫ a, P a * ∑ i ∈ s, f i a ∂πN) = _
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ ↦ cInt ((path_cont ht hb x N).mul (hc i))

theorem avg_floor (f : Ω → ℝ) (hf : Continuous f)
    (h : avg N (fun a ↦ f a * B a) = variance ht hb x N N) :
    variance ht hb x N N ≤ avg N (fun a ↦ f a ^ 2) := by
  have h' := terminal_variance ht hb x N
  have hc := path_cont ht hb x N
  have hb' := terminal_cont ht hb x N
  have hu (a) : 2 * (P a * (f a * B a)) ≤ P a * f a ^ 2 + P a * B a ^ 2 := by
    linear_combination mul_nonneg (path_pos ht hb x N a).le (sq_nonneg (f a - B a))
  have hv : ∫ a, 2 * (P a * (f a * B a)) ∂πN ≤ ∫ a, P a * f a ^ 2 + P a * B a ^ 2 ∂πN :=
    integral_mono (cInt (continuous_const.mul (hc.mul (hf.mul hb'))))
      (cInt ((hc.mul (hf.pow 2)).add (hc.mul (hb'.pow 2)))) hu
  rw [integral_const_mul, integral_add (cInt (f := fun a ↦ P a * f a ^ 2) (hc.mul (hf.pow 2)))
    (cInt (f := fun a ↦ P a * B a ^ 2) (hc.mul (hb'.pow 2)))] at hv
  change 2 * avg N (fun a ↦ f a * B a) ≤ avg N (fun a ↦ f a ^ 2) + avg N (fun a ↦ B a ^ 2) at hv
  linarith only [h, h', hv]

section Assembly

local notation "L₀" => (N - 1)
local notation "idx" => Finset.range L₀

def observe (F : ℕ → Obs S) (a : Ω) :=
  ((N - 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (N - 1), F i (block N i a)

omit [∀ i, NeZero (S i)] in
theorem observe_cont (F : ℕ → Obs S) : Continuous (observe N F) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (F i).continuous.comp (block_cont N i))

def tests (F : ℕ → Obs S) (V : ℕ → Slot S → Obs S) (d : Bond S N) (i : ℕ) :=
  localTest N i d (F i) (V i)

theorem observe_hidden (d : Bond S N) (F : ℕ → Obs S) (V : ℕ → Slot S → Obs S)
    (hv : ∀ i ∈ idx, ∀ e, Free e (V i e)) :
    Hidden N d (observe N (tests N F V d)) := by
  intro a q
  unfold observe
  apply congrArg (((N - 1 : ℕ) : ℝ)⁻¹ * ·)
  exact sum_congr rfl fun i hi ↦
    test_hidden N (by have := mem_range.mp hi; omega)
      d (F i) (hv i hi) a q

def stepLoss (F : ℕ → Obs S) (V : ℕ → Slot S → Obs S)
    (d : Bond S N) (i : ℕ) (a : Ω) :=
  (F i (block N i a) - tests N F V d i (block N i a)) ^ 2

omit [∀ i, NeZero (S i)] in
theorem step_cont (F : ℕ → Obs S) (V : ℕ → Slot S → Obs S) (d : Bond S N) (i : ℕ) :
    Continuous (stepLoss N F V d i) :=
  (((F i).continuous.comp (block_cont N i)).sub
    ((tests N F V d i).continuous.comp (block_cont N i))).pow 2

theorem one_bond (F : ℕ → Obs S) (V : ℕ → Slot S → Obs S) (d : Bond S N) :
    avg N (fun a ↦ (observe N F a - observe N (tests N F V d) a) ^ 2) ≤
      ((L₀ : ℕ) : ℝ)⁻¹ ^ 2 * (3 * ∑ i ∈ idx, avg N (stepLoss N F V d i)) := by
  rw [← avg_sum ht hb x N idx _ (step_cont N F V d),
    ← avg_scale ht hb x N, ← avg_scale ht hb x N]
  refine avg_mono ht hb x N
    (((observe_cont N F).sub (observe_cont N (tests N F V d))).pow 2)
    (continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ step_cont N F V d i))) ?_
  intro a
  unfold observe
  rw [← mul_sub, mul_pow, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact three_terms N d idx (fun i ↦ F i (block N i a) - tests N F V d i (block N i a))
    (by intro i hi; simp [tests, localTest, hi])

theorem one_time (F : ℕ → Obs S) (V : ℕ → Slot S → Obs S) {i : ℕ} (hi : i ∈ idx) :
    ∑ d, avg N (stepLoss N F V d i) ≤
      6 * ∑ c, loss (density ht hb x N i) (F i) (V i c) := by
  have hn : i + 1 < N := by have := mem_range.mp hi; omega
  have he (d : Bond S N) : avg N (stepLoss N F V d i) =
      if hits N i d then loss (density ht hb x N i) (F i) (V i (slot N i d)) else 0 := by
    have hc : Continuous (fun r ↦ (F i r - tests N F V d i r) ^ 2) :=
      ((F i).continuous.sub (tests N F V d i).continuous).pow 2
    have h := block_avg ht hb x N hn hc
    change avg N (stepLoss N F V d i) =
      loss (density ht hb x N i) (F i) (tests N F V d i) at h
    rw [h]
    by_cases hd : hits N i d <;> simp [tests, localTest, hd, loss_self]
  simp_rw [he]
  exact slot_sum N i (w := fun c ↦ loss (density ht hb x N i) (F i) (V i c))
    fun c ↦ loss_nn (density_pos ht hb x N i) _ _

structure Plan (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N : ℕ)
    (F : ℕ → Obs S) (V : ℕ → Slot S → Obs S) : Prop where
  keeps : ∀ i ∈ range (N - 1), Keeps (density ht hb x N i) (current ht hb x N i) (F i)
  free : ∀ i ∈ range (N - 1), ∀ c, Free c (V i c)
  cost : ∀ i ∈ range (N - 1), ∑ c, loss (density ht hb x N i) (F i) (V i c) ≤
    7056 * dissipation ht hb x N (i + 1)

theorem get_plan : ∃ F V, Plan ht hb x N F V := by
  have h (i : ℕ) : ∃ (f : Obs S) (v : Slot S → Obs S), i ∈ idx →
      Keeps (density ht hb x N i) (current ht hb x N i) f ∧ (∀ e, Free e (v e)) ∧
        ∑ c, loss (density ht hb x N i) f (v c) ≤ 7056 * dissipation ht hb x N (i + 1) := by
    by_cases hi : i ∈ idx
    · have hn : i + 1 < N := by have := mem_range.mp hi; omega
      obtain ⟨f, v, hf, _, _, hv, _, hfree, he⟩ := projected_signal ht hb x N i hn
      refine ⟨f, v, fun _ ↦ ⟨hf, hfree, ?_⟩⟩
      rw [dissipation_eq ht hb x N hn]
      linarith only [he, hv]
    · exact ⟨0, fun _ ↦ 0, fun hh ↦ (hi hh).elim⟩
  choose F V h using h
  exact ⟨F, V, fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2.1,
    fun i hi ↦ (h i hi).2.2⟩

variable {F : ℕ → Obs S} {V : ℕ → Slot S → Obs S}

theorem plan_local (h : Plan ht hb x N F V) (hn : 2 ≤ N) :
    ∑ i ∈ idx, ∑ c, loss (density ht hb x N i) (F i) (V i c) ≤ 7056 * Λ := by
  refine le_trans (sum_le_sum h.cost) ?_
  rw [← Finset.mul_sum]
  have he : 1 + (N - 1) = N := by omega
  have hs := dissipation_sum ht hb x N he.le
  simp only [Nat.add_comm 1, show N - 1 + 1 = N by omega] at hs
  have hq : 0 ≤ variance ht hb x N N :=
    integral_nonneg fun _ ↦ mul_nonneg (law_pos ht hb x N _ _).le (sq_nonneg _)
  rw [hs]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ hq).trans (variance_le ht hb x N (by omega))) (by norm_num)

theorem plan_cost (h : Plan ht hb x N F V) (hn : 2 ≤ N) :
    ((L₀ : ℕ) : ℝ) ^ 2 * ∑ d, avg N
      (fun a ↦ (observe N F a - observe N (tests N F V d) a) ^ 2) ≤ 127008 * Λ := by
  have h₀ : ((L₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  have hs := sum_le_sum (s := univ) fun d _ ↦ one_bond ht hb x N F V d
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hs
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h₀, one_pow, one_mul]
  have hi := sum_le_sum (s := idx) fun i hi ↦ one_time ht hb x N F V hi
  rw [← Finset.mul_sum] at hi
  linarith only [hi, plan_local ht hb x N h hn]

theorem plan_centered (h : Plan ht hb x N F V) :
    avg N (observe N F) = 0 := by
  unfold observe
  rw [avg_scale, avg_sum ht hb x N idx (fun i a ↦ F i (block N i a))
    (fun i ↦ (F i).continuous.comp (block_cont N i))]
  rw [sum_eq_zero, mul_zero]
  exact fun i hi ↦ block_centered ht hb x N (by have := mem_range.mp hi; omega) (h.keeps i hi)

theorem plan_cross (h : Plan ht hb x N F V) (hn : 2 ≤ N) :
    avg N (fun a ↦ observe N F a * B a) = variance ht hb x N N := by
  have h₀ : ((L₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  have he (a) : observe N F a * B a =
      ((L₀ : ℕ) : ℝ)⁻¹ * ∑ i ∈ idx, F i (block N i a) * B a := by
    rw [observe, mul_assoc, Finset.sum_mul]
  simp_rw [he]
  rw [avg_scale, avg_sum ht hb x N idx (fun i a ↦ F i (block N i a) * B a)
    (fun i ↦ ((F i).continuous.comp (block_cont N i)).mul (terminal_cont ht hb x N))]
  rw [sum_congr (s₂ := idx) (g := fun _ ↦ variance ht hb x N N) rfl
    (fun i hi ↦ block_cross ht hb x N (by have := mem_range.mp hi; omega) (h.keeps i hi)),
    sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ h₀]

theorem plan_bounded (h : Plan ht hb x N F V) (hn : 2 ≤ N) (a : Ω) :
    |observe N F a| ≤ 1 := by
  have h₀ : 0 < ((L₀ : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  rw [observe, abs_mul, abs_of_pos (inv_pos.mpr h₀), inv_mul_le_iff₀ h₀, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ idx, (1 : ℝ) := sum_le_sum fun i hi ↦ (h.keeps i hi).1 _
    _ = _ := by simp

/-- The normalization, variance floor, and sum of squared link errors
all refer to one and the same density on paths. -/
theorem strip_signal (hn : 2 ≤ N)
    (h : Λ / 300000 ≤ variance ht hb x N N) :
    ∃ (f : C(Ω, ℝ)) (v : Bond S N → C(Ω, ℝ)),
      (∀ a, |f a| ≤ 1) ∧ (∫ a, P a ∂πN) = Λ ∧
      (∫ a, P a * f a ∂πN) = 0 ∧
      Λ / 300000 ≤ ∫ a, P a * f a ^ 2 ∂πN ∧
      (∀ d, Hidden N d (v d)) ∧
      ((L₀ : ℕ) : ℝ) ^ 2 * ∑ d, (∫ a, P a * (f a - v d a) ^ 2 ∂πN) ≤ 127008 * Λ := by
  obtain ⟨F, V, hv⟩ := get_plan ht hb x N
  refine ⟨⟨observe N F, observe_cont N F⟩, fun d ↦
    ⟨observe N (tests N F V d), observe_cont N _⟩,
    plan_bounded ht hb x N hv hn, path_mass ht hb x N, plan_centered ht hb x N hv,
    h.trans (avg_floor ht hb x N (observe N F) (observe_cont N F)
      (plan_cross ht hb x N hv hn)),
    fun d ↦ observe_hidden N d F V hv.free, plan_cost ht hb x N hv hn⟩

theorem hot_signal {L : ℕ} (hl : 4 ∣ L) (hL : 8 ≤ L)
    (h : 1 + 1 / 94 < ∑ i, (E i / Λ) ^ L) :
    let m := L / 2 - 1
    ∃ (u : X) (f : C(Path D m, ℝ)) (v : Bond S m → C(Path D m, ℝ)),
      let w := pathWeight ht hb u m
      (∀ a, |f a| ≤ 1) ∧ (∫ a, w a ∂product μD m) = Λ ∧
      (∫ a, w a * f a ∂product μD m) = 0 ∧
      Λ / 300000 ≤ ∫ a, w a * f a ^ 2 ∂product μD m ∧
      (∀ d, Hidden m d (v d)) ∧
      (L : ℝ) ^ 2 * ∑ d, (∫ a, w a * (f a - v d a) ^ 2 ∂product μD m) ≤ 2032128 * Λ := by
  intro m
  obtain ⟨u, _, hv, _⟩ :=
    Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D.strip ht hb hl hL h
  obtain ⟨f, v, hf, hw, hm, hvar, hfree, hsum⟩ :=
    strip_signal ht hb u m (by omega) (hv m le_rfl).2.2.2.1
  refine ⟨u, f, v, hf, hw, hm, hvar, hfree, ?_⟩
  have he : (L : ℝ) ≤ 4 * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show L ≤ 4 * (m - 1) by omega)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg L) he 2
  have hh : 0 ≤ ∑ d, ∫ a, pathWeight ht hb u m a * (f a - v d a) ^ 2 ∂product μD m :=
    sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (path_pos ht hb u m _).le (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hu hh).trans (by linarith only [hsum])

end Assembly

end Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
