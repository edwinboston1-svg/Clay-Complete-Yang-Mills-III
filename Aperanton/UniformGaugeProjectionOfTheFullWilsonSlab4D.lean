import Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D
import Aperanton.LayerReflectionConfig4D
import Aperanton.SliceSpaceShift4D

/-!
# The temporal gauge projection on continuous SU(2) Wilson slabs

The full spatial Wilson potential is present at every intermediate slice.
Fixing every time link to the identity gives an equivariant transfer kernel.
The physical kernel is its average over the last gauge orbit.

A rotation at one spatial site can be shared by all time steps. Its
quadratic cost involves the six incident temporal plaquettes. After the
resulting oscillation is small, joining two equal slabs squares that
oscillation. This controls the entire gauge orbit even on growing tori.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LayerReflectionForm4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.SU2HotWitness (Dmat Dmat_entry00 Dmat_entry10 su2_mul_entry00 su2_mul_entry10)
open Aperanton.HotOrbitAndSoftBlock4D (su2_conj_Dmat_arccos)
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

namespace Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "C" => su2GaugeCarrier

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ)
local notation "X" => (Link3D S → G)
local notation "Γ" => (Site3D S → G)
local notation "μS" => sliceHaar3D G S
local notation "νS" => siteHaar3D G S
local notation "H" => boundary S t

private lemma cInt {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [∀ i, NeZero (S i)] in
theorem gauge_cont {Y : Type} [TopologicalSpace Y] {g : Y → Γ} {z : Y → X}
    (hg : Continuous g) (hz : Continuous z) :
    Continuous (fun y ↦ gauge3D (g y) (z y)) :=
  continuous_pi fun e ↦ (((continuous_apply e.1).comp hg).mul
    ((continuous_apply e).comp hz)).mul
      (((continuous_apply (shiftSite3D e.1 e.2)).comp hg).inv)

theorem gauge_integral (g : Γ) (f : X → ℝ) :
    (∫ y, f (gauge3D g y) ∂μS) = ∫ y, f y ∂μS := by
  let e := (gaugeHomeomorph3D G g).toMeasurableEquiv
  have hm : MeasurePreserving e μS μS := measurePreserving_gauge3D G g
  exact hm.integral_comp' f

theorem boundary_gauge (g : Γ) (x : X) : H (gauge3D g x) = H x := by
  unfold boundary spatW
  refine congrArg Real.sqrt (prod_congr rfl fun p _ ↦ ?_)
  rw [plaquetteHolonomy3D_gauge3D]
  exact wilsonP_conj (charPlaq_conj G R) t _ _ _

/-- One time step with temporal links fixed to the identity. -/
def bareLayer (x z : X) :=
  (∏ e : Link3D S, Real.exp (t * chi (z e * (x e)⁻¹))) * (H x * H z)

local notation "K" => bareLayer S t

theorem bare_cont : Continuous (Function.uncurry K) := by
  refine Continuous.mul (continuous_finsetProd _ fun e _ ↦ ?_)
    (((boundary_cont S t).comp continuous_fst).mul ((boundary_cont S t).comp continuous_snd))
  exact Real.continuous_exp.comp (continuous_const.mul ((continuous_charPlaq G R).comp
    (((continuous_apply e).comp continuous_snd).mul ((continuous_apply e).comp
      continuous_fst).inv)))

theorem bare_pos (x z : X) : 0 < K x z :=
  mul_pos (prod_pos fun _ _ ↦ Real.exp_pos _)
    (mul_pos (boundary_pos S t x) (boundary_pos S t z))

theorem bare_symm (x z : X) : K x z = K z x := by
  unfold bareLayer
  rw [mul_comm (H z)]
  congr 1
  refine prod_congr rfl fun e _ ↦ ?_
  have he := charPlaq_inv G R (x e * (z e)⁻¹)
  rw [mul_inv_rev, inv_inv] at he
  unfold chi
  rw [he]

theorem bare_gauge (g : Γ) (x z : X) : K (gauge3D g x) (gauge3D g z) = K x z := by
  unfold bareLayer
  rw [boundary_gauge, boundary_gauge]
  congr 1
  refine prod_congr rfl fun e _ ↦ ?_
  have he : gauge3D g z e * (gauge3D g x e)⁻¹ =
      g e.1 * (z e * (x e)⁻¹) * (g e.1)⁻¹ := by unfold gauge3D; group
  unfold chi
  rw [he, charPlaq_conj G R]

theorem layer_average (x z : X) :
    wilsonLayer C t S x z = ∫ g, K x (gauge3D g z) ∂νS := by
  unfold wilsonLayer
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only [bareLayer]
  rw [boundary_gauge]
  rfl

/-- For n interior slices the slab has n+1 transfer steps. -/
def bareSlab (n : ℕ) := slab μS K n

local notation "B" => bareSlab S t

theorem bareSlab_cont (n : ℕ) : Continuous (Function.uncurry (B n)) :=
  continuous_slab μS (bare_cont S t) n

theorem bareSlab_pos (n : ℕ) (x z : X) : 0 < B n x z :=
  slab_pos μS (bare_cont S t) (bare_pos S t) n x z

theorem bareSlab_symm (n : ℕ) (x z : X) : B n x z = B n z x :=
  slab_symm μS (bare_cont S t) (bare_symm S t) n x z

theorem bareSlab_gauge (n : ℕ) (g : Γ) (x z : X) :
    B n (gauge3D g x) (gauge3D g z) = B n x z := by
  induction n generalizing x with
  | zero => exact bare_gauge S t g x z
  | succ n ih =>
    change joinSlabs μS K (B n) _ _ = joinSlabs μS K (B n) _ _
    unfold joinSlabs
    rw [← gauge_integral S g (fun y ↦ K (gauge3D g x) y * B n y (gauge3D g z))]
    simp only [bare_gauge, ih]

theorem bare_move (n : ℕ) (g : Γ) (x z : X) :
    B n (gauge3D g x) z = B n x (gauge3D g⁻¹ z) := by
  have he := bareSlab_gauge S t n g x (gauge3D g⁻¹ z)
  rwa [← gauge3D_mul, mul_inv_cancel, gauge3D_one] at he

theorem projected_right (n : ℕ) (g : Γ) (x z : X) :
    wilsonSlab C t S n x (gauge3D g z) = wilsonSlab C t S n x z := by
  induction n generalizing x with
  | zero =>
    change wilsonLayer C t S x _ = wilsonLayer C t S x z
    rw [layer_average, layer_average]
    simp_rw [← gauge3D_mul]
    unfold siteHaar3D
    exact integral_mul_right_eq_self (fun h ↦ K x (gauge3D h z)) g
  | succ n ih =>
    change joinSlabs μS (wilsonLayer C t S) (wilsonSlab C t S n) _ _ =
      joinSlabs μS (wilsonLayer C t S) (wilsonSlab C t S n) _ _
    unfold joinSlabs
    simp_rw [ih]

theorem projected_left (n : ℕ) (g : Γ) (x z : X) :
    wilsonSlab C t S n (gauge3D g x) z = wilsonSlab C t S n x z := by
  have he := slab_symm μS (wilsonLayer_continuous C t S) (wilsonLayer_symm C t S) n
  unfold wilsonSlab
  rw [he _ z, he x z]
  exact projected_right S t n g z x

theorem slab_average (n : ℕ) (x z : X) :
    wilsonSlab C t S n x z = ∫ g, B n x (gauge3D g z) ∂νS := by
  induction n generalizing x with
  | zero => exact layer_average S t x z
  | succ n ih =>
    have hc := continuous_slab μS (wilsonLayer_continuous C t S) n
    have hg : Continuous (fun p : Γ × X ↦ gauge3D p.1 p.2) :=
      gauge_cont S continuous_fst continuous_snd
    have hi₁ : Integrable (Function.uncurry fun y g ↦
        K x (gauge3D g y) * wilsonSlab C t S n y z) ((μS).prod νS) :=
      cInt (((bare_cont S t).comp (continuous_const.prodMk (hg.comp continuous_swap))).mul
        (hc.comp (continuous_fst.prodMk continuous_const)))
    have hi₂ : Integrable (Function.uncurry fun y g ↦
        K x y * B n y (gauge3D g z)) ((μS).prod νS) :=
      cInt (((bare_cont S t).comp (continuous_const.prodMk continuous_fst)).mul
        ((bareSlab_cont S t n).comp (continuous_fst.prodMk
          (gauge_cont S continuous_snd continuous_const))))
    have he (g : Γ) : (∫ y, K x (gauge3D g y) * wilsonSlab C t S n y z ∂μS) =
        ∫ y, K x y * wilsonSlab C t S n y z ∂μS := by
      rw [← gauge_integral S g (fun y ↦ K x y * wilsonSlab C t S n y z)]
      simp_rw [projected_left]
    change (∫ y, wilsonLayer C t S x y * wilsonSlab C t S n y z ∂μS) =
      ∫ g, ∫ y, K x y * B n y (gauge3D g z) ∂μS ∂νS
    simp_rw [layer_average, ← integral_mul_const]
    rw [integral_integral_swap hi₁]
    simp_rw [he]
    rw [integral_const, probReal_univ, one_smul, ← integral_integral_swap hi₂]
    simp_rw [ih, integral_const_mul]

/-- A gauge change at one vertex of the slice. -/
def atVertex (u : Site3D S) (g : G) : Γ := fun v ↦ if v = u then g else 1

omit [∀ i, NeZero (S i)] in
theorem vertex_one (u : Site3D S) : atVertex S u 1 = 1 := by funext v; simp [atVertex]

omit [∀ i, NeZero (S i)] in
theorem vertex_mul (u : Site3D S) (g h : G) :
    atVertex S u (g * h) = atVertex S u g * atVertex S u h := by
  funext v
  by_cases hv : v = u <;> simp [atVertex, hv]

omit [∀ i, NeZero (S i)] in
theorem vertex_inv (u : Site3D S) (g : G) :
    atVertex S u g⁻¹ = (atVertex S u g)⁻¹ := by
  funext v
  by_cases hv : v = u <;> simp [atVertex, hv]

omit [∀ i, NeZero (S i)] in
theorem vertex_cont (u : Site3D S) : Continuous (atVertex S u) := by
  refine continuous_pi fun v ↦ ?_
  by_cases hv : v = u
  · simp only [atVertex, ite_eq_left hv]
    exact continuous_id
  · simpa only [atVertex, ite_eq_right hv] using
      (continuous_const : Continuous (fun _ : G ↦ (1 : G)))

private lemma diag_plus (a b : ℝ) : Dmat (a + b) = Dmat a * Dmat b := by
  rw [su2_eq_iff_col0]
  simp only [su2_mul_entry00, Dmat_entry00, Dmat_entry10, su2_mul_entry10, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_zero, zero_mul, add_zero, sub_zero, and_self]

private lemma diag_minus (a : ℝ) : Dmat (-a) = (Dmat a)⁻¹ := by
  rw [su2_eq_iff_col0, Dmat_entry10, Aperanton.SU2HotWitness.Dmat_inv_entry10,
    Dmat_entry00, Aperanton.SU2HotWitness.Dmat_inv_entry00]
  simp [← Complex.exp_conj]

open Aperanton.TemporalConvolutionAndTheSignedCostOfMovingWilsonBonds4D (moved midpoint)
open Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D (linkWeight)

private lemma edge_pair (ht : 0 ≤ t) (x : G) (a : ℝ) :
    2 * (t * chi x - t * a ^ 2) ≤ t * chi (Dmat a * x) + t * chi (Dmat (-a) * x) := by
  have h := midpoint ht 0 0 x a
  simp only [moved, linkWeight, pow_zero, div_one, sq, ← Real.exp_add, Real.exp_le_exp] at h
  linarith only [h]

private lemma chi_cycle (x y : G) : chi (x * y) = chi (y * x) := by
  have h := charPlaq_conj G R x (y * x)
  rw [← mul_assoc, mul_assoc (_ * _), mul_inv_cancel, mul_one] at h
  exact h

def incidence (u : Site3D S) (e : Link3D S) : ℝ :=
  (if e.1 = u then 1 else 0) + (if shiftSite3D e.1 e.2 = u then 1 else 0)

theorem six_edges (u : Site3D S) : ∑ e : Link3D S, incidence S u e = 6 := by
  rw [Fintype.sum_prod_type_right]
  have hi (a : Fin 3) : (∑ x : Site3D S, incidence S u (x,a)) = 2 := by
    have he (x : Site3D S) : shiftSite3D x a = shiftSite3D 0 a + x := by
      simpa only [zero_add] using Aperanton.SliceSpaceShift4D.shiftSite3D_add 0 x a
    have hh := Equiv.sum_comp (Equiv.addLeft (shiftSite3D (0 : Site3D S) a))
      (fun x ↦ if x = u then (1 : ℝ) else 0)
    simp only [Equiv.coe_addLeft, ← he] at hh
    simp only [incidence, sum_add_distrib, hh]
    norm_num
  simp_rw [hi]
  norm_num

omit [∀ i, NeZero (S i)] in
private lemma edge_rotate (hs : ∀ i, 2 ≤ S i) (ht : 0 ≤ t) (u : Site3D S)
    (a : ℝ) (x z : X) (e : Link3D S) :
    2 * (t * chi (z e * (x e)⁻¹) - incidence S u e * (t * a ^ 2)) ≤
      t * chi (gauge3D (atVertex S u (Dmat a)) z e * (x e)⁻¹) +
      t * chi (gauge3D (atVertex S u (Dmat (-a))) z e * (x e)⁻¹) := by
  by_cases h : e.1 = u
  · have hx := Aperanton.LayerReflectionConfig4D.shiftSite3D_ne e.2 (hs e.2) e.1
    have hn : shiftSite3D e.1 e.2 ≠ u := by rwa [← h]
    simp only [gauge3D, atVertex, incidence, ite_eq_left h, ite_eq_right hn, inv_one, mul_one,
      add_zero, one_mul, mul_assoc]
    exact edge_pair t ht _ a
  · by_cases hn : shiftSite3D e.1 e.2 = u
    · simp only [gauge3D, atVertex, incidence, ite_eq_right h, ite_eq_left hn, one_mul, zero_add]
      have he (b : ℝ) : chi (z e * (Dmat b)⁻¹ * (x e)⁻¹) =
          chi (Dmat (-b) * ((x e)⁻¹ * z e)) := by
        rw [diag_minus, mul_assoc, chi_cycle, mul_assoc]
      rw [he, he, neg_neg, chi_cycle (z e), add_comm]
      exact edge_pair t ht _ a
    · simp only [gauge3D, atVertex, incidence, ite_eq_right h, ite_eq_right hn, one_mul, inv_one,
        mul_one, add_zero, zero_mul, sub_zero]
      linarith

theorem layer_midpoint (hs : ∀ i, 2 ≤ S i) (ht : 0 ≤ t) (u : Site3D S)
    (a : ℝ) (x z : X) :
    (Real.exp (-(6 * t * a ^ 2)) * K x z) ^ 2 ≤
      K x (gauge3D (atVertex S u (Dmat a)) z) *
      K x (gauge3D (atVertex S u (Dmat (-a))) z) := by
  have he := sum_le_sum (s := univ) fun e _ ↦ edge_rotate S t hs ht u a x z e
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, six_edges, sum_add_distrib] at he
  unfold bareLayer
  rw [boundary_gauge, boundary_gauge, ← mul_assoc, mul_pow, mul_mul_mul_comm,
    ← sq, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [he]

private lemma mean_pair {f h b : X → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hb : Continuous b) (h₁ : ∀ x, 0 < f x) (h₂ : ∀ x, 0 < h x)
    (h₃ : ∀ x, 0 < b x) (he : ∀ x, b x ^ 2 ≤ f x * h x) :
    (∫ x, b x ∂μS) ^ 2 ≤ (∫ x, f x ∂μS) * ∫ x, h x ∂μS := by
  have ha : ∀ x, b x ≤ Real.sqrt (f x) * Real.sqrt (h x) := by
    intro x
    rw [← Real.sqrt_mul (h₁ x).le]
    exact (Real.le_sqrt (h₃ x).le (mul_nonneg (h₁ x).le (h₂ x).le)).mpr (he x)
  have hi := integral_mono (μ := μS) (cInt hb) (cInt (hf.sqrt.mul hh.sqrt)) ha
  refine (pow_le_pow_left₀ (integral_nonneg fun x ↦ (h₃ x).le) hi 2).trans ?_
  simpa only [Pi.mul_apply, Function.comp_apply, Real.mul_self_sqrt (h₁ _).le,
    Real.mul_self_sqrt (h₂ _).le] using integral_mul_sq_le μS hf.sqrt hh.sqrt

/-- Kernel with exactly 2^d time steps. -/
def dyad (d : ℕ) := B (2 ^ d - 1)

local notation "D" => dyad S t

theorem dyad_double (d : ℕ) :
    D (d + 1) = joinSlabs μS (D d) (D d) := by
  unfold dyad bareSlab
  rw [join_slab μS (bare_cont S t)]
  congr 1
  rw [pow_succ]
  have h : 0 < 2 ^ d := by positivity
  omega

theorem dyad_pos (d : ℕ) (x z : X) : 0 < D d x z := bareSlab_pos S t _ x z

theorem dyad_cont (d : ℕ) : Continuous (Function.uncurry (D d)) := bareSlab_cont S t _

theorem dyad_split (d : ℕ) (x z : X) (g : Γ) :
    D (d + 1) x (gauge3D (g * g) z) =
      ∫ y, D d x (gauge3D g y) * D d y (gauge3D g z) ∂μS := by
  rw [dyad_double, gauge3D_mul]
  unfold joinSlabs
  rw [← gauge_integral S g (fun y ↦ D d x y * D d y (gauge3D g (gauge3D g z)))]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    congrArg (D d x (gauge3D g y) * ·) (bareSlab_gauge S t _ g y (gauge3D g z)))

/-- Spreading the rotation over twice as many time steps halves its cost. -/
theorem dyad_midpoint (hs : ∀ i, 2 ≤ S i) (ht : 0 ≤ t) (u : Site3D S)
    (d : ℕ) (a : ℝ) (x z : X) :
    (Real.exp (-(6 * t * a ^ 2 / 2 ^ d)) * D d x z) ^ 2 ≤
      D d x (gauge3D (atVertex S u (Dmat a)) z) *
      D d x (gauge3D (atVertex S u (Dmat (-a))) z) := by
  induction d generalizing a x z with
  | zero =>
    rw [pow_zero, div_one]
    exact layer_midpoint S t hs ht u a x z
  | succ d ih =>
    let r := Real.exp (-(6 * t * (a / 2) ^ 2 / 2 ^ d))
    let A := fun b ↦ atVertex S u (Dmat b)
    let f := fun b y ↦ D d x (gauge3D (A b) y) * D d y (gauge3D (A b) z)
    have hr : Real.exp (-(6 * t * a ^ 2 / 2 ^ (d + 1))) = r * r := by
      unfold r
      rw [← Real.exp_add, pow_succ]
      congr 1
      ring
    have he (b : ℝ) : D (d + 1) x (gauge3D (atVertex S u (Dmat b)) z) =
        ∫ y, f (b / 2) y ∂μS := by
      have ha : atVertex S u (Dmat b) = A (b / 2) * A (b / 2) := by
        unfold A
        rw [← vertex_mul, ← diag_plus, add_halves]
      rw [ha]
      exact dyad_split S t d x z (A (b / 2))
    have hc := dyad_cont S t d
    have hp := dyad_pos S t d
    have hf (b : ℝ) : Continuous (f b) :=
      (hc.comp (continuous_const.prodMk (gauge_cont S continuous_const continuous_id))).mul
        (hc.comp (continuous_id.prodMk continuous_const))
    have hpos (b : ℝ) (y : X) : 0 < f b y := mul_pos (hp _ _) (hp _ _)
    rw [he, he, neg_div, hr, dyad_double]
    unfold joinSlabs
    rw [← integral_const_mul]
    refine mean_pair S (hf _) (hf _)
      (continuous_const.mul ((hc.comp (continuous_const.prodMk continuous_id)).mul
        (hc.comp (continuous_id.prodMk continuous_const))))
      (hpos _) (hpos _) (fun y ↦ mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
        (mul_pos (hp _ _) (hp _ _))) ?_
    intro y
    dsimp only [f]
    calc
      _ = (r * D d x y) ^ 2 * (r * D d y z) ^ 2 := by ring
      _ ≤ _ := by
        refine (mul_le_mul (ih (a / 2) x y) (ih (a / 2) y z) (sq_nonneg _)
          (mul_nonneg (hp _ _).le (hp _ _).le)).trans_eq ?_
        unfold A
        ring

/-- Bounds on ratios with a uniform dependence on the chosen vertex. -/
def Flat (k : X → X → ℝ) (δ : ℝ) : Prop :=
  ∀ (u : Site3D S) (g : G) (x z : X),
    k x (gauge3D (atVertex S u g) z) ≤ (1 + δ) * k x z

private lemma orbit_max (d : ℕ) (u : Site3D S) (x z : X) :
    ∃ z₀ : X, (∀ g : G, D d x (gauge3D (atVertex S u g) z₀) ≤ D d x z₀) ∧
      ∀ y : G, ∃ g : G, gauge3D (atVertex S u g) z₀ = gauge3D (atVertex S u y) z := by
  have hc : Continuous (fun h ↦ D d x (gauge3D (atVertex S u h) z)) :=
    (dyad_cont S t d).comp
      (continuous_const.prodMk (gauge_cont S (vertex_cont S u) continuous_const))
  obtain ⟨h, -, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨gauge3D (atVertex S u h) z, fun g ↦ ?_,
    fun y ↦ ⟨y * h⁻¹, ?_⟩⟩
  · rw [← gauge3D_mul, ← vertex_mul]
    exact hm (Set.mem_univ (g * h))
  · rw [← gauge3D_mul, ← vertex_mul, inv_mul_cancel_right]

private lemma flat_of_max (d : ℕ) {δ : ℝ}
    (h : ∀ u : Site3D S, ∀ x z : X,
      (∀ g : G, D d x (gauge3D (atVertex S u g) z) ≤ D d x z) →
        ∀ g : G, D d x z ≤ (1 + δ) * D d x (gauge3D (atVertex S u g) z)) :
    Flat S (D d) δ := by
  intro u g x z
  obtain ⟨z₀, hm, hy⟩ := orbit_max S t d u x z
  obtain ⟨b, hb⟩ := hy g
  obtain ⟨c, hc⟩ := hy 1
  rw [vertex_one, gauge3D_one] at hc
  have hl := h u x z₀ hm c
  rw [hc] at hl
  rw [← hb]
  exact (hm b).trans hl

theorem dyad_start (hs : ∀ i, 2 ≤ S i) (ht : 0 ≤ t) (d : ℕ)
    (hd : 2048 * t ≤ (2 : ℝ) ^ d) : Flat S (D d) (1 / 4) := by
  refine flat_of_max S t d ?_
  intro u x z hm g
  let a := Real.arccos (chi g / 2)
  obtain ⟨v, hv⟩ := su2_conj_Dmat_arccos g
  change v⁻¹ * g * v = Dmat a at hv
  let w := atVertex S u v⁻¹
  have he (b : ℝ) :
      D d (gauge3D w x) (gauge3D (atVertex S u (Dmat b)) (gauge3D w z)) =
        D d x (gauge3D (atVertex S u (v * Dmat b * v⁻¹)) z) := by
    have ha : atVertex S u (Dmat b) * w =
        w * atVertex S u (v * Dmat b * v⁻¹) := by
      unfold w
      rw [← vertex_mul, ← vertex_mul]
      congr 1
      group
    rw [← gauge3D_mul, ha, gauge3D_mul]
    exact bareSlab_gauge S t _ w x _
  have h := dyad_midpoint S t hs ht u d a (gauge3D w x) (gauge3D w z)
  have h₀ : D d (gauge3D w x) (gauge3D w z) = D d x z := bareSlab_gauge S t _ w x z
  rw [he, he, h₀, ← hv, show v * (v⁻¹ * g * v) * v⁻¹ = g by group] at h
  have ha : a ^ 2 ≤ 16 := by
    have hx : a ≤ 4 := (Real.arccos_le_pi _).trans Real.pi_le_four
    nlinarith only [hx, show 0 ≤ a from Real.arccos_nonneg _]
  have hb : 6 * t * a ^ 2 / 2 ^ d ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ d)]
    linarith only [hd, mul_le_mul_of_nonneg_left ha ht, ht]
  have he' : 15 / 16 ≤ Real.exp (-(6 * t * a ^ 2 / 2 ^ d)) := by
    linarith only [hb, Real.add_one_le_exp (-(6 * t * a ^ 2 / 2 ^ d))]
  have hp := dyad_pos S t d x z
  have hh := (pow_le_pow_left₀ (by positivity : 0 ≤ 15 / 16 * D d x z)
    (mul_le_mul_of_nonneg_right he' hp.le) 2).trans
      (h.trans (mul_le_mul_of_nonneg_left (hm _) (dyad_pos S t d x _).le))
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh, sq_nonneg (D d x z)]

theorem dyad_diff {d : ℕ} {δ : ℝ} (h : Flat S (D d) δ)
    (u : Site3D S) (g : G) (x z : X) :
    |D d x (gauge3D (atVertex S u g) z) - D d x z| ≤ δ * D d x z := by
  let w := gauge3D (atVertex S u g) z
  have he : gauge3D (atVertex S u g⁻¹) w = z := by
    unfold w
    rw [← gauge3D_mul, ← vertex_mul, inv_mul_cancel, vertex_one, gauge3D_one]
  have hl := h u g⁻¹ x w
  rw [he] at hl
  have hu := h u g x z
  change D d x w ≤ _ at hu
  change |D d x w - D d x z| ≤ _
  have hδ : 0 ≤ δ := by
    have hh := h u 1 x z
    rw [vertex_one, gauge3D_one] at hh
    exact nonneg_of_mul_nonneg_left (by linarith only [hh] : 0 ≤ δ * D d x z)
      (dyad_pos S t d x z)
  rw [abs_le]
  constructor
  · by_cases hm : D d x w ≤ D d x z
    · linarith only [hl, mul_le_mul_of_nonneg_left hm hδ]
    · linarith only [hm, mul_nonneg hδ (dyad_pos S t d x z).le]
  · linarith only [hu]

/-- Translation of the middle slice cancels the two terms of first order. -/
theorem dyad_second_difference {d : ℕ} {δ : ℝ} (h : Flat S (D d) δ)
    (u : Site3D S) (g : G) (x z : X) :
    (2 - δ ^ 2) * D (d + 1) x z ≤
      D (d + 1) x (gauge3D (atVertex S u g) z) +
      D (d + 1) x (gauge3D (atVertex S u g⁻¹) z) := by
  let w := atVertex S u g
  let A := D d x
  let F := fun y ↦ D d y z
  let T := gauge3D (atVertex S u g⁻¹)
  let J := fun y ↦ D d y (gauge3D w z)
  have ca : Continuous A := (dyad_cont S t d).comp (continuous_const.prodMk continuous_id)
  have cf : Continuous F := (dyad_cont S t d).comp (continuous_id.prodMk continuous_const)
  have ct : Continuous T := (gaugeHomeomorph3D G (atVertex S u g⁻¹)).continuous
  have cj : Continuous J := (dyad_cont S t d).comp (continuous_id.prodMk continuous_const)
  have h₁ : (∫ y, A (T y) * J y ∂μS) = D (d + 1) x z := by
    rw [← gauge_integral S w (fun y ↦ A (T y) * J y), dyad_double]
    unfold joinSlabs
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have he : T (gauge3D w y) = y := by
      unfold T w
      rw [← gauge3D_mul, ← vertex_mul, inv_mul_cancel, vertex_one, gauge3D_one]
    dsimp only [J, A]
    rw [he]
    exact congrArg (D d x y * ·) (bareSlab_gauge S t _ w y z)
  have h₂ : (∫ y, A (T y) * F y ∂μS) =
      D (d + 1) x (gauge3D (atVertex S u g⁻¹) z) := by
    rw [← gauge_integral S w (fun y ↦ A (T y) * F y), dyad_double]
    unfold joinSlabs
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have he : T (gauge3D w y) = y := by
      unfold T w
      rw [← gauge3D_mul, ← vertex_mul, inv_mul_cancel, vertex_one, gauge3D_one]
    dsimp only [F, A]
    rw [he, vertex_inv]
    exact congrArg (D d x y * ·) (bare_move S t _ w y z)
  have h₀ : (∫ y, A y * F y ∂μS) = D (d + 1) x z := by rw [dyad_double]; rfl
  have h₃ : (∫ y, A y * J y ∂μS) =
      D (d + 1) x (gauge3D (atVertex S u g) z) := by rw [dyad_double]; rfl
  have hp (y : X) :
      -(δ ^ 2) * (A y * F y) ≤
        (A y * J y + A (T y) * F y) - (A y * F y + A (T y) * J y) := by
    have he := mul_le_mul (dyad_diff S t h u g⁻¹ x y) (dyad_diff S t h u g y z)
      (abs_nonneg _) ((abs_nonneg _).trans (dyad_diff S t h u g⁻¹ x y))
    rw [← abs_mul] at he
    change |(A (T y) - A y) * (J y - F y)| ≤ (δ * A y) * (δ * F y) at he
    linarith only [(abs_le.mp he).2]
  have ha := cInt (μ := μS) (ca.mul cj)
  have hb := cInt (μ := μS) ((ca.comp ct).mul cf)
  have hc := cInt (μ := μS) (ca.mul cf)
  have hd := cInt (μ := μS) ((ca.comp ct).mul cj)
  have hm := integral_mono (hc.const_mul (-(δ ^ 2))) ((ha.add hb).sub (hc.add hd)) hp
  have he := integral_sub (ha.add hb) (hc.add hd)
  have hi := integral_add ha hb
  have hj := integral_add hc hd
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply] at he hi hj hm
  rw [integral_const_mul, he, hi, hj, h₀, h₁, h₂, h₃] at hm
  linarith only [hm]

theorem dyad_gain {d : ℕ} {δ : ℝ} (h : Flat S (D d) δ) (hδ : δ ^ 2 ≤ 1 / 2) :
    Flat S (D (d + 1)) (2 * δ ^ 2) := by
  refine flat_of_max S t (d + 1) ?_
  intro u x z hm g
  have he := dyad_second_difference S t h u g x z
  have hb : (1 - δ ^ 2) * D (d + 1) x z ≤ D (d + 1) x (gauge3D (atVertex S u g) z) := by
    linarith only [he, hm g⁻¹]
  have hc : 1 ≤ (1 + 2 * δ ^ 2) * (1 - δ ^ 2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hδ (sq_nonneg δ)]
  calc
    _ = 1 * D (d + 1) x z := (one_mul _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (dyad_pos S t _ x z).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by positivity))

theorem dyad_decay (hs : ∀ i, 2 ≤ S i) (ht : 0 ≤ t) {d : ℕ}
    (hd : 2048 * t ≤ (2 : ℝ) ^ d) (b : ℕ) :
    Flat S (D (d + b)) ((1 / 2 : ℝ) ^ (2 ^ b) / 2) := by
  induction b with
  | zero =>
    norm_num
    exact dyad_start S t hs ht d hd
  | succ b ih =>
    have h₁ : (1 / 2 : ℝ) ^ (2 ^ b) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ : 0 ≤ (1 / 2 : ℝ) ^ (2 ^ b) := by positivity
    have hh := dyad_gain S t ih (by nlinarith only [h₁, h₂])
    rw [← add_assoc, pow_succ, pow_mul]
    convert hh using 1
    ring

/-- The same sufficient slab length as in the one-bond estimate, with
the full spatial interaction at every time step. -/
theorem dyad_flat (hs : ∀ i, 2 ≤ S i) {j d : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hd : 8192 * j ^ 2 ≤ 2 ^ d) :
    Flat S (D d) (Real.exp (-8 * j)) := by
  let a := Nat.log 2 (640 * j)
  have ha : 2 ^ a ≤ 640 * j := Nat.pow_log_le_self _ (by omega)
  have ha' : 640 * j < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at ha'
  have h₁ : 2048 * t ≤ (2 : ℝ) ^ a := by
    have hh : 320 * (j : ℝ) ≤ 2 ^ a := by
      exact_mod_cast (show 320 * j ≤ 2 ^ a by omega)
    linarith only [hh, (band_bound hj ht).2, Nat.cast_nonneg (α := ℝ) j]
  have h₂ : 2 ^ a * (12 * j) ≤ 2 ^ d := by
    calc
      _ ≤ 640 * j * (12 * j) := Nat.mul_le_mul_right _ ha
      _ ≤ 8192 * j ^ 2 := by nlinarith
      _ ≤ _ := hd
  have ha₀ : a ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 12 * j)).trans h₂)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha₀
  rw [pow_add] at h₂
  have hb : 12 * (j : ℝ) ≤ 2 ^ b := by
    exact_mod_cast le_of_mul_le_mul_left h₂ (by positivity : (0 : ℕ) < 2 ^ a)
  have he : (1 / 2 : ℝ) ^ (2 ^ b) ≤ Real.exp (-8 * j) := by
    have hc : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [hc, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    linarith only [hb, Nat.cast_nonneg (α := ℝ) j, mul_le_mul_of_nonneg_left
      Real.log_two_gt_d9.le (by positivity : (0 : ℝ) ≤ 2 ^ b)]
  intro u g x z
  refine (dyad_decay S t hs (band_bound hj ht).1.le h₁ b u g x z).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he, Real.exp_pos (-8 * (j : ℝ))])
    (dyad_pos S t _ x z).le

/-- Any additional transfer steps on the left preserve the bound. -/
theorem extend_flat {d n : ℕ} (hd : 2 ^ d ≤ n + 1) {δ : ℝ}
    (h : Flat S (D d) δ) : Flat S (B n) δ := by
  induction n with
  | zero =>
    have he : 2 ^ d - 1 = 0 := by omega
    simpa only [dyad, he] using h
  | succ n ih =>
    by_cases hn : 2 ^ d ≤ n + 1
    · intro u g x z
      change joinSlabs μS K (B n) x _ ≤ _ * joinSlabs μS K (B n) x z
      have hi (w : X) : Integrable (fun y ↦ K x y * B n y w) μS :=
        cInt (((bare_cont S t).comp (continuous_const.prodMk continuous_id)).mul
          ((bareSlab_cont S t n).comp (continuous_id.prodMk continuous_const)))
      unfold joinSlabs
      rw [← integral_const_mul]
      refine integral_mono (hi _) ((hi z).const_mul _) fun y ↦ ?_
      dsimp only
      rw [mul_left_comm (1 + δ)]
      exact mul_le_mul_of_nonneg_left (ih hn u g y z) (bare_pos S t x y).le
    · have he : 2 ^ d - 1 = n + 1 := by omega
      simpa only [dyad, he] using h

theorem slab_flat (hs : ∀ i, 2 ≤ S i) {j n : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hn : 16384 * j ^ 2 ≤ n + 1) :
    Flat S (B n) (Real.exp (-8 * j)) := by
  let d := Nat.log 2 (8192 * j ^ 2) + 1
  have hl : 8192 * j ^ 2 ≤ 2 ^ d := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hu : 2 ^ d ≤ n + 1 := by
    unfold d
    rw [pow_succ]
    have hh := Nat.pow_log_le_self 2 (by positivity : 8192 * j ^ 2 ≠ 0)
    omega
  exact extend_flat S t hu (dyad_flat S t hs hj ht hl)

theorem flat_orbit {n : ℕ} {δ : ℝ} (h : Flat S (B n) δ)
    (x z : X) (g : Γ) :
    B n x (gauge3D g z) ≤ Real.exp (Fintype.card (Site3D S) * δ) * B n x z := by
  let f := fun (s : Finset (Site3D S)) (u : Site3D S) ↦ if u ∈ s then g u else 1
  have he (s : Finset (Site3D S)) :
      B n x (gauge3D (f s) z) ≤ Real.exp (s.card * δ) * B n x z := by
    induction s using Finset.induction_on with
    | empty =>
      have h₀ : f ∅ = 1 := by funext u; simp [f]
      rw [h₀, gauge3D_one, card_empty, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
    | @insert u s hu ih =>
      have hi : f (insert u s) = atVertex S u (g u) * f s := by
        funext y
        by_cases hy : y = u
        · subst y
          simp [f, hu, atVertex]
        · simp [f, hy, atVertex]
      rw [hi, gauge3D_mul, card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _), mul_assoc]
      exact (h u (g u) x _).trans (mul_le_mul (by linarith only [Real.add_one_le_exp δ]) ih
        (bareSlab_pos S t n x _).le (Real.exp_pos _).le)
  have hu : f univ = g := by funext y; simp [f]
  simpa only [hu, card_univ] using he univ

local notation "P" => wilsonSlab C t S

theorem projected_pos (n : ℕ) (x z : X) : 0 < P n x z :=
  slab_pos μS (wilsonLayer_continuous C t S) (wilsonLayer_pos C t S) n x z

theorem projected_cont (n : ℕ) : Continuous (Function.uncurry (P n)) :=
  continuous_slab μS (wilsonLayer_continuous C t S) n

theorem projection_pair {n : ℕ} {δ : ℝ} (h : Flat S (B n) δ) (x z : X) :
    P n x z ≤ Real.exp (Fintype.card (Site3D S) * δ) * B n x z ∧
    B n x z ≤ Real.exp (Fintype.card (Site3D S) * δ) * P n x z := by
  have hi : Integrable (fun g ↦ B n x (gauge3D g z)) νS :=
    cInt ((bareSlab_cont S t n).comp (continuous_const.prodMk
      (gauge_cont S continuous_id continuous_const)))
  rw [slab_average]
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const _) (flat_orbit S t h x z)
  · rw [← integral_const_mul]
    have he (g : Γ) : B n x z ≤
        Real.exp (Fintype.card (Site3D S) * δ) * B n x (gauge3D g z) := by
      have h' := flat_orbit S t h x (gauge3D g z) g⁻¹
      rwa [← gauge3D_mul, inv_mul_cancel, gauge3D_one] at h'
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) (hi.const_mul _) he

/-- Gauge projection changes log amplitudes by a uniform amount at both endpoints. -/
theorem slab_log_bounds (hs : ∀ i, 2 ≤ S i) {j n : ℕ} (hj : 120 ≤ j)
    (ht : t ∈ band j) (hn : 16384 * j ^ 2 ≤ n + 1) (x z : X) :
    |Real.log (B n x z) - Real.log (P n x z)| ≤
      Fintype.card (Site3D S) * Real.exp (-8 * j) := by
  obtain ⟨hl, hu⟩ := projection_pair S t (slab_flat S t hs hj ht hn) x z
  have hp := projected_pos S t n x z
  have hb := bareSlab_pos S t n x z
  have ha := Real.log_le_log hp hl
  have hc := Real.log_le_log hb hu
  rw [Real.log_mul (Real.exp_pos _).ne' hb.ne', Real.log_exp] at ha
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hc
  rw [abs_le]
  constructor <;> linarith only [ha, hc]

theorem invariant_wave (n : ℕ) {f : X → ℝ} (hf : Continuous f)
    (hg : ∀ (g : Γ) (z : X), f (gauge3D g z) = f z) (x : X) :
    evolve μS (B n) f x = evolve μS (P n) f x := by
  have he (g : Γ) : (∫ y, B n x (gauge3D g y) * f y ∂μS) =
      ∫ y, B n x y * f y ∂μS := by
    rw [← gauge_integral S g (fun y ↦ B n x y * f y)]
    simp_rw [hg]
  have hi : Integrable (Function.uncurry fun y g ↦
      B n x (gauge3D g y) * f y) ((μS).prod νS) :=
    cInt (((bareSlab_cont S t n).comp (continuous_const.prodMk
      (gauge_cont S continuous_snd continuous_fst))).mul (hf.comp continuous_fst))
  unfold evolve
  simp_rw [slab_average, ← integral_mul_const]
  rw [integral_integral_swap hi]
  simp_rw [he]
  rw [integral_const, probReal_univ, one_smul]

theorem projection_orthogonal (n : ℕ) :
    (∫ p : X × X, B n p.1 p.2 * P n p.1 p.2 ∂(μS).prod μS) = mass μS (P n) := by
  have hc := bareSlab_cont S t n
  have hw := projected_cont S t n
  unfold mass
  rw [integral_prod (fun p : X × X ↦ B n p.1 p.2 * P n p.1 p.2) (cInt (hc.mul hw)),
    integral_prod (fun p : X × X ↦ P n p.1 p.2 ^ 2) (cInt (hw.pow 2))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hp : Continuous (P n x) := hw.comp (continuous_const.prodMk continuous_id)
  have he := invariant_wave S t n hp (fun g z ↦ projected_right S t n g x z) x
  simpa only [evolve, sq] using he

/-- The excess partition function is the squared norm of exactly the
component removed by the gauge projection. -/
theorem projection_split (n : ℕ) :
    mass μS (B n) = mass μS (P n) + mass μS (fun x z ↦ B n x z - P n x z) := by
  have hc := bareSlab_cont S t n
  have hw := projected_cont S t n
  have hi : Integrable (fun p : X × X ↦ B n p.1 p.2 * P n p.1 p.2) ((μS).prod μS) :=
    cInt (hc.mul hw)
  have hj : Integrable (fun p : X × X ↦ P n p.1 p.2 ^ 2) ((μS).prod μS) :=
    cInt (hw.pow 2)
  have hk : Integrable (fun p : X × X ↦ B n p.1 p.2 ^ 2) ((μS).prod μS) :=
    cInt (hc.pow 2)
  have h := projection_orthogonal S t n
  unfold mass at *
  simp_rw [sub_sq, mul_assoc (2 : ℝ)]
  have he := integral_add (hk.sub (hi.const_mul 2)) hj
  simp only [Pi.sub_apply] at he
  rw [he, integral_sub hk (hi.const_mul 2), integral_const_mul, h]
  ring

theorem orbit_error {n : ℕ} {δ : ℝ} (h : Flat S (B n) δ) (hδ : 0 ≤ δ) (x z : X) :
    |B n x z - P n x z| ≤ (Real.exp (Fintype.card (Site3D S) * δ) - 1) * P n x z := by
  obtain ⟨hl, hu⟩ := projection_pair S t h x z
  have he : 1 ≤ Real.exp (Fintype.card (Site3D S) * δ) := Real.one_le_exp (by positivity)
  rw [abs_le]
  constructor
  · by_cases hb : B n x z ≤ P n x z
    · have hh := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he)
      linarith only [hh, hl]
    · linarith only [hb, mul_nonneg (sub_nonneg.mpr he) (projected_pos S t n x z).le]
  · linarith only [hu]

theorem mass_bounds {n : ℕ} {δ : ℝ} (h : Flat S (B n) δ) (hδ : 0 ≤ δ) :
    mass μS (P n) ≤ mass μS (B n) ∧ mass μS (B n) ≤
      (1 + (Real.exp (Fintype.card (Site3D S) * δ) - 1) ^ 2) * mass μS (P n) := by
  have hc := bareSlab_cont S t n
  have hw := projected_cont S t n
  rw [projection_split, add_mul, one_mul]
  refine ⟨le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _),
    add_le_add_right ?_ _⟩
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono (cInt ((hc.sub hw).pow 2)) ((cInt (hw.pow 2)).const_mul _) fun p ↦ ?_
  dsimp only [Function.uncurry]
  rw [← mul_pow, ← sq_abs (B n p.1 p.2 - _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (orbit_error S t h hδ _ _) 2

theorem vacuum_orbit (n q : ℕ) :
    (evolve μS (B n))^[q] H = (evolve μS (P n))^[q] H := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hc := (orbit_pos μS (projected_cont S t n) (projected_pos S t n)
      (boundary_cont S t) (boundary_pos S t) q).1
    refine funext (invariant_wave S t n hc ?_)
    intro g z
    cases q with
    | zero => exact boundary_gauge S t g z
    | succ q =>
      rw [Function.iterate_succ_apply']
      unfold evolve
      simp_rw [projected_left]

section Vacuum

open Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D
variable (t : ℝ) (m : ℕ)

local notation "σ" => sliceHaar3D G (spatial m)
local notation "U" => bareSlab (spatial m) t m
local notation "V" => wilsonSlab C t (spatial m) m
local notation "H₀" => boundary (spatial m) t

/-- The entire change in the vacuum fraction is in the normalization. -/
def bareShare := mass σ V / mass σ U * vacuumShare t m

theorem bareShare_pos (ht : 0 ≤ t) : 0 < bareShare t m :=
  mul_pos (div_pos (mass_pos σ (projected_cont _ _ _) (projected_pos _ _ _))
    (mass_pos σ (bareSlab_cont _ _ _) (bareSlab_pos _ _ _))) (share_pos t m ht)

theorem bare_free (q : ℕ) :
    capture σ U ((evolve σ U)^[q] H₀) = mass σ V / mass σ U * freeScore t m q := by
  have hu := mass_pos σ (bareSlab_cont (spatial m) t m) (bareSlab_pos (spatial m) t m)
  have hv := mass_pos σ (projected_cont (spatial m) t m) (projected_pos (spatial m) t m)
  have he : evolve σ U ((evolve σ V)^[q] H₀) = evolve σ V ((evolve σ V)^[q] H₀) := by
    have hh := vacuum_orbit (spatial m) t m (q + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', vacuum_orbit] at hh
    exact hh
  rw [vacuum_orbit]
  unfold freeScore capture
  dsimp only
  rw [he]
  have h₀ := orbit_pos σ (projected_cont (spatial m) t m) (projected_pos (spatial m) t m)
    (boundary_cont (spatial m) t) (boundary_pos (spatial m) t) q
  have hd := energy_pos σ h₀.1 h₀.2
  field_simp

theorem bare_free_limit (ht : 0 ≤ t) :
    Tendsto (fun q ↦ capture σ U ((evolve σ U)^[q] H₀)) atTop (𝓝 (bareShare t m)) := by
  simp_rw [bare_free]
  exact (free_limit t m ht).const_mul _

theorem bare_trial_le (ht : 0 ≤ t) {f : WilsonSlice G m → ℝ} (hf : Continuous f)
    (hp : ∀ x, 0 < f x) : capture σ U f ≤ bareShare t m := by
  have hb := boundary_pos (spatial m) t
  have hc := boundary_cont (spatial m) t
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hf.div hc fun x ↦ (hb x).ne').continuousOn
  let c := f a / H₀ a
  have hd (x) : f x ≤ c * H₀ x := (div_le_iff₀ (hb x)).mp (ha (Set.mem_univ x))
  have h₁ := energy_pos σ hf hp
  have h₂ := energy_pos σ hc hb
  have h₃ : 0 < c := div_pos (hp _) (hb _)
  let r := c ^ 2 * energy σ H₀ / energy σ f
  have hr : 0 < r := by unfold r; positivity
  have hl : Tendsto (fun q : ℕ ↦ Real.log r / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz := hl.rexp.mul (bare_free_limit t m ht)
  rw [Real.exp_zero, one_mul] at hz
  refine ge_of_tendsto hz ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  refine power_comparison σ (bareSlab_cont _ _ _) (bareSlab_pos _ _ _)
    (bareSlab_symm _ _ _) hf hp hc hb hd hq (Real.exp_pos _).le ?_
  have hn : (q : ℝ) ≠ 0 := by positivity
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn, Real.exp_log hr]
  exact (div_mul_cancel₀ _ h₁.ne').symm.le

theorem bare_is_lub (ht : 0 ≤ t) :
    IsLUB {z : ℝ | ∃ f : WilsonSlice G m → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      z = capture σ U f} (bareShare t m) := by
  constructor
  · rintro _ ⟨f, hf, hp, rfl⟩
    exact bare_trial_le t m ht hf hp
  · intro u hu
    refine le_of_tendsto (bare_free_limit t m ht) (Eventually.of_forall fun q ↦ ?_)
    obtain ⟨hf, hp⟩ := orbit_pos σ (bareSlab_cont (spatial m) t m)
      (bareSlab_pos (spatial m) t m) (boundary_cont (spatial m) t) (boundary_pos (spatial m) t) q
    exact hu ⟨_, hf, hp, rfl⟩

end Vacuum

open Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D

private lemma exp_square (x : ℝ) (hx : 0 ≤ x) :
    1 + (Real.exp x - 1) ^ 2 ≤ Real.exp (4 * x ^ 2) := by
  have hp := Real.one_le_exp hx
  by_cases ha : 1 / 2 ≤ x
  · calc
      _ ≤ Real.exp (x + x) := by rw [Real.exp_add]; nlinarith only [hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [ha])
  · have he := Real.add_one_le_exp (-x)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at he
    have hu : Real.exp x - 1 ≤ 2 * x := by
      nlinarith only [he, mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha)) (sub_nonneg.mpr hp)]
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr hp) hu 2
    linarith only [hh, Real.add_one_le_exp (4 * x ^ 2)]

theorem slab_mass_log (hs : ∀ i, 2 ≤ S i) {j n : ℕ} (hj : 120 ≤ j)
    (ht : t ∈ band j) (hn : 16384 * j ^ 2 ≤ n + 1) :
    0 ≤ Real.log (mass μS (B n)) - Real.log (mass μS (P n)) ∧
    Real.log (mass μS (B n)) - Real.log (mass μS (P n)) ≤
      4 * (Fintype.card (Site3D S) * Real.exp (-8 * j)) ^ 2 := by
  have hv := mass_pos μS (projected_cont S t n) (projected_pos S t n)
  have hu := mass_pos μS (bareSlab_cont S t n) (bareSlab_pos S t n)
  obtain ⟨ha, hb⟩ := mass_bounds S t (slab_flat S t hs hj ht hn) (Real.exp_pos _).le
  have he := Real.log_le_log hu
    (hb.trans (mul_le_mul_of_nonneg_right (exp_square _ (by positivity)) hv.le))
  rw [Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_exp] at he
  exact ⟨sub_nonneg.mpr (Real.log_le_log hv ha), sub_le_iff_le_add.mpr he⟩

section Interval

variable (M : ℕ) [NeZero M]

def gaugeError (M j : ℕ) := 256 * (M : ℝ) ^ 6 * Real.exp (j * (-10 : ℝ))

theorem gaugeError_summable (M : ℕ) : Summable (gaugeError M) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-10 : ℝ) < 0)).mul_left _

private lemma length_cost {j : ℕ} (hj : 120 ≤ j) :
    32768 * j ^ 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih, hj]

omit [NeZero M] in
private lemma site_cost {j m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M) :
    4 * (Fintype.card (Site3D (spatial m)) * Real.exp (-8 * j)) ^ 2 ≤ gaugeError M j := by
  have hcard : Fintype.card (Site3D (spatial m)) = (2 * (2 ^ j * M)) ^ 3 := by
    change Fintype.card (Fin 3 → ZMod (2 * (2 * (m + 1)))) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hm]
  rw [hcard]
  push_cast
  have he : (2 : ℝ) ^ j ≤ Real.exp j := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) j
  have h₀ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) M)) (by norm_num : (0 : ℝ) ≤ 2)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ 3)
      (Real.exp_pos (-8 * (j : ℝ))).le) 2) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  have hh : Real.exp (j * (-10 : ℝ)) =
      Real.exp j ^ 6 * Real.exp (-8 * j) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [gaugeError, hh]
  ring

theorem share_log_cost {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M) :
    0 ≤ Real.log (vacuumShare t m) - Real.log (bareShare t m) ∧
    Real.log (vacuumShare t m) - Real.log (bareShare t m) ≤ gaugeError M j := by
  have hl : 16384 * j ^ 2 ≤ m + 1 := by
    have he := (length_cost hj).trans (Nat.le_mul_of_pos_right (2 ^ j) (NeZero.pos M))
    omega
  have hs (i : Fin 3) : 2 ≤ spatial m i := by unfold spatial; omega
  have hf := slab_mass_log (spatial m) t hs hj ht hl
  have hv := mass_pos (sliceHaar3D G (spatial m)) (projected_cont (spatial m) t m)
    (projected_pos (spatial m) t m)
  have hu := mass_pos (sliceHaar3D G (spatial m)) (bareSlab_cont (spatial m) t m)
    (bareSlab_pos (spatial m) t m)
  have hp := share_pos t m (band_bound hj ht).1.le
  rw [bareShare, Real.log_mul (div_pos hv hu).ne' hp.ne', Real.log_div hv.ne' hu.ne']
  constructor <;> linarith only [hf.1, hf.2.trans (site_cost M hm)]

theorem bare_retained {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M) :
    |Real.log (bareShare t m) + Real.log (lowTrace M j t)| ≤
      matrixError M j / 2 + Real.exp (j * (-1 : ℝ)) + gaugeError M j := by
  have h := abs_le.mp (share_retained M hj ht hm)
  have hg := share_log_cost M hj ht hm
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, hg.1, hg.2]

theorem low_of_bare_trial {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M)
    (he : matrixError M j / 2 + Real.exp (j * (-1 : ℝ)) ≤ 1 / 10000)
    {f : WilsonSlice G m → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hc : 95 / 96 ≤ capture (sliceHaar3D G (spatial m)) (bareSlab (spatial m) t m) f) :
    lowTrace M j t ≤ 1 + 1 / 94 := by
  have ht₀ := (band_bound hj ht).1.le
  refine share_threshold M hj ht hm he
    ((hc.trans (bare_trial_le t m ht₀ hf hp)).trans ?_)
  exact (Real.log_le_log_iff (bareShare_pos t m ht₀) (share_pos t m ht₀)).mp
    (sub_nonneg.mp (share_log_cost M hj ht hm).1)

end Interval

end Aperanton.UniformGaugeProjectionOfTheFullWilsonSlab4D
