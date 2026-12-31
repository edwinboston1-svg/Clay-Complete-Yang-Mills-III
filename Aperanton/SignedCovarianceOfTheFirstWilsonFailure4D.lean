import Aperanton.HalfAnchorFailuresUnderTheNormalizedWilsonRedraw4D

/-!
# The same-law covariance of the first half-anchor failure

The prefix of clipped tests is fixed by the revealed walls. The final
weight need not be fixed. Project it onto those same links when using
covariance. The first failure gives a telescoping innovation cost.
A conditional copy doubles the energy. The global frozen-anchor
correction remains, comparable after normalization to the two
unpaid integrals. A second charge projects onto the anchor. Its positive
surplus requires macroscopic conditional survival and exponentially small
global product survival. The partition-function interpolation on the
sampled links therefore pays a linear cost in the length of the block.
No cutoff-independent bound on the surplus is claimed.
-/

namespace Aperanton.WilsonFirstFailure4D
open Aperanton.WilsonFresh4D
open Aperanton.WilsonRingLoss4D (move_through)
open Aperanton.WilsonBandCharge4D
open Aperanton.WilsonReturnBand4D (Reads FreeShell haar_formula joined_free held_free)
open Aperanton.WilsonRingLoss4D (signal_zero)
open Aperanton.WilsonTiltRun4D
open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonFifthTime4D (wave wave_sq wave_ct)
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual loss
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonReturnBand4D (sub_right)
open Aperanton.WilsonPriceTransport4D (creditScale inward outward)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D hiding residual
open Aperanton.WilsonFourShell4D (residual)
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem inclusion
  expectation_add expectation_scale)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont square_pos)
open Aperanton.WilsonLateTilt4D (start start_mem)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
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

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

def centeredPair (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (W f : Ω → ℝ) :=
  pairing β t Y u W f - average β t Y u W * average β t Y u f

theorem projection (β t : ℝ) {Y W f : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (H : Finset L) (cw : Continuous W) (cf : Continuous f) :
    average β t Y u (fun V ↦ W V * (redraw β t Y H u f V - average β t Y u f)) =
      centeredPair β t Y u (redraw β t Y H u W) f := by
  let R := redraw β t Y H u f
  have cr : Continuous R := redraw_cont β t hc cf H u
  have he : pairing β t Y u W R = pairing β t Y u (redraw β t Y H u W) f :=
    (paired_redraw β t hc u H cw cf).trans
      (pull β t hc u H (redraw_cont β t hc cw H u) cf (fixed_read β t Y u H W))
  have h (V) : W V * (R V - average β t Y u f) =
      W V * R V - average β t Y u f * W V := by ring
  unfold centeredPair
  rw [move_through β t hc cw u H,← he]
  change average β t Y u (fun V ↦ W V * (R V - average β t Y u f)) = _
  simp_rw [h]
  unfold pairing
  erw [avg_sub β t hc u (cw.mul cr) (continuous_const.mul cw),expectation_scale β t hc u cw,
    mul_comm (average β t Y u f)]
  rfl

theorem predictable (β t : ℝ) {Y W f : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (H : Finset L) (cw : Continuous W) (cf : Continuous f)
    (hw : ∀ V U, W (fill (fasten H u V) U) = W V) :
    average β t Y u (fun V ↦ W V * (redraw β t Y H u f V - average β t Y u f)) =
      centeredPair β t Y u W f := by
  rw [projection β t hc u H cw cf]
  have he : redraw β t Y H u W = W := funext fun V ↦
    mean_on_fiber β t hc (fasten H u V) W (W V) (hw V)
  rw [he]

def trial (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) :=
  checkWall β t Y u (T a) (WilsonFresh4D.sampled T a k ρ i)

def prefixWeight (f : ℕ → Ω → ℝ) (i : ℕ) (V : Ω) :=
  ∏ d ∈ Finset.range i, f d V

def stopped (f : ℕ → Ω → ℝ) (i : ℕ) (V : Ω) :=
  1 - prefixWeight f i V * (1 - f i V)

omit [NeZero M] in
theorem prefix_ct {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (i : ℕ) :
    Continuous (prefixWeight f i) :=
  continuous_finsetProd _ fun d _ ↦ cf d

omit [NeZero M] in
theorem stopped_ct {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (i : ℕ) :
    Continuous (stopped f i) :=
  continuous_const.sub ((prefix_ct cf i).mul (continuous_const.sub (cf i)))

theorem read_prefix (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) (V U : Ω) :
    let f := trial β t Y u T a k ρ
    let H := record T a k B ρ i
    prefixWeight f i (fill (fasten H u V) U) = prefixWeight f i V := by
  intro f H
  have ha : T a ⊆ H := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hh : WilsonFresh4D.sampled T a k ρ d ⊆ H := fun _ h ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨d,hd,h⟩)
  simp only [f,trial,checkWall,signal_fixed β t Y u ha u V U,signal_fixed β t Y u hh u V U]

def innovation (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (H : ℕ → Finset L) (f : ℕ → Ω → ℝ) (i : ℕ) (V : Ω) :=
  prefixWeight f i V * (f i V - redraw β t Y (H i) u (f i) V)

def known (u : L → Option G) (H : Finset L) (g : Ω → ℝ) :=
  ∀ V U, g (fill (fasten H u V) U) = g V

def reveals (u : L → Option G) (H : ℕ → Finset L) (f : ℕ → Ω → ℝ) :=
  (∀ i j, i ≤ j → H i ⊆ H j) ∧ ∀ i j, i < j → known u (H j) (f i)

theorem actual_records (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    reveals u (record T a k B ρ) (trial β t Y u T a k ρ) := by
  refine ⟨fun _ _ h ↦ record_mono _ _ _ _ _ h,?_⟩
  intro i j hij V U
  let H := record T a k B ρ j
  have ha : T a ⊆ H := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hh : WilsonFresh4D.sampled T a k ρ i ⊆ H := fun _ h ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hij,h⟩)
  change trial β t Y u T a k ρ i (fill (fasten H u V) U) = _
  simp only [trial,checkWall,signal_fixed β t Y u ha u V U,signal_fixed β t Y u hh u V U]

omit [NeZero M] in
theorem prefix_known {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) {i j : ℕ} (hi : i ≤ j) : known u (H j) (prefixWeight f i) :=
  fun V U ↦ Finset.prod_congr rfl fun d hd ↦ h.2 d j
    (lt_of_lt_of_le (Finset.mem_range.mp hd) hi) V U

theorem innovation_ct (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (H : ℕ → Finset L) {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (i : ℕ) :
    Continuous (innovation β t Y u H f i) :=
  (prefix_ct cf i).mul ((cf i).sub (redraw_cont β t hc (cf i) (H i) u))

theorem innovation_known (β t : ℝ) (Y : Ω → ℝ) {u : L → Option G}
    {H : ℕ → Finset L} {f : ℕ → Ω → ℝ} (h : reveals u H f) {i j : ℕ} (hi : i < j) :
    known u (H j) (innovation β t Y u H f i) := by
  intro V U
  simp only [innovation,prefix_known h hi.le V U,h.2 i j hi V U,
    earlier_read β t Y u (h.1 i j hi.le)]

theorem orthogonal (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (i : ℕ)
    {g : Ω → ℝ} (cg : Continuous g) (hg : known u (H i) g) :
    pairing β t Y u g (innovation β t Y u H f i) = 0 := by
  let A := prefixWeight f i
  let D := fun V ↦ g V * A V
  have cd : Continuous D := cg.mul (prefix_ct cf i)
  have hd : known u (H i) D := fun V U ↦ by
    simp only [D,A,hg V U,prefix_known h (le_refl i) V U]
  have eq := sub_right β t hc u (cf i) (redraw_cont β t hc (cf i) (H i) u) cd
  rw [pull β t hc u _ cd (cf i) hd, sub_self] at eq
  unfold pairing at *
  simpa only [D,A,mul_assoc,innovation] using eq

theorem projected_step (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (cw : Continuous W) (i : ℕ) :
    let r := fun j ↦ redraw β t Y (H j) u W
    let Z := innovation β t Y u H f i
    pairing β t Y u Z W = pairing β t Y u Z (fun V ↦ r (i+1) V - r i V) := by
  intro r Z
  have cz : Continuous Z := innovation_ct β t hc u H cf i
  have cr (i) : Continuous (r i) := redraw_cont β t hc cw _ _
  rw [sub_right β t hc u (cr _) (cr _) cz]
  unfold r
  rw [pull β t hc u _ cz cw (innovation_known β t Y h (Nat.lt_succ_self i)),
    WilsonWallNeighborhood4D.flip β t Y u Z (redraw β t Y (H i) u W),
    orthogonal β t hc h cf i (cr i) (fixed_read β t Y u (H i) W),sub_zero]

omit [NeZero M] in
theorem prefix_bounds {f : ℕ → Ω → ℝ} (hf : ∀ i V, f i V ∈ I₁) (i : ℕ) (V : Ω) :
    prefixWeight f i V ∈ I₁ :=
  ⟨Finset.prod_nonneg fun d _ ↦ (hf d V).1, Finset.prod_le_one₀
    (fun d _ ↦ (hf d V).1) (fun d _ ↦ (hf d V).2)⟩

theorem step_energy (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁) (i : ℕ) :
    let Z := innovation β t Y u H f i
    pairing β t Y u Z Z ≤
      average β t Y u (prefixWeight f i) - average β t Y u (prefixWeight f (i+1)) := by
  intro Z
  let A := prefixWeight f i
  let r := redraw β t Y (H i) u (f i)
  let g := fun V ↦ A V * (r V - 1)
  have ca : Continuous A := prefix_ct cf _
  have cg : Continuous g := ca.mul ((redraw_cont β t hc (cf i) _ _).sub continuous_const)
  have cz : Continuous Z := innovation_ct β t hc u H cf i
  have hg : known u (H i) g := fun V U ↦ by
    simp only [g,A,r,prefix_known h (le_refl i) V U,fixed_read]
  have hz : pairing β t Y u g Z = 0 := orthogonal β t hc h cf i cg hg
  have hs (V) : 1 * (Z V * Z V) + 2 * (g V * Z V) ≤ A V - prefixWeight f (i+1) V := by
    have hx := prefix_bounds hf i V
    have hn := hf i V
    have ha : A V * (1 - f i V) ∈ I₁ := ⟨mul_nonneg hx.1 (sub_nonneg.mpr hn.2),
      (mul_le_of_le_one_right hx.1 (sub_le_self _ hn.1)).trans hx.2⟩
    have he : Z V = A V * (f i V - r V) := rfl
    have hb : prefixWeight f (i+1) V = A V * f i V := Finset.prod_range_succ _ _
    rw [he,hb]
    unfold g
    linarith only [mul_nonneg ha.1 (sub_nonneg.mpr ha.2),sq_nonneg (A V * (r V - 1))]
  have ht := ordered_mean β t hc u
    (f := fun V ↦ 1 * (Z V * Z V) + 2 * (g V * Z V))
    (g := fun V ↦ A V - prefixWeight f (i+1) V)
    ((continuous_const.mul (cz.mul cz)).add (continuous_const.mul (cg.mul cz)))
    (ca.sub (prefix_ct cf _)) hs
  erw [mean_linear β t hc u (cz.mul cz) (cg.mul cz),avg_sub β t hc u ca (prefix_ct cf _)] at ht
  unfold pairing at hz ⊢
  erw [hz,mul_zero,add_zero,one_mul] at ht
  exact ht

theorem add_pair (β t : ℝ) {Y f g w : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (cf : Continuous f) (cg : Continuous g) (cw : Continuous w) :
    pairing β t Y u (fun V ↦ f V + g V) w =
      pairing β t Y u f w + pairing β t Y u g w := by
  unfold pairing
  simp only [add_mul]
  exact expectation_add β t hc u (cf.mul cw) (cg.mul cw)

def runSum (f : ℕ → Ω → ℝ) (k : ℕ) (V : Ω) := ∑ i ∈ Finset.range k, f i V

omit [NeZero M] in
theorem run_ct {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (k : ℕ) :
    Continuous (runSum f k) := continuous_finsetSum _ fun i _ ↦ cf i

theorem run_pair (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (cw : Continuous W) (k : ℕ) :
    pairing β t Y u (runSum f k) W =
      ∑ i ∈ Finset.range k, pairing β t Y u (f i) W := by
  induction k with
  | zero =>
    simp only [runSum,Finset.range_zero,Finset.sum_empty,pairing,zero_mul]
    exact mean_on_fiber β t hc u _ _ (fun _ ↦ rfl)
  | succ k ih =>
    have he : runSum f (k+1) = fun V ↦ runSum f k V + f k V :=
      funext fun _ ↦ Finset.sum_range_succ _ _
    rw [he,add_pair β t hc u (run_ct cf k) (cf k) cw,ih,Finset.sum_range_succ]

theorem run_energy (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁) (k : ℕ) :
    let Z := innovation β t Y u H f
    let S := runSum Z k
    pairing β t Y u S S = (∑ i ∈ Finset.range k, pairing β t Y u (Z i) (Z i)) ∧
    pairing β t Y u S S ≤ 1 - average β t Y u (prefixWeight f k) := by
  let Z := innovation β t Y u H f
  have cz : ∀ i, Continuous (Z i) := innovation_ct β t hc u H cf
  induction k with
  | zero =>
    have hz : pairing β t Y u (runSum Z 0) (runSum Z 0) = 0 := by
      rw [run_pair β t hc u cz (run_ct cz _)]
      simp
    have hp : average β t Y u (prefixWeight f 0) = 1 :=
      mean_on_fiber β t hc u _ _ (fun _ ↦ by simp [prefixWeight])
    change pairing β t Y u (runSum Z 0) (runSum Z 0) = _ ∧
      pairing β t Y u (runSum Z 0) (runSum Z 0) ≤ _
    simp [hz,hp]
  | succ k ih =>
    let S := runSum Z k
    have cs : Continuous S := run_ct cz k
    have he : runSum Z (k+1) = fun V ↦ S V + Z k V :=
      funext fun _ ↦ Finset.sum_range_succ _ _
    have hn : known u (H k) S := fun U V ↦
      Finset.sum_congr rfl fun i hi ↦ innovation_known β t Y h (Finset.mem_range.mp hi) U V
    have ho : pairing β t Y u S (Z k) = 0 := orthogonal β t hc h cf k cs hn
    have hs : pairing β t Y u (runSum Z (k+1)) (runSum Z (k+1)) =
        pairing β t Y u S S + pairing β t Y u (Z k) (Z k) := by
      erw [he,add_pair β t hc u cs (cz k) (cs.add (cz k)),
        WilsonWallNeighborhood4D.flip β t Y u S, WilsonWallNeighborhood4D.flip β t Y u (Z k),
        add_pair β t hc u cs (cz k) cs,add_pair β t hc u cs (cz k) (cz k),
        WilsonWallNeighborhood4D.flip β t Y u (Z k) S,ho,add_zero,zero_add]
    change pairing β t Y u (runSum Z (k+1)) (runSum Z (k+1)) = _ ∧
      pairing β t Y u (runSum Z (k+1)) (runSum Z (k+1)) ≤ _
    rw [hs,Finset.sum_range_succ]
    refine ⟨congrArg (· + pairing β t Y u (Z k) (Z k)) ih.1,?_⟩
    exact (add_le_add ih.2 (step_energy β t hc h cf hf k)).trans_eq (by ring)

def dispersion (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (W : Ω → ℝ) :=
  let g := fun V ↦ W V - average β t Y u W
  pairing β t Y u g g

/-- Young's inequality with a single final weight and the exact
sum of innovation energies. The scalar parameter is free. -/
theorem amortize (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁)
    (cw : Continuous W) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    let Z := innovation β t Y u H f
    let r := fun j ↦ redraw β t Y (H j) u W
    let d := ∑ i ∈ Finset.range k, pairing β t Y u (Z i) W
    let I := ∑ i ∈ Finset.range k, pairing β t Y u (Z i) (Z i)
    d = (∑ i ∈ Finset.range k, pairing β t Y u (Z i) (fun V ↦ r (i+1) V - r i V)) ∧
    |d| ≤ δ * I + dispersion β t Y u W / (4*δ) ∧
    I ≤ 1 - average β t Y u (prefixWeight f k) := by
  intro Z r d I
  have cz : ∀ i, Continuous (Z i) := innovation_ct β t hc u H cf
  let S := runSum Z k
  let g := fun V ↦ W V - average β t Y u W
  have cs : Continuous S := run_ct cz k
  have cg : Continuous g := cw.sub continuous_const
  have he : pairing β t Y u S S = I := (run_energy β t hc h cf hf k).1
  refine ⟨Finset.sum_congr rfl fun i _ ↦ projected_step β t hc h cf cw i,?_,
    he.symm.trans_le (run_energy β t hc h cf hf k).2⟩
  have hx : pairing β t Y u S g = d := by
    unfold g S
    rw [sub_right β t hc u cw continuous_const cs,run_pair β t hc u cz cw,
      run_pair β t hc u cz continuous_const]
    have hz (i : ℕ) : pairing β t Y u (Z i) (fun _ ↦ average β t Y u W) = 0 :=
      (WilsonWallNeighborhood4D.flip β t Y u _ _).trans
        (orthogonal β t hc h cf i continuous_const fun _ _ ↦ rfl)
    simp only [hz,Finset.sum_const_zero,sub_zero,d]
  have hy (a : ℝ) : 2*a*d - a^2*I ≤ dispersion β t Y u W :=
    by rw [← he,← hx]; exact square_minorant β t hc u cs cg a
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  rcases le_total 0 d with hp|hp
  · rw [abs_of_nonneg hp]
    linarith only [hy (2*δ)]
  rw [abs_of_nonpos hp]
  linarith only [hy (-2*δ)]

theorem stop_cov (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (cw : Continuous W) (k : ℕ) :
    (∑ i ∈ Finset.range k, centeredPair β t Y u W (stopped f i)) =
      centeredPair β t Y u W (prefixWeight f k) := by
  have h (i) : centeredPair β t Y u W (stopped f i) =
      centeredPair β t Y u W (prefixWeight f (i+1)) -
      centeredPair β t Y u W (prefixWeight f i) := by
    have he : stopped f i = fun V ↦ 1 + (prefixWeight f (i+1) V - prefixWeight f i V) := by
      funext V
      simp only [stopped,prefixWeight,Finset.prod_range_succ]
      ring
    have ca := prefix_ct cf i
    have cb := prefix_ct cf (i+1)
    have h₁ := mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)
    have h₂ : pairing β t Y u (fun _ ↦ 1) W = average β t Y u W := by
      simp only [pairing,one_mul]
    unfold centeredPair
    erw [he,WilsonWallNeighborhood4D.flip β t Y u W,add_pair β t hc u continuous_const
      (cb.sub ca) cw,h₂,WilsonWallNeighborhood4D.flip β t Y u _ W,
      sub_right β t hc u cb ca cw,expectation_add β t hc u continuous_const (cb.sub ca),
      h₁,avg_sub β t hc u cb ca]
    ring
  simp_rw [h]
  rw [Finset.sum_range_sub (fun i ↦ centeredPair β t Y u W (prefixWeight f i)) k]
  have he : prefixWeight f 0 = fun _ ↦ 1 := by funext V; simp [prefixWeight]
  have hz : centeredPair β t Y u W (prefixWeight f 0) = 0 := by
    rw [he,centeredPair,mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)]
    simp only [pairing,mul_one,sub_self]
  rw [hz,sub_zero]

/-- The projected covariance differs by one innovation, with the same
final W on every record. This also works when W reads future walls. -/
theorem stop_projection (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (cw : Continuous W) (i : ℕ) :
    centeredPair β t Y u (redraw β t Y (H i) u W) (stopped f i) =
      centeredPair β t Y u W (stopped f i) -
        pairing β t Y u (innovation β t Y u H f i) W := by
  let A := prefixWeight f i
  let r := redraw β t Y (H i) u (f i)
  let g := fun V ↦ 1 - A V * (1 - r V)
  have cg : Continuous g := continuous_const.sub ((prefix_ct cf i).mul
    (continuous_const.sub (redraw_cont β t hc (cf i) _ _)))
  have hg : known u (H i) g := fun V U ↦ by
    simp only [g,A,r,prefix_known h (le_refl i) V U,fixed_read]
  have he : stopped f i = fun V ↦ g V + innovation β t Y u H f i V := by
    funext V
    unfold g A r stopped innovation
    ring
  have cz := innovation_ct β t hc u H cf i
  have cr := redraw_cont β t hc cw (H i) u
  have hz := orthogonal β t hc h cf i cr (fixed_read β t Y u (H i) W)
  unfold centeredPair
  rw [move_through β t hc cw u _,WilsonWallNeighborhood4D.flip β t Y u W,
    WilsonWallNeighborhood4D.flip β t Y u _ (stopped f i),he,
    add_pair β t hc u cg cz cw,add_pair β t hc u cg cz cr,
    pull β t hc u _ cg cw hg, WilsonWallNeighborhood4D.flip β t Y u _ (redraw β t Y (H i) u W),hz]
  ring

theorem stop_total (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (cw : Continuous W) (k : ℕ)
    (hs : ∀ V, W V ≠ 0 → ∀ i < k, f i V = 1) :
    (∑ i ∈ Finset.range k, centeredPair β t Y u (redraw β t Y (H i) u W) (stopped f i)) =
      average β t Y u W * (1 - average β t Y u (prefixWeight f k)) -
        ∑ i ∈ Finset.range k, pairing β t Y u (innovation β t Y u H f i) W := by
  have he : pairing β t Y u W (prefixWeight f k) = average β t Y u W := by
    apply congrArg (average β t Y u)
    funext V
    by_cases hw : W V = 0
    · simp [hw]
    have ep : prefixWeight f k V = 1 :=
      Finset.prod_eq_one fun i hi ↦ hs V hw i (Finset.mem_range.mp hi)
    rw [ep,mul_one]
  simp_rw [stop_projection β t hc h cf cw]
  rw [Finset.sum_sub_distrib,stop_cov β t hc u cf cw k,centeredPair,he]
  ring

/-- This is the other martingale. Its statistic is the one in the
exponential tilt, unchanged at every record of this block. -/
theorem tilt_energy (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (H : ℕ → Finset L) (hm : ∀ i, H i ⊆ H (i + 1)) (k : ℕ) :
    let M₀ := fun i ↦ wallSignal β t Y u (H i)
    let I := ∑ i ∈ Finset.range k, average β t Y u (fun V ↦ (M₀ (i+1) V - M₀ i V)^2)
    I = wallEnergy β t Y u (H k) - wallEnergy β t Y u (H 0) ∧ I ≤ remaining β t Y u := by
  intro M₀ I
  have c (i) : Continuous (M₀ i) := wallSignal_cont β t hc u _
  have g (i j : ℕ) (h : H i ⊆ H j) :
      pairing β t Y u (M₀ i) (M₀ j) = covPath β Y u Set.univ (M₀ i) t :=
    (wall_test β t hc (c i) u (H j) (signal_fixed β t Y u h u)).symm
  have h (i : ℕ) : average β t Y u (fun V ↦ (M₀ (i+1) V - M₀ i V)^2) =
      wallEnergy β t Y u (H (i+1)) - wallEnergy β t Y u (H i) := by
    have he : pairing β t Y u (M₀ i) (M₀ (i+1)) = wallEnergy β t Y u (H i) := by
      rw [g i _ (hm i),← g i i (Finset.Subset.refl _)]
      simp only [M₀,pairing,wallEnergy,sq]
    rw [cross_square β t hc u (c _) (c _)]
    change wallEnergy β t Y u (H (i+1)) + wallEnergy β t Y u (H i) -
      2 * pairing β t Y u (M₀ i) (M₀ (i+1)) = _
    rw [he]
    ring
  have hi : I = wallEnergy β t Y u (H k) - wallEnergy β t Y u (H 0) := by
    unfold I
    simp_rw [h]
    exact Finset.sum_range_sub (fun i ↦ wallEnergy β t Y u (H i)) k
  exact ⟨hi,hi.trans_le ((sub_le_self _ (wall_nonneg β t hc u _)).trans (terminal_le β t hc u _))⟩

theorem tilt_window (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {C : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ C) :
    (∫ t in a..b, remaining β t Y u) = average β b Y u Y - average β a Y u Y ∧
      (∫ t in a..b, remaining β t Y u) ≤ C := by
  have hi := (remaining_cont β hc u).intervalIntegrable (μ := volume)
  exact ⟨intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ mean_deriv β u hc t) (hi a b),
    (intervalIntegral.integral_mono_interval ha hab hb
      (.of_forall fun t ↦ remaining_nonneg β t hc u) (hi 0 1)).trans (held_pressure β hc u ho)⟩

/-- After pinning, the full mixed tilt differs on its fiber by a
constant. Only the two endpoint means shift, by the same amount. -/
theorem both_windows (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1) :
    let Y := source β R c b σ x
    let Δ := fun Z u ↦ average β w Z u Z - average β a Z u Z
    ((∫ t in a..w, remaining β t Y blank) = Δ Y blank ∧ Δ Y blank ≤ countPrice R c b σ) ∧
    ∀ i, ∀ u v : L → Option G, throughRadius (x i) (4 * R / 5) u →
      throughRadius (x i) (4 * R / 5) v →
      let X := mixed β Y u v
      let Z := origin β R c (b i) (σ i) (x i) u v
      (∫ t in a..w, remaining β t X u) = Δ X u ∧ Δ X u = Δ Z u ∧ Δ X u ≤ scalePrice β R c := by
  intro Y Δ
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have h := tilt_window β hy blank ha haw hw (oscillation β hm c b σ x)
  refine ⟨⟨h.1,h.1.symm.trans_le h.2⟩,?_⟩
  intro i u v hu hv X Z
  have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  obtain ⟨_,s⟩ := selected β (by omega : 4 ≤ R) c b σ x sep i hu v
  have he : Δ X u = Δ Z u := by
    unfold Δ X Y Z
    rw [s.center β w hz,s.center β a hz,add_sub_add_right_eq_sub]
  have h₀ := tilt_window β hz u ha haw hw (one_range β hr hm c (b i) (σ i) (x i) hu hv)
  exact ⟨intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ mean_deriv β u (mixed_cont β hy u v) t)
    ((remaining_cont β (mixed_cont β hy u v) u).intervalIntegrable a w),
    he,he.trans_le (h₀.1.symm.trans_le h₀.2)⟩

def bill (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :=
  let f := trial β t Y u T a k ρ
  let Z := innovation β t Y u (record T a k B ρ) f
  ∑ i ∈ Finset.range k, pairing β t Y u (Z i) (Z i)

theorem trial_ct (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) :
    Continuous (trial β t Y u T a k ρ i) :=
  accept_ct (wallSignal_cont β t hc u _) (wallSignal_cont β t hc u _)

theorem bill_bounds (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    bill β t Y u T a k B ρ ∈ I₁ := by
  let f := trial β t Y u T a k ρ
  have cf := trial_ct β t hc u T a k ρ
  have hf (i V) : f i V ∈ I₁ := accept_bounds _ _
  have h := run_energy β t hc (actual_records β t Y u T a k B ρ) cf hf k
  have nn {F : Ω → ℝ} (cF : Continuous F) (hn : ∀ V, 0 ≤ F V) :
      0 ≤ average β t Y u F := by
    have e := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const cF hn
    rwa [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl)] at e
  let S := runSum (innovation β t Y u (record T a k B ρ) f) k
  have cs : Continuous S := run_ct (innovation_ct β t hc u _ cf) _
  exact ⟨(nn (cs.mul cs) fun V ↦ mul_self_nonneg _).trans_eq h.1,
    h.1.symm.trans_le (h.2.trans (sub_le_self _
      (nn (prefix_ct cf k) fun V ↦ (prefix_bounds hf k V).1)))⟩

theorem bill_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    IntervalIntegrable (fun t ↦ bill β t Y u T a k B ρ) volume 0 1 := by
  let f := fun t ↦ trial β t Y u T a k ρ
  let H := record T a k B ρ
  let Z := fun t ↦ innovation β t Y u H (f t)
  have cf (i) : regular (fun t ↦ f t i) :=
    accept_ct (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
      (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
  have cz (i) : regular (fun t ↦ Z t i) := by
    have h := regular_read β hc u (H i) (cf i)
    unfold regular at *
    exact (continuous_finsetProd (Finset.range i) fun j _ ↦ cf j).mul ((cf i).sub h)
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun s : I₁ ↦ ∑ i ∈ Finset.range k, pairing β s Y u (Z s i) (Z s i))
  apply continuous_finsetSum
  intro i _
  unfold regular at cz
  exact fixed_parameter β hc (t := fun s : I₁ ↦ (s:ℝ)) continuous_subtype_val u
    (f := fun t V ↦ Z t i V * Z t i V) ((cz i).mul (cz i))

def billSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w : ℝ) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ bill β s Y u T a k B ρ) t

theorem bill_slice (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    {w : ℝ} (hw : w ∈ I₁) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    billSlice β Y u T S w a k B ρ ∈ Set.Icc (0:ℝ) w := by
  unfold billSlice
  refine ⟨intervalIntegral.integral_nonneg hw.1 fun t _ ↦
    Set.indicator_nonneg (fun s _ ↦ (bill_bounds β s hc u T a k B ρ).1) t,?_⟩
  have hi := restrict_time le_rfl hw.1 hw.2 (masked hs (bill_time β hc u T a k B ρ))
  refine (intervalIntegral.integral_mono_on hw.1 hi
    (intervalIntegrable_const (c := (1:ℝ))) ?_).trans_eq (by simp)
  intro t _
  by_cases h : t ∈ S
  · rw [Set.indicator_of_mem h]
    exact (bill_bounds β t hc u T a k B ρ).2
  rw [Set.indicator_of_notMem h]
  norm_num

def billTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ billSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (i*D+j*k) k (B i j) (ρ i j)) (rounds R)

theorem one_bill (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q : ℝ} (R D J : ℕ) (ha : cutoff β q R ∈ I₁)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :
    billTotal β q R Y u T D J B ρ ∈ Set.Icc (0:ℝ) (4 + cutoff β q R) := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let F := fun i j ↦ billSlice β Y u T S (w i) (i*D+j*k) k (B i j) (ρ i j)
  have hs := persistent_measurable β hc u T (4*D) J R
  have hb (i : ℕ) : blocks (F i) (rounds R) ∈ Set.Icc (0:ℝ) (w i) := by
    have hw : w i ∈ I₁ := by unfold w; split <;> first | assumption | exact ⟨zero_le_one,le_rfl⟩
    have h := sum_cost (f := F i) (g := fun _ ↦ 0) hw.1 (rounds R) (fun j _ ↦ by
      rw [sub_zero]
      exact bill_slice β hc u T hs hw _ _ _ _)
    simpa only [blocks,mul_zero,Finset.sum_const_zero,sub_zero] using h
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hb i).1,?_⟩
  exact (Finset.sum_le_sum (s := Finset.range 5) fun i _ ↦ (hb i).2).trans_eq
    (by norm_num [w,Finset.sum_range_succ])

theorem zero_bill (β q : ℝ) (R : ℕ) (u : L → Option G) (T : ℕ → Finset L) (D J : ℕ)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :
    billTotal β q R (fun _ ↦ 0) u T D J B ρ = 0 := by
  let Y : Ω → ℝ := fun _ ↦ 0
  have hc : Continuous Y := continuous_const
  have hm (t) (v : L → Option G) : average β t Y v Y = 0 :=
    mean_on_fiber β t hc v Y 0 (fun _ ↦ rfl)
  have h₀ (t A V) : wallSignal β t Y u A V = 0 := by
    change average β t Y _ (fun U ↦ Y U - average β t Y u Y) = _
    rw [hm]
    simp only [sub_zero,hm]
  have he (t a k B ρ) : bill β t Y u T a k B ρ = 0 := by
    let f := trial β t Y u T a k ρ
    have hf (i) : f i = Y := by
      funext V
      change trial β t Y u T a k ρ i V = 0
      simp [trial,checkWall,h₀,accept]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : innovation β t Y u (record T a k B ρ) f i = Y := by
      funext V
      change prefixWeight f i V * (f i V - average β t Y _ (f i)) = 0
      rw [hf,hm]
      simp [Y]
    change pairing β t Y u (innovation β t Y u (record T a k B ρ) f i)
      (innovation β t Y u (record T a k B ρ) f i) = 0
    rw [hz]
    exact mean_on_fiber β t hc u _ 0 (fun _ ↦ by simp [Y])
  have hs (S w a k B ρ) : billSlice β Y u T S w a k B ρ = 0 := by
    unfold billSlice
    simp only [he]
    simp [Set.indicator]
  change billTotal β q R Y u T D J B ρ = 0
  simp [billTotal,blocks,hs]

/-- The prices here are for weighted innovations. The factor q^i is
already in the final field weight, as in biasTotal. No second such
factor is inserted. Each clock keeps its own persistent mask. -/
theorem both_bills (β : ℝ) {q : ℝ} (R D J : ℕ) (ha : cutoff β q R ∈ I₁)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (u v : Fin n → L → Option G)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ)
    (B' : Fin n → ℕ → ℕ → Finset L) (ρ' : Fin n → ℕ → ℕ → ℕ → ℕ) :
    let Y := source β R c b σ x
    let X := fun j ↦ mixed β Y (u j) (v j)
    let I := billTotal β q R Y blank (joined x R) D J B ρ
    let I' := ∑ j, billTotal β q R (X j) (u j) (rim (x j) R) D J (B' j) (ρ' j)
    0 ≤ I ∧ 0 ≤ I' ∧ I + I' ≤ 2 * (4 + cutoff β q R) * n ∧
      2 * (4 + cutoff β q R) * n ≤ 10 * n := by
  intro Y X I I'
  have hc : Continuous Y := source_cont _ _ _ _ _ _
  have h := one_bill β hc blank (joined x R) R D J ha B ρ
  have h' (j : Fin n) := one_bill β (mixed_cont β hc (u j) (v j)) (u j)
    (rim (x j) R) R D J ha (B' j) (ρ' j)
  have hn : I ≤ (4 + cutoff β q R) * n := by
    rcases Nat.eq_zero_or_pos n with he|hp
    · have hs : Y = fun _ ↦ 0 := by
        funext V
        have : IsEmpty (Fin n) := ⟨fun i ↦ by have := i.isLt; omega⟩
        simp [Y,source]
      unfold I
      rw [hs,zero_bill,he,Nat.cast_zero,mul_zero]
    exact h.2.trans (le_mul_of_one_le_right (by linarith only [ha.1])
      (by exact_mod_cast (show 1 ≤ n from hp)))
  have hn' : I' ≤ (4 + cutoff β q R) * n :=
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (h' i).2).trans_eq (by simp [mul_comm,mul_add])
  exact ⟨h.1,Finset.sum_nonneg fun j _ ↦ (h' j).1,by linarith only [hn,hn'],
    mul_le_mul_of_nonneg_right (by linarith only [ha.2]) (Nat.cast_nonneg _)⟩

def frozenMean (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) (V : Ω) :=
  let x := wallSignal β t Y u (T a) V
  let D := WilsonFresh4D.sampled T a k ρ i
  average β t Y u (fun U ↦ accept x (wallSignal β t Y u D U))

/-- Sum of the unconditional stopped means less the frozen numerical
anchor means. The common anchor is drawn under the outer law. -/
def correction (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (ρ : ℕ → ℕ) (V : Ω) :=
  let f := trial β t Y u T a k ρ
  (∑ i ∈ Finset.range k, (1 - frozenMean β t Y u T a k ρ i V)) -
    (1 - average β t Y u (prefixWeight f k))

theorem correction_ct (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) :
    Continuous (correction β t Y u T a k ρ) := by
  have hh (i) : Continuous (frozenMean β t Y u T a k ρ i) :=
    fixed_parameter β hc (t := fun _ : Ω ↦ t) continuous_const u
      (f := fun V U ↦ accept (wallSignal β t Y u (T a) V)
        (wallSignal β t Y u (WilsonFresh4D.sampled T a k ρ i) U))
      (accept_ct ((wallSignal_cont β t hc u _).comp continuous_fst)
        ((wallSignal_cont β t hc u _).comp continuous_snd))
  exact (continuous_finsetSum (Finset.range k) fun i _ ↦
    continuous_const.sub (hh i)).sub continuous_const

theorem prefix_mean (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁) (k : ℕ) :
    average β t Y u (prefixWeight f k) ∈ I₁ := by
  have hn := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const (prefix_ct cf k)
    (fun V ↦ (prefix_bounds hf k V).1)
  have hp := ordered_mean β t hc u (g := fun _ ↦ 1) (prefix_ct cf k) continuous_const
    (fun V ↦ (prefix_bounds hf k V).2)
  rw [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl)] at hn
  rw [mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at hp
  exact ⟨hn,hp⟩

theorem bias_regular (β w p l : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    regular (fun t ↦ bias β t w p l Y u T R e a k B ρ) := by
  have ca := low_regular β w p l hc u T R e a k
  have cb := risk_regular β hc u T a k B ρ
  unfold regular at *
  have cc : Continuous (fun z : I₁ × Ω ↦ rest β z.1 w p l Y u T R e a k B ρ z.2) :=
    continuous_const.max (ca.sub ((continuous_const.mul ca).mul (cb.rexp.sub continuous_const)))
  exact continuous_const.max (cc.sub ((continuous_const.mul
    ((envelope_ct β hc u T a k).comp continuous_fst)).div_const _))

theorem survived (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l)
    {V : Ω} (h : bias β t w p l Y u T R e a k B ρ V ≠ 0) :
    ∀ i < k, trial β t Y u T a k ρ i V = 1 := by
  have hn := (wall_nonneg β t hc u _).trans (energy_envelope β t hc u T a (k := k) (Nat.zero_le k))
  have hz := ((lt_max_iff.mp (lt_of_le_of_ne (le_max_left _ _) (Ne.symm h))).resolve_left
    (lt_irrefl _))
  have hs := lt_of_le_of_lt (div_nonneg (mul_nonneg hp.1 hn) (by norm_num)) (sub_pos.mp hz)
  have hv := (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
  have hu := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (risk_nonneg β t hc u T a k B ρ V))))
    (sub_pos.mp hv)
  have hx := hu.trans_le (low_le β t Y u T R e a k hw hw' hp hl V)
  let F := pathAt β t Y u T a V
  have hh : 2 < common F k := sub_pos.mp
    ((lt_max_iff.mp (pos_of_mul_pos_right hx hp.1)).resolve_left (lt_irrefl _))
  have he : 2 < F 0 ^ 2 - 4 * excursion F k :=
    (lt_max_iff.mp hh).resolve_left (by norm_num)
  intro i _
  change accept (F 0) (F (min k (ρ i))) = 1
  exact accept_of_margin (by linarith only [he,excursion_ge F (min_le_left k (ρ i))])

theorem first_moment (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (cw : Continuous W)
    (hs : ∀ V, W V ≠ 0 → ∀ i < k, trial β t Y u T a k ρ i V = 1) :
    let f := trial β t Y u T a k ρ
    let H := record T a k B ρ
    (∑ i ∈ Finset.range k, pairing β t Y u (innovation β t Y u H f i) W) =
      pairing β t Y u (risk β t Y u T a k B ρ) W := by
  intro f H
  rw [← run_pair β t hc u (innovation_ct β t hc u H (trial_ct β t hc u T a k ρ)) cw]
  apply congrArg (average β t Y u)
  funext V
  by_cases hv : W V = 0
  · simp only [hv,mul_zero]
  refine congrArg (· * W V) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have he : prefixWeight f i V = 1 :=
    Finset.prod_eq_one fun j hj ↦ hs V hv j
      (lt_trans (Finset.mem_range.mp hj) (Finset.mem_range.mp hi))
  have hf : f i V = 1 := hs V hv i (Finset.mem_range.mp hi)
  unfold innovation
  change prefixWeight f i V * (f i V - redraw β t Y (H i) u (f i) V) = _
  rw [he,hf,one_mul]
  rfl

theorem correction_bounds (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {R : ℕ} (hr : 0 < R) (e a : ℕ) {k : ℕ} (hk : 130 ≤ k)
    (B : Finset L) (ρ : ℕ → ℕ) {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hp : p ∈ I₁) (hl : 0 ≤ l) {V : Ω} (h : 0 < bias β t w p l Y u T R e a k B ρ V) :
    correction β t Y u T a k ρ V ∈ Set.Icc ((k:ℝ) / 130) k := by
  have hc₀ := (bias_support β t hc u T hr e a hk B ρ hw hw' hp hl h).2.2.2.1
  have hm := prefix_mean β t hc u (trial_ct β t hc u T a k ρ)
    (fun _ _ ↦ accept_bounds _ _) k
  have hh (i : ℕ) : 1 - frozenMean β t Y u T a k ρ i V ∈ Set.Icc (1/65:ℝ) 1 := by
    let D := WilsonFresh4D.sampled T a k ρ i
    let H := record T a k B ρ i
    have ha : T a ⊆ H := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
    have ht := trial_bias β t hc u ha D V
      ((energy_envelope β t hc u T a (min_le_left k (ρ i))).trans_lt hc₀)
    rw [frozen β t Y u ha D V] at ht
    unfold advantage at ht
    dsimp only at ht
    rw [sub_add_sub_cancel] at ht
    refine ⟨ht.le,sub_le_self _ ?_⟩
    have hx := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const
      (g := fun U ↦ accept (wallSignal β t Y u (T a) V) (wallSignal β t Y u D U))
      (accept_ct continuous_const (wallSignal_cont β t hc u D))
      (fun _ ↦ (accept_bounds _ _).1)
    rw [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl)] at hx
    exact hx
  have h₁ := Finset.sum_le_sum (s := Finset.range k) fun i _ ↦ (hh i).1
  have h₂ := Finset.sum_le_sum (s := Finset.range k) fun i _ ↦ (hh i).2
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₁ h₂
  unfold correction
  dsimp only
  constructor
  · linarith only [h₁,hm.1,(show (130:ℝ) ≤ k by exact_mod_cast hk)]
  linarith only [h₂,hm.2]

def gain (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :=
  ∑ i ∈ Finset.range k, advantage β t Y u (T a)
    (WilsonFresh4D.sampled T a k ρ i) (record T a k B ρ i) V

theorem exact_gain (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (cw : Continuous W)
    (hs : ∀ V, W V ≠ 0 → ∀ i < k, trial β t Y u T a k ρ i V = 1) :
    let f := trial β t Y u T a k ρ
    let H := record T a k B ρ
    pairing β t Y u (gain β t Y u T a k B ρ) W =
      pairing β t Y u (correction β t Y u T a k ρ) W +
        ∑ i ∈ Finset.range k, centeredPair β t Y u (redraw β t Y (H i) u W) (stopped f i) := by
  intro f H
  let c := 1 - average β t Y u (prefixWeight f k)
  let C := correction β t Y u T a k ρ
  let L₀ := risk β t Y u T a k B ρ
  have cf := trial_ct β t hc u T a k ρ
  have ce : Continuous C := correction_ct β t hc u T a k ρ
  have cl : Continuous L₀ :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.sub (redraw_cont β t hc (cf i) (H i) u)
  have h : gain β t Y u T a k B ρ = fun V ↦ C V + (c - L₀ V) := by
    funext V
    unfold C correction L₀ risk
    dsimp only
    change _ = _ - c + (c - _)
    rw [sub_add_sub_cancel,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha : T a ⊆ H i := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
    rw [frozen β t Y u ha]
    unfold frozenMean advantage
    dsimp only
    ring
  erw [stop_total β t hc (actual_records β t Y u T a k B ρ) cf cw k hs,
    first_moment β t hc u T a k B ρ cw hs,h,add_pair β t hc u ce (continuous_const.sub cl) cw]
  have hx : pairing β t Y u (fun V ↦ c - L₀ V) W =
      average β t Y u W * c - pairing β t Y u L₀ W := by
    rw [WilsonWallNeighborhood4D.flip,sub_right β t hc u continuous_const cl cw,
      WilsonWallNeighborhood4D.flip β t Y u W L₀,
      WilsonWallNeighborhood4D.flip β t Y u W (fun _ ↦ c)]
    unfold pairing
    rw [expectation_scale β t hc u cw,mul_comm c]
  change pairing β t Y u C W + pairing β t Y u (fun V ↦ c - L₀ V) W = _
  exact congrArg (pairing β t Y u C W + ·) hx

omit [NeZero M] in
theorem regular_section {f : ℝ → Ω → ℝ} (hf : regular f) {t : ℝ} (ht : t ∈ I₁) :
    Continuous (f t) := by
  let s : I₁ := ⟨t,ht⟩
  have ce : Continuous (fun V : Ω ↦ (s,V)) := continuous_const.prodMk continuous_id'
  unfold regular at hf
  exact hf.comp ce

set_option maxHeartbeats 1100000 in
-- A common W for all trials. Only the chronological record grows.
/-- The accumulated projected covariance is at most the mass of
the final weight in absolute value. The frozen-anchor correction,
in contrast, has order k times that mass on the actual support. -/
theorem actual_cost (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {R : ℕ} (hr : 0 < R) (e a : ℕ) {k : ℕ} (hk : 130 ≤ k)
    (B : Finset L) (ρ : ℕ → ℕ) {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ Set.Icc 0 w) {δ : ℝ} (hd : 0 < δ) :
    let W := bias β t w p l Y u T R e a k B ρ
    let m := average β t Y u W
    let f := trial β t Y u T a k ρ
    let H := record T a k B ρ
    let Z := innovation β t Y u H f
    let r := fun j ↦ redraw β t Y (H j) u W
    let d := ∑ i ∈ Finset.range k, pairing β t Y u (Z i) W
    let C := ∑ i ∈ Finset.range k, centeredPair β t Y u (r i) (stopped f i)
    let D := pairing β t Y u (correction β t Y u T a k ρ) W
    d = (∑ i ∈ Finset.range k, pairing β t Y u (Z i) (fun V ↦ r (i+1) V - r i V)) ∧
    |d| ≤ δ * bill β t Y u T a k B ρ + dispersion β t Y u W / (4*δ) ∧
    d ∈ Set.Icc (0:ℝ) (4/5*m) ∧
    C = m * (1 - average β t Y u (prefixWeight f k)) - d ∧ |C| ≤ m ∧
    pairing β t Y u (gain β t Y u T a k B ρ) W = D + C ∧
    D ∈ Set.Icc ((k:ℝ)/130 * m) (k * m) := by
  intro W m f H Z r d C D
  have ht₀ : t ∈ I₁ := ⟨ht.1,ht.2.trans hw'⟩
  have cb := bias_regular β w p l hc u T R e a k B ρ
  have cw := regular_section cb ht₀
  change Continuous W at cw
  have hw₀ (V) : 0 ≤ W V := le_max_left _ _
  have hs (V) (h : W V ≠ 0) := survived β t hc u T R e a k B ρ hw hw' hp hl h
  have cf : ∀ i, Continuous (f i) := trial_ct β t hc u T a k ρ
  have hf (i V) : f i V ∈ I₁ := accept_bounds _ _
  have hy := actual_records β t Y u T a k B ρ
  have h₀ := amortize β t hc hy cf hf cw k hd
  have hc₀ : C = m * (1 - average β t Y u (prefixWeight f k)) - d :=
    stop_total β t hc hy cf cw k hs
  have bound (F : Ω → ℝ) (cF : Continuous F) (a b : ℝ)
      (hF : ∀ V, 0 < W V → F V ∈ Set.Icc a b) :
      pairing β t Y u F W ∈ Set.Icc (a*m) (b*m) := by
    have hh (V) : a * W V ≤ F V * W V ∧ F V * W V ≤ b * W V := by
      rcases (hw₀ V).eq_or_lt with hv|hv
      · simp [← hv]
      exact ⟨mul_le_mul_of_nonneg_right (hF V hv).1 hv.le,
        mul_le_mul_of_nonneg_right (hF V hv).2 hv.le⟩
    have h₁ := ordered_mean β t hc u (f := fun V ↦ a * W V)
      (continuous_const.mul cw) (cF.mul cw) (fun V ↦ (hh V).1)
    have h₂ := ordered_mean β t hc u (g := fun V ↦ b * W V)
      (cF.mul cw) (continuous_const.mul cw) (fun V ↦ (hh V).2)
    rw [expectation_scale β t hc u cw] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hrisk : Continuous (risk β t Y u T a k B ρ) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.sub (redraw_cont β t hc (cf i) (H i) u)
  have hd' : d ∈ Set.Icc (0:ℝ) (4/5*m) := by
    have he : d = pairing β t Y u (risk β t Y u T a k B ρ) W :=
      first_moment β t hc u T a k B ρ cw hs
    rw [he,← zero_mul m]
    apply bound _ hrisk
    intro V hv
    have h := (bias_support β t hc u T hr e a hk B ρ hw hw' hp hl hv).2.2.1
    refine ⟨risk_nonneg β t hc u T a k B ρ V, ?_⟩
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/5)]
  refine ⟨h₀.1,h₀.2.1,hd',hc₀,?_,exact_gain β t hc u T a k B ρ cw hs,
    bound _ (correction_ct β t hc u T a k ρ) _ _
      (fun V hv ↦ correction_bounds β t hc u T hr e a hk B ρ hw hw' hp hl hv)⟩
  have hn : 0 ≤ m := by linarith only [hd'.1,hd'.2]
  have hP := prefix_mean β t hc u cf hf k
  rw [hc₀,abs_le]
  constructor
  · linarith only [mul_nonneg hn (sub_nonneg.mpr hP.2),hd'.2,hn]
  linarith only [mul_nonneg hn hP.1,hd'.1]

/-- The second field is sampled from the conditional law on the
pre-trial record. The final weight is a function of the original field. -/
def twin (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (H : ℕ → Finset L) (f : ℕ → Ω → ℝ) (i : ℕ) (V : Ω) :=
  average β t Y (fasten (H i) u V) (fun U ↦ prefixWeight f i V * (f i V - f i U))

def twinSquare (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (H : ℕ → Finset L) (f : ℕ → Ω → ℝ) (i : ℕ) (V : Ω) :=
  average β t Y (fasten (H i) u V) (fun U ↦ (prefixWeight f i V * (f i V - f i U))^2)

theorem twin_mean (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (H : ℕ → Finset L) {f : ℕ → Ω → ℝ}
    (cf : ∀ i, Continuous (f i)) (i : ℕ) :
    twin β t Y u H f i = innovation β t Y u H f i := by
  funext V
  let v := fasten (H i) u V
  unfold twin
  erw [expectation_scale β t hc v (continuous_const.sub (cf i)),
    avg_sub β t hc v (f := fun _ ↦ f i V) continuous_const (cf i),
    mean_on_fiber β t hc v (fun _ ↦ f i V) (f i V) (fun _ ↦ rfl)]
  rfl

theorem centered_step (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (i : ℕ) (V : Ω) :
    redraw β t Y (H i) u (innovation β t Y u H f i) V = 0 := by
  let v := fasten (H i) u V
  let m := redraw β t Y (H i) u (f i) V
  have s : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
  have he : average β t Y v (innovation β t Y u H f i) =
      average β t Y v (fun U ↦ prefixWeight f i V * (f i U - m)) := by
    apply s.test
    intro U
    simp only [v,innovation,prefix_known h (le_refl i) V U,fixed_read,m]
  change average β t Y v _ = 0
  rw [he]
  erw [expectation_scale β t hc v ((cf i).sub continuous_const),
    avg_sub β t hc v (g := fun _ ↦ m) (cf i) continuous_const,
    mean_on_fiber β t hc v (fun _ ↦ m) m (fun _ ↦ rfl)]
  change _ * (m - m) = 0
  rw [sub_self,mul_zero]

theorem twin_energy (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (i : ℕ) :
    let Z := innovation β t Y u H f i
    average β t Y u (twinSquare β t Y u H f i) = 2 * pairing β t Y u Z Z := by
  intro Z
  have cz : Continuous Z := innovation_ct β t hc u H cf i
  let E := fun V ↦ Z V ^ 2
  have ce : Continuous E := cz.pow 2
  have eq : twinSquare β t Y u H f i =
      fun V ↦ E V + redraw β t Y (H i) u E V := by
    funext V
    let v := fasten (H i) u V
    have s : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    have he : twinSquare β t Y u H f i V =
        average β t Y v (fun U ↦ (Z V - Z U)^2) := by
      unfold twinSquare
      apply s.test
      intro U
      simp only [v,Z,innovation,prefix_known h (le_refl i) V U,fixed_read]
      ring
    rw [he,cross_square β t hc v (f := fun _ ↦ Z V) continuous_const cz,
      mean_on_fiber β t hc v (fun _ ↦ Z V ^ 2) (Z V ^ 2) (fun _ ↦ rfl)]
    have hz : average β t Y v Z = 0 := centered_step β t hc h cf i V
    have ht : average β t Y v (fun U ↦ Z U * Z V) = 0 := by
      simp_rw [mul_comm _ (Z V)]
      rw [expectation_scale β t hc v cz,hz,mul_zero]
    rw [ht,mul_zero,sub_zero]
    rfl
  rw [eq,expectation_add β t hc u ce (redraw_cont β t hc ce _ _),
    move_through β t hc ce,two_mul]
  simp only [E,sq,pairing]

/-- The conditional copy and a globally sampled second field differ
by exactly the signed change of acceptance. They agree on the
numerical anchor. -/
theorem twin_baseline (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (a k : ℕ) (B : Finset L)
    (ρ : ℕ → ℕ) (i : ℕ) (V : Ω) :
    let f := trial β t Y u T a k ρ
    let H := record T a k B ρ
    let D := WilsonFresh4D.sampled T a k ρ i
    prefixWeight f i V * (f i V - frozenMean β t Y u T a k ρ i V) =
      twin β t Y u H f i V + prefixWeight f i V * advantage β t Y u (T a) D (H i) V := by
  intro f H D
  have ha : T a ⊆ H i := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have he := frozen β t Y u ha D V
  unfold WilsonFresh4D.chance at he
  have ht := sub_right_inj.mp he
  rw [twin_mean β t hc u H (trial_ct β t hc u T a k ρ)]
  unfold innovation
  change redraw β t Y (H i) u (f i) V = _ at ht
  rw [ht]
  unfold advantage frozenMean D
  dsimp only
  ring

theorem twin_amortized (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {H : ℕ → Finset L} {f : ℕ → Ω → ℝ}
    (h : reveals u H f) (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁)
    (cw : Continuous W) (k : ℕ) :
    let Z := innovation β t Y u H f
    let d := ∑ i ∈ Finset.range k, pairing β t Y u (twin β t Y u H f i) W
    let Q := ∑ i ∈ Finset.range k, average β t Y u (twinSquare β t Y u H f i)
    Q = 2 * (∑ i ∈ Finset.range k, pairing β t Y u (Z i) (Z i)) ∧ Q ≤ 2 ∧
    d^2 ≤ dispersion β t Y u W := by
  intro Z d Q
  have he : Q = 2 * (∑ i ∈ Finset.range k, pairing β t Y u (Z i) (Z i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ twin_energy β t hc h cf i
  have hs := run_energy β t hc h cf hf k
  have hh : pairing β t Y u (runSum Z k) (runSum Z k) ≤ 1 :=
    hs.2.trans (sub_le_self _ (prefix_mean β t hc u cf hf k).1)
  refine ⟨he,?_,?_⟩
  · rw [he]
    exact (mul_le_mul_of_nonneg_left (hs.1.symm.trans_le hh)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)
  have cz : ∀ i, Continuous (Z i) := innovation_ct β t hc u H cf
  let S := runSum Z k
  let g := fun V ↦ W V - average β t Y u W
  have cs : Continuous S := run_ct cz k
  have cg : Continuous g := cw.sub continuous_const
  have hx : pairing β t Y u S g = d := by
    unfold g S d
    rw [sub_right β t hc u cw continuous_const cs,run_pair β t hc u cz cw,
      run_pair β t hc u cz continuous_const]
    have hz (i : ℕ) : pairing β t Y u (Z i) (fun _ ↦ average β t Y u W) = 0 :=
      (WilsonWallNeighborhood4D.flip β t Y u _ _).trans
        (orthogonal β t hc h cf i continuous_const fun _ _ ↦ rfl)
    simp only [hz,Finset.sum_const_zero,sub_zero,twin_mean β t hc u H cf,Z]
  have hy := square_minorant β t hc u cs cg d
  rw [hx] at hy
  change pairing β t Y u S S ≤ 1 at hh
  change _ ≤ pairing β t Y u g g
  linarith only [hy,mul_le_of_le_one_right (sq_nonneg d) hh]

theorem correction_regular (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) :
    regular (fun t ↦ correction β t Y u T a k ρ) := by
  have hp (i) : regular (fun t ↦ trial β t Y u T a k ρ i) :=
    accept_ct (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
      (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
  have he : Continuous (fun s : I₁ ↦ average β s Y u
      (prefixWeight (trial β s Y u T a k ρ) k)) :=
    fixed_parameter β hc (t := fun s : I₁ ↦ (s:ℝ)) continuous_subtype_val u
      (f := fun t ↦ prefixWeight (trial β t Y u T a k ρ) k)
      (continuous_finsetProd (Finset.range k) fun i _ ↦ hp i)
  have hf (i) : regular (fun t ↦ frozenMean β t Y u T a k ρ i) := by
    let D := WilsonFresh4D.sampled T a k ρ i
    exact fixed_parameter β hc (t := fun s : I₁ × Ω ↦ (s.1:ℝ))
      (continuous_subtype_val.comp continuous_fst) u
      (f := fun z U ↦ accept (wallSignal β z.1 Y u (T a) z.2)
        (wallSignal β z.1 Y u D U))
      (accept_ct (signal_ct β hc u _ (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)) (continuous_snd.comp continuous_fst))
        (signal_ct β hc u _ (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst)) continuous_snd))
  unfold regular at *
  exact (continuous_finsetSum (Finset.range k) fun i _ ↦
    continuous_const.sub (hf i)).sub (continuous_const.sub (he.comp continuous_fst))

def weightedSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p l : ℝ) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    (g : ℝ → Ω → ℝ) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ pairing β s Y u (g s)
    (bias β s w p l Y u T R e a k B ρ)) t

set_option maxHeartbeats 900000 in
-- Keep each restricted masked integral on the same time set.
theorem weighted_slice (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    {w : ℝ} (hw : w ∈ I₁) (p l : ℝ) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {g : ℝ → Ω → ℝ} (cg : regular g) {x y : ℝ}
    (h : ∀ t ∈ Set.Icc 0 w, ∀ V, 0 < bias β t w p l Y u T R e a k B ρ V →
      g t V ∈ Set.Icc x y) :
    let m := biasSlice β Y u T S w p l R e a k B ρ
    weightedSlice β Y u T S w p l R e a k B ρ g ∈ Set.Icc (x*m) (y*m) := by
  let W := fun t ↦ bias β t w p l Y u T R e a k B ρ
  let F := fun t V ↦ g t V * W t V
  let test := fun (f : ℝ → Ω → ℝ) ↦ S.indicator (fun t ↦ average β t Y u (f t))
  have cw : regular W := bias_regular β w p l hc u T R e a k B ρ
  have cf : regular F := by unfold regular at *; exact cg.mul cw
  have it (f : ℝ → Ω → ℝ) (c : regular f) : IntervalIntegrable (test f) volume 0 w := by
    apply restrict_time le_rfl hw.1 hw.2
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t:ℝ)) continuous_subtype_val u
      (f := fun t ↦ f t) c
  have hh (t) (ht : t ∈ Set.Icc 0 w) :
      x * test W t ≤ test F t ∧ test F t ≤ y * test W t := by
    by_cases hs' : t ∈ S
    · simp only [test,Set.indicator_of_mem hs']
      have h₀ (V) : x * W t V ≤ F t V ∧ F t V ≤ y * W t V := by
        rcases (show 0 ≤ W t V from le_max_left _ _).eq_or_lt with hv|hv
        · simp [F,← hv]
        exact ⟨mul_le_mul_of_nonneg_right (h t ht V hv).1 hv.le,
          mul_le_mul_of_nonneg_right (h t ht V hv).2 hv.le⟩
      have ht₀ : t ∈ I₁ := ⟨ht.1,ht.2.trans hw.2⟩
      have cW := regular_section cw ht₀
      have cF := regular_section cf ht₀
      rw [← expectation_scale β t hc u cW x,← expectation_scale β t hc u cW y]
      exact ⟨ordered_mean β t hc u (continuous_const.mul cW) cF fun V ↦ (h₀ V).1,
        ordered_mean β t hc u cF (continuous_const.mul cW) fun V ↦ (h₀ V).2⟩
    simp [test,Set.indicator_of_notMem hs']
  change (∫ t in (0:ℝ)..w, test F t) ∈ Set.Icc (x * ∫ t in (0:ℝ)..w, test W t)
    (y * ∫ t in (0:ℝ)..w, test W t)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on hw.1 ((it W cw).const_mul x)
    (it F cf) fun t ht ↦ (hh t ht).1,intervalIntegral.integral_mono_on hw.1
      (it F cf) ((it W cw).const_mul y) fun t ht ↦ (hh t ht).2⟩

def weightedTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ)
    (g : ℕ → ℕ → ℕ → ℝ → Ω → ℝ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ weightedSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) R (4 * D + J) (i*D+j*k) k
      (B i j) (ρ i j) (g i j (i*D+j*k))) (rounds R)

theorem total_bounds (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁) (hz : 0 ≤ z)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ)
    {g : ℕ → ℕ → ℕ → ℝ → Ω → ℝ} (cg : ∀ i j a, regular (g i j a)) {x y : ℝ}
    (h : ∀ i j a, ∀ w p l : ℝ, 0 < w → w ≤ 1 → p ∈ I₁ → 0 ≤ l →
      ∀ t ∈ Set.Icc 0 w, ∀ V, 0 < bias β t w p l Y u T R (4*D+J) a (span R J)
        (B i j) (ρ i j) V → g i j a t V ∈ Set.Icc x y) :
    let m := biasTotal β q R Y u T D J z B ρ
    weightedTotal β q R Y u T D J z B ρ g ∈ Set.Icc (x*m) (y*m) := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let F := fun i j ↦ biasSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
    (B i j) (ρ i j)
  let Z := fun i j ↦ weightedSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
    (B i j) (ρ i j) (g i j (i*D+j*k))
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i j : ℕ) : Z i j ∈ Set.Icc (x * F i j) (y * F i j) := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    exact weighted_slice β hc u T hs ⟨hw.1.le,hw.2⟩ _ _ _ _ _ _ _ _ (cg i j _)
      (h i j _ _ _ _ hw.1 hw.2 ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
        (by unfold floorAt; positivity))
  have hn (j : ℕ) : 0 ≤ ratio^j / 113 := by unfold ratio; positivity
  change (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ∈ Set.Icc
    (x * ∑ i ∈ Finset.range 5, blocks (F i) (rounds R))
    (y * ∑ i ∈ Finset.range 5, blocks (F i) (rounds R))
  simp only [blocks,Finset.mul_sum,Set.mem_Icc]
  constructor
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_left_comm x]
    exact mul_le_mul_of_nonneg_left (hh i j).1 (hn j)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_left_comm y]
  exact mul_le_mul_of_nonneg_left (hh i j).2 (hn j)

def corrected (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  weightedTotal β q R Y u T D J z B ρ
    (fun i j a t ↦ correction β t Y u T a (span R J) (ρ i j))

def innovationCost (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  weightedTotal β q R Y u T D J z B ρ
    (fun i j a t ↦ risk β t Y u T a (span R J) (B i j) (ρ i j))

def stoppedCost (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  weightedTotal β q R Y u T D J z B ρ (fun i j a t V ↦
    let k := span R J
    let f := trial β t Y u T a k (ρ i j)
    1 - average β t Y u (prefixWeight f k) - risk β t Y u T a k (B i j) (ρ i j) V)

def account (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  let m := biasTotal β q R Y u T D J z B ρ
  let k := span R J
  innovationCost β q R Y u T D J z B ρ ∈ Set.Icc (0:ℝ) (4/5*m) ∧
  |stoppedCost β q R Y u T D J z B ρ| ≤ m ∧
  corrected β q R Y u T D J z B ρ ∈ Set.Icc ((k:ℝ)/130*m) (k*m)

theorem full_account (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁) (hz : 0 ≤ z)
    {R : ℕ} (hr : 0 < R) (D J : ℕ) (hk : 130 ≤ span R J)
    (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :
    account β q R Y u T D J z B ρ := by
  let k := span R J
  let f := fun i j a t ↦ trial β t Y u T a k (ρ i j)
  let r := fun i j a t ↦ risk β t Y u T a k (B i j) (ρ i j)
  let g := fun i j a t V ↦ 1 - average β t Y u (prefixWeight (f i j a t) k) - r i j a t V
  have h₀ (i j a t) : average β t Y u (prefixWeight (f i j a t) k) ∈ I₁ :=
    prefix_mean β t hc u (trial_ct β t hc u T a k (ρ i j)) (fun _ _ ↦ accept_bounds _ _) k
  have cg (i j a) : regular (g i j a) := by
    have hp (d) : regular (fun t ↦ f i j a t d) :=
      accept_ct (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
        (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
    have he : Continuous (fun s : I₁ ↦ average β s Y u (prefixWeight (f i j a s) k)) :=
      fixed_parameter β hc (t := fun s : I₁ ↦ (s:ℝ)) continuous_subtype_val u
        (f := fun t ↦ prefixWeight (f i j a t) k)
        (continuous_finsetProd (Finset.range k) fun d _ ↦ hp d)
    have hh := risk_regular β hc u T a k (B i j) (ρ i j)
    unfold regular at *
    exact (continuous_const.sub (he.comp continuous_fst)).sub hh
  have h₁ := total_bounds β hc u T hq hz R D J ha ha' B ρ (g := r)
    (fun _ _ _ ↦ risk_regular β hc u T _ _ _ _) (x := 0) (y := 4/5) (by
      intro i j a w p l hw hw' hp hl t _ V hv
      have hh := (bias_support β t hc u T hr _ a hk _ _ hw hw' hp hl hv).2.2.1
      refine ⟨risk_nonneg β t hc u T _ _ _ _ _,hh.le.trans ?_⟩
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/5)])
  have h₂ := total_bounds β hc u T hq hz R D J ha ha' B ρ cg (x := -1) (y := 1) (by
    intro i j a w p l hw hw' hp hl t _ V hv
    have hh : r i j a t V < Real.log (9/5) :=
      (bias_support β t hc u T hr _ a hk _ _ hw hw' hp hl hv).2.2.1
    have hn : 0 ≤ r i j a t V := risk_nonneg β t hc u T _ _ _ _ _
    unfold g
    constructor <;> linarith only [(h₀ i j a t).1,(h₀ i j a t).2,hh,hn,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/5)])
  refine ⟨?_,?_,total_bounds β hc u T hq hz R D J ha ha' B ρ
    (g := fun i j a t ↦ correction β t Y u T a k (ρ i j))
    (fun _ _ _ ↦ correction_regular β hc u T _ _ _) ?_⟩
  · simpa only [innovationCost,zero_mul] using h₁
  · rw [abs_le]
    simpa only [stoppedCost,Set.mem_Icc,neg_one_mul,one_mul] using h₂
  intro i j a w p l hw hw' hp hl t _ V hv
  exact correction_bounds β t hc u T hr _ a hk _ _ hw hw' hp hl hv

/-- Squared Hellinger distance on the failure outcome alone. It is
defined also for fixed walls and requires no density for a frozen pin. -/
def hell (p q : ℝ) := (Real.sqrt (1-p) - Real.sqrt (1-q))^2

def bern (p q : ℝ) :=
  p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q))

theorem hell_part {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < p → 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p * Real.log (p/q) + q - p := by
  rcases hp.eq_or_lt with he|he
  · rw [← he,Real.sqrt_zero,zero_mul,zero_add,sub_zero,zero_sub,neg_sq,Real.sq_sqrt hq]
  have hq' := ha he
  have h := Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt q / Real.sqrt p by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt hq,
    Real.log_sqrt hp] at h
  have ht := mul_le_mul_of_nonneg_right h hp
  have hx : Real.sqrt q / Real.sqrt p * p = Real.sqrt q * Real.sqrt p := by
    conv_lhs => rhs; rw [← Real.sq_sqrt hp]
    field_simp
  rw [sub_mul,sub_mul,hx] at ht
  rw [Real.log_div he.ne' hq'.ne']
  linarith only [ht,Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem hell_bern {p q : ℝ} (hp : p ∈ I₁) (hq : q ∈ I₁)
    (ha : 0 < p → 0 < q) (hb : 0 < 1 - p → 0 < 1 - q) :
    hell p q ≤ bern p q := by
  have h := hell_part hp.1 hq.1 ha
  have h' := hell_part (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2) hb
  unfold hell bern
  linarith only [h,h',sq_nonneg (Real.sqrt p - Real.sqrt q)]

theorem sensitive {p q ε : ℝ} (hp : p ∈ I₁) (hq : q ∈ I₁) (hε : 0 < ε) :
    |p-q| ≤ ε * (1-p) + (1/ε + 1) * hell p q := by
  let x := Real.sqrt (1-p)
  let y := Real.sqrt (1-q)
  have hx : x^2 = 1-p := Real.sq_sqrt (sub_nonneg.mpr hp.2)
  have hy : y^2 = 1-q := Real.sq_sqrt (sub_nonneg.mpr hq.2)
  change |p-q| ≤ ε * (1-p) + (1/ε + 1) * (x-y)^2
  rw [← hx,abs_le]
  constructor
  · field_simp
    linarith only [sq_nonneg (ε*x + (y-x)),mul_nonneg hε.le (sq_nonneg (x-y)),
      congrArg (ε * ·) hx,congrArg (ε * ·) hy]
  field_simp
  linarith only [sq_nonneg (ε*x - (y-x)),congrArg (ε * ·) hx,congrArg (ε * ·) hy]

theorem bern_cap {p q L₀ : ℝ} (hp : p ∈ I₁)
    (h₁ : p ≤ Real.exp L₀ * q) (h₂ : 1 - p ≤ Real.exp L₀ * (1 - q)) :
    bern p q ≤ L₀ := by
  have term (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ Real.exp L₀ * y) :
      x * Real.log (x/y) ≤ x * L₀ := by
    rcases hx.eq_or_lt with e|e
    · simp [← e]
    have hy := pos_of_mul_pos_right (e.trans_le h) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (by positivity)).mpr
      ((div_le_iff₀ hy).mpr h)) hx
  unfold bern
  linarith only [term _ _ hp.1 h₁,term _ _ (sub_nonneg.mpr hp.2) h₂]

/-- The free-wall comparison controls both binary outcomes, even if
one of the probabilities vanishes. It is used only for the entropy cap. -/
theorem free_information (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u v : L → Option G) (D : Finset L) (hu : FreeShell Y u D) (hv : FreeShell Y v D)
    (x : ℝ) :
    let f := fun U ↦ accept x (wallSignal β t Y u D U)
    let p := average β t Y v f
    let q := average β t Y u f
    (0 < p → 0 < q) ∧ (0 < 1-p → 0 < 1-q) ∧
      hell p q ≤ bern p q ∧ bern p q ≤ 8 * |β| * (WilsonReturnBand4D.touches D).card := by
  intro f p q
  have cf : Continuous f := accept_ct continuous_const (wallSignal_cont β t hc u D)
  have cr : WilsonReturnBand4D.Reads D f := fun U V h ↦
    congrArg (accept x) (WilsonBandFloor4D.free_read β t Y u D U V h)
  have h₀ (w : L → Option G) : average β t Y w f ∈ I₁ := by
    have hn := ordered_mean β t hc w (f := fun _ ↦ 0) continuous_const cf
      (fun U ↦ (accept_bounds _ _).1)
    have hp := ordered_mean β t hc w (g := fun _ ↦ 1) cf continuous_const
      (fun U ↦ (accept_bounds _ _).2)
    rw [mean_on_fiber β t hc w _ 0 (fun _ ↦ rfl)] at hn
    rw [mean_on_fiber β t hc w (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at hp
    exact ⟨hn,hp⟩
  have h₁ := WilsonBandFloor4D.shell_transfer β t hc hv hu cf
    (fun _ ↦ (accept_bounds _ _).1) cr
  have h₂ := WilsonBandFloor4D.shell_transfer β t hc hv hu
    (g := fun V ↦ 1 - f V) (continuous_const.sub cf)
    (fun _ ↦ sub_nonneg.mpr (accept_bounds _ _).2)
    (fun U V h ↦ by dsimp only; rw [cr U V h])
  rw [avg_sub β t hc v continuous_const cf,avg_sub β t hc u continuous_const cf,
    mean_on_fiber β t hc v _ 1 (fun _ ↦ rfl),mean_on_fiber β t hc u _ 1 (fun _ ↦ rfl)] at h₂
  have ha : 0 < p → 0 < q := fun h ↦ pos_of_mul_pos_right (h.trans_le h₁) (sq_nonneg _)
  have hb : 0 < 1-p → 0 < 1-q := fun h ↦ pos_of_mul_pos_right (h.trans_le h₂) (sq_nonneg _)
  refine ⟨ha,hb,hell_bern (h₀ v) (h₀ u) ha hb,bern_cap (h₀ v) ?_ ?_⟩
  all_goals
    rw [show 8 * |β| * (WilsonReturnBand4D.touches D).card =
      4 * |β| * (WilsonReturnBand4D.touches D).card +
      4 * |β| * (WilsonReturnBand4D.touches D).card by ring,Real.exp_add,← sq]
  · exact h₁
  exact h₂

local notation "χ" => charPlaq G su2FundRep
local notation "π₀" => linkHaar4D G (cube4 M)

theorem supported (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (cf : Continuous f) (hn : ∀ U, 0 ≤ f U)
    (h : average β t Y u f ≤ 0) (V : Ω) : f (fill u V) = 0 := by
  by_contra he
  let F := fun U ↦ wilsonBoltzmann4D χ β (fill u U) *
    (PinnedHeadTest4D.tilt Y t (fill u U) * f (fill u U))
  have cF : Continuous F := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul ((tilt_cont t hc).mul cf)).comp (pin_field u)
  have nF : 0 ≤ F := fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (mul_nonneg (Real.exp_pos _).le (hn _))
  have hF : 0 < F V := mul_pos (wilsonBoltzmann4D_pos _ _ _)
    (mul_pos (Real.exp_pos _) (lt_of_le_of_ne (hn _) (Ne.symm he)))
  have : (π₀).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  exact (not_lt.mpr h) (div_pos (integral_pos_of_integrable_nonneg_nonzero
    cF (integrable_cont cF) nF hF.ne') (denominator_pos β t hc u))

def negEntropy (p : ℝ) := p * Real.log p + (1-p) * Real.log (1-p)

theorem bern_eq {p q : ℝ} (hp : p ∈ I₁) (ha : 0 < p → 0 < q)
    (hb : 0 < 1 - p → 0 < 1 - q) :
    bern p q = negEntropy p - (p * Real.log q + (1-p) * Real.log (1-q)) := by
  have ht (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < x → 0 < y) :
      x * Real.log (x/y) = x * Real.log x - x * Real.log y := by
    rcases hx.eq_or_lt with hh|hh
    · simp [← hh]
    rw [Real.log_div hh.ne' (hy hh).ne',mul_sub]
  unfold bern negEntropy
  rw [ht _ _ hp.1 ha,ht _ _ (sub_nonneg.mpr hp.2) hb]
  ring

theorem negEntropy_range {p : ℝ} (hp : p ∈ I₁) :
    negEntropy p ∈ Set.Icc (-Real.log 2) 0 := by
  have hl := hell_bern hp (q := 1/2) (by constructor <;> norm_num)
    (by intros; norm_num) (by intros; norm_num)
  rw [bern_eq hp (by intros; norm_num) (by intros; norm_num),
    show (1:ℝ) - 1/2 = 1/2 by norm_num,one_div,Real.log_inv] at hl
  constructor
  · linarith only [hl,show 0 ≤ hell p 2⁻¹ from sq_nonneg _]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.1 (Real.log_nonpos hp.1 hp.2))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2)
      (Real.log_nonpos (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1)))

theorem bounded_mean (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (cf : Continuous f) {a b : ℝ} (h : ∀ V, f V ∈ Set.Icc a b) :
    average β t Y u f ∈ Set.Icc a b := by
  have hn := ordered_mean β t hc u (f := fun _ ↦ a) continuous_const cf
    (fun U ↦ (h U).1)
  have hp := ordered_mean β t hc u (g := fun _ ↦ b) cf continuous_const
    (fun U ↦ (h U).2)
  rw [mean_on_fiber β t hc u _ a (fun _ ↦ rfl)] at hn
  rw [mean_on_fiber β t hc u (fun _ ↦ b) b (fun _ ↦ rfl)] at hp
  exact ⟨hn,hp⟩

/-- Conditional information for the binary output. The reference q is
held constant on this fiber. Support implications exclude the infinite
KL cases, including at the two endpoints. -/
theorem binary_chain (β t : ℝ) {Y p : Ω → ℝ} (hc : Continuous Y) (v : L → Option G)
    (cp : Continuous p) (hp : ∀ U, p U ∈ I₁) {q : ℝ} (_hq : q ∈ I₁)
    (hs : 0 < average β t Y v p → 0 < q)
    (hs' : 0 < 1 - average β t Y v p → 0 < 1 - q) :
    let m := average β t Y v p
    let K := fun r ↦ average β t Y v (fun V ↦ bern (p V) r)
    K q = K m + bern m q ∧ K m ∈ Set.Icc (0:ℝ) (Real.log 2) ∧
    ∀ U, (0 < p (fill v U) → 0 < q) ∧ (0 < 1 - p (fill v U) → 0 < 1-q) := by
  intro m K
  have hm : m ∈ I₁ := bounded_mean β t hc v cp hp
  have hh : average β t Y v (fun V ↦ 1 - p V) = 1-m := by
    rw [avg_sub β t hc v continuous_const cp,mean_on_fiber β t hc v _ 1 (fun _ ↦ rfl)]
  have ha (U) (h : 0 < p (fill v U)) : 0 < m := by
    by_contra! hn
    exact h.ne' (supported β t hc v cp (fun _ ↦ (hp _).1) hn U)
  have hb (U) (h : 0 < 1-p (fill v U)) : 0 < 1-m := by
    by_contra! hn
    rw [← hh] at hn
    exact h.ne' (supported β t hc v (continuous_const.sub cp)
      (fun _ ↦ sub_nonneg.mpr (hp _).2) hn U)
  let F := fun U ↦ negEntropy (p U)
  have cF : Continuous F := (Real.continuous_mul_log.comp cp).add
    (Real.continuous_mul_log.comp (continuous_const.sub cp))
  let J := fun r U ↦ F U - (Real.log r * p U + Real.log (1-r) * (1-p U))
  have cj (r) : Continuous (J r) := cF.sub ((continuous_const.mul cp).add
    (continuous_const.mul (continuous_const.sub cp)))
  have s : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
  have eq (r) (h₁ : 0 < m → 0 < r) (h₂ : 0 < 1-m → 0 < 1-r) :
      K r = average β t Y v (J r) := by
    apply s.test
    intro U
    unfold J F
    rw [bern_eq (hp _) (fun h ↦ h₁ (ha U h)) (fun h ↦ h₂ (hb U h))]
    ring
  have h₀ (r) : average β t Y v (J r) =
      average β t Y v F - (Real.log r * m + Real.log (1-r) * (1-m)) := by
    unfold J
    erw [avg_sub β t hc v cF ((continuous_const.mul cp).add
      (continuous_const.mul (continuous_const.sub cp))),
      mean_linear β t hc v cp (continuous_const.sub cp),hh]
  have he : K m = average β t Y v F - negEntropy m := by
    rw [eq m id id,h₀,negEntropy]
    ring
  refine ⟨?_,⟨?_,?_⟩,fun U ↦ ⟨fun h ↦ hs (ha U h),fun h ↦ hs' (hb U h)⟩⟩
  · rw [eq q hs hs',h₀,he,bern_eq hm hs hs']
    ring
  · rw [eq m id id]
    have hx : average β t Y v (J m) = average β t Y v (fun U ↦ max 0 (J m U)) := by
      apply s.test
      intro U
      apply Eq.symm
      apply max_eq_right
      have h := (show 0 ≤ hell (p (fill v U)) m from sq_nonneg _).trans
        (hell_bern (hp _) hm (ha U) (hb U))
      rw [bern_eq (hp _) (ha U) (hb U)] at h
      unfold J F
      linarith only [h]
    rw [hx]
    have h := ordered_mean β t hc v (f := fun _ ↦ 0) continuous_const
      (continuous_const.max (cj m)) fun _ ↦ le_max_left _ _
    rwa [mean_on_fiber β t hc v _ 0 (fun _ ↦ rfl)] at h
  rw [he]
  have hu := bounded_mean β t hc v cF (fun U ↦ negEntropy_range (hp U))
  linarith only [hu.2,(negEntropy_range hm).1]


/-- The smaller record fixes the numerical anchor. On the support of
the original pins, both outcomes under the new pins are supported by
the frozen global test. No absolute continuity of wall laws is used. -/
theorem anchor_law (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) (U : Ω) :
    let V := fill u U
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ i
    let q := frozenMean β t Y u T a k ρ i V
    q ∈ I₁ ∧ known u (T a) (frozenMean β t Y u T a k ρ i) ∧
    ∀ W, (0 < f (fill v W) → 0 < q) ∧ (0 < 1 - f (fill v W) → 0 < 1 - q) := by
  intro V v f q
  let x := wallSignal β t Y u (T a) V
  let D := WilsonFresh4D.sampled T a k ρ i
  let g := fun Z ↦ accept x (wallSignal β t Y u D Z)
  have cg : Continuous g := accept_ct continuous_const (wallSignal_cont β t hc u _)
  refine ⟨bounded_mean β t hc u cg (fun _ ↦ accept_bounds _ _),?_,?_⟩
  · intro Z W
    simp only [frozenMean,signal_fixed β t Y u (Finset.Subset.refl (T a)) u Z W]
  intro W
  have hh : fill u (fill v W) = fill v W := by
    funext l
    by_cases h : l ∈ T a <;> cases e : u l <;> simp [fill,v,V,fasten,h,e]
  have he : f (fill v W) = g (fill u (fill v W)) := by
    rw [hh]
    unfold f trial checkWall v
    rw [signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W]
  rw [he]
  constructor
  · intro h
    by_contra! hn
    exact h.ne' (supported β t hc u cg (fun _ ↦ (accept_bounds _ _).1) hn _)
  intro h
  by_contra! hn
  have hn' : average β t Y u (fun Z ↦ 1 - g Z) ≤ 0 := by
    rw [avg_sub β t hc u continuous_const cg,mean_on_fiber β t hc u _ 1 (fun _ ↦ rfl)]
    exact hn
  exact h.ne' (supported β t hc u (continuous_const.sub cg)
    (fun _ ↦ sub_nonneg.mpr (accept_bounds _ _).2) hn' _)

set_option maxHeartbeats 1200000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- A record can contain the sampled wall itself or repeated links.
The mismatch is priced from the anchor alone on free, separate walls.
Only the information part has a universal log-two cap. -/
theorem sampled_chain (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) (U : Ω) :
    let V := fill u U
    let v := fasten (T a) u V
    let D := WilsonFresh4D.sampled T a k ρ i
    let f := trial β t Y u T a k ρ i
    let p := redraw β t Y (record T a k B ρ i) u f
    let q := frozenMean β t Y u T a k ρ i V
    let m := average β t Y v f
    let K := fun r ↦ average β t Y v (fun Z ↦ bern (p Z) r)
    average β t Y v p = m ∧ K q = K m + bern m q ∧
    K m ∈ Set.Icc (0:ℝ) (Real.log 2) ∧
    (∀ W, (0 < p (fill v W) → 0 < q) ∧ (0 < 1-p (fill v W) → 0 < 1-q)) ∧
    (∀ W, ∀ ε : ℝ, 0 < ε → |p (fill v W) - q| ≤
      ε * (1-p (fill v W)) + (1/ε+1) * bern (p (fill v W)) q) ∧
    (FreeShell Y u D → (∀ l ∈ D, l ∉ T a) →
      bern m q ≤ 8 * |β| * (WilsonReturnBand4D.touches D).card) := by
  intro V v D f p q m K
  let H := record T a k B ρ i
  have ha : T a ⊆ H := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have cf : Continuous f := trial_ct β t hc u T a k ρ i
  have cp : Continuous p := redraw_cont β t hc cf H u
  have h₀ (Z) : p Z ∈ I₁ := bounded_mean β t hc (fasten H u Z) cf (fun _ ↦ accept_bounds _ _)
  have ep : p = redraw β t Y H v f := by
    funext Z
    have er : fasten H u Z = fasten H v Z := by
      funext l
      by_cases hl : l ∈ H
      · simp [fasten,hl]
      have hn : l ∉ T a := fun h ↦ hl (ha h)
      simp [fasten,hl,v,hn]
    change average β t Y (fasten H u Z) f = _
    rw [er]
    rfl
  have em : average β t Y v p = m := by rw [ep]; exact move_through β t hc cf v H
  obtain ⟨hq,_,hs⟩ := anchor_law β t hc u T a k ρ i U
  have h₁ : 0 < average β t Y v p → 0 < q := by
    rw [em]
    intro h
    by_contra! hn
    have he : m = 0 := mean_on_fiber β t hc v f 0 (fun W ↦
      le_antisymm (le_of_not_gt fun he ↦ hn.not_gt ((hs W).1 he)) (accept_bounds _ _).1)
    exact h.ne' he
  have h₂ : 0 < 1-average β t Y v p → 0 < 1-q := by
    rw [em]
    intro h
    by_contra! hn
    have he : m = 1 := mean_on_fiber β t hc v f 1 (fun W ↦
      le_antisymm (accept_bounds _ _).2 (le_of_not_gt fun he ↦
        hn.not_gt ((hs W).2 (sub_pos.mpr he))))
    rw [he,sub_self] at h
    exact lt_irrefl _ h
  obtain ⟨he,hi,ht⟩ := binary_chain β t hc v cp h₀ hq h₁ h₂
  rw [em] at he hi
  refine ⟨em,he,hi,ht,?_,?_⟩
  · intro W ε hε
    exact (sensitive (h₀ _) hq hε).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hell_bern (h₀ _) hq (ht W).1 (ht W).2) (by positivity)))
  intro hu hd
  have hv : FreeShell Y v D := by
    refine ⟨fun l hl ↦ ?_,hu.2⟩
    simp [v,fasten,hd l hl,hu.1 l hl]
  have hm : m = average β t Y v (fun Z ↦
      accept (wallSignal β t Y u (T a) V) (wallSignal β t Y u D Z)) := by
    have s : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    apply s.test
    intro Z
    simp only [f,trial,checkWall,v,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V Z,D]
  rw [hm]
  exact (free_information β t hc u v D hu hv _).2.2.2

/-! ## Grouping by the first failed test -/

def through (p : ℕ → ℝ) (i : ℕ) := ∏ j ∈ Finset.range i, p j

def outcome (p : ℕ → ℝ) (n i : ℕ) :=
  if i < n then through p i * (1 - p i) else through p n

def atom (x y : ℝ) := x * Real.log x - Real.log y * x

theorem through_step (p : ℕ → ℝ) (i) : through p (i+1) = through p i * p i :=
  Finset.prod_range_succ _ _

theorem through_range {p : ℕ → ℝ} (hp : ∀ i, p i ∈ I₁) (i) : through p i ∈ I₁ :=
  ⟨Finset.prod_nonneg fun j _ ↦ (hp j).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hp j).1) (fun j _ ↦ (hp j).2)⟩

theorem outcome_range {p : ℕ → ℝ} (hp : ∀ i, p i ∈ I₁) (n i) : outcome p n i ∈ I₁ := by
  unfold outcome
  split
  · exact ⟨mul_nonneg (through_range hp _).1 (sub_nonneg.mpr (hp i).2),
      (mul_le_of_le_one_right (through_range hp _).1 (sub_le_self _ (hp i).1)).trans
        (through_range hp _).2⟩
  exact through_range hp _

theorem total_mass (p : ℕ → ℝ) (n) :
    ∑ i ∈ Finset.range (n+1), outcome p n i = 1 := by
  rw [Finset.sum_range_succ]
  have he : (∑ i ∈ Finset.range n, outcome p n i) =
      ∑ i ∈ Finset.range n, (through p i - through p (i+1)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [outcome,ite_eq_left (Finset.mem_range.mp hi),through_step]
    ring
  rw [he,Finset.sum_range_sub',outcome,ite_eq_right (lt_irrefl _),sub_add_cancel]
  simp [through]

theorem outcomes_supported {p q : ℕ → ℝ} (hp : ∀ i, p i ∈ I₁)
    (hs : ∀ i, (0 < p i → 0 < q i) ∧ (0 < 1 - p i → 0 < 1 - q i)) (n i) :
    0 < outcome p n i → 0 < outcome q n i := by
  have ht (j) (h : 0 < through p j) : 0 < through q j := by
    apply Finset.prod_pos
    intro r hr
    apply (hs r).1
    exact lt_of_le_of_ne (hp r).1 (fun e ↦ h.ne' (Finset.prod_eq_zero hr e.symm))
  unfold outcome
  split
  · intro he
    exact mul_pos (ht i (pos_of_mul_pos_left he (sub_nonneg.mpr (hp i).2)))
      ((hs i).2 (pos_of_mul_pos_right he (through_range hp _).1))
  exact ht _

theorem atom_mul {x y z r : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : 0 < x → 0 < y) (h' : 0 < z → 0 < r) :
    atom (x*z) (y*r) = z * atom x y + x * atom z r := by
  rcases hx.eq_or_lt with he|he
  · simp [← he,atom]
  rcases hz.eq_or_lt with hf|hf
  · simp [← hf,atom]
  rw [atom,Real.log_mul he.ne' hf.ne',Real.log_mul (h he).ne' (h' hf).ne']
  unfold atom
  ring

theorem grouped_chain {p q : ℕ → ℝ} (hp : ∀ i, p i ∈ I₁)
    (hs : ∀ i, (0 < p i → 0 < q i) ∧ (0 < 1 - p i → 0 < 1 - q i)) (n) :
    ∑ i ∈ Finset.range n, through p i * bern (p i) (q i) =
    ∑ i ∈ Finset.range (n+1), atom (outcome p n i) (outcome q n i) := by
  let d := fun i ↦ atom (through p i) (through q i)
  have he (i) (hi : i ∈ Finset.range n) :
      through p i * bern (p i) (q i) =
        atom (outcome p n i) (outcome q n i) + (d (i+1) - d i) := by
    have ht : 0 < through p i → 0 < through q i := by
      simpa only [outcome,ite_eq_right (lt_irrefl _)] using outcomes_supported hp hs i i
    unfold d
    rw [outcome,outcome,ite_eq_left (Finset.mem_range.mp hi),ite_eq_left (Finset.mem_range.mp hi),
      through_step,through_step,atom_mul (through_range hp i).1 (sub_nonneg.mpr (hp i).2)
        ht (hs i).2,atom_mul (through_range hp i).1 (hp i).1 ht (hs i).1,
      bern_eq (hp i) (hs i).1 (hs i).2]
    unfold atom negEntropy
    ring
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_range_sub,
    Finset.sum_range_succ,show d 0 = 0 by simp [d,through,atom],sub_zero]
  simp only [d,outcome,lt_self_iff_false,ite_false]

theorem run_mean (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (k : ℕ) :
    average β t Y u (runSum f k) =
      ∑ i ∈ Finset.range k, average β t Y u (f i) := by
  simpa only [pairing,mul_one] using run_pair β t hc u cf
    (show Continuous (fun _ : Ω ↦ (1:ℝ)) from continuous_const) k

theorem atom_average (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (v : L → Option G) (cf : Continuous f) (hf : ∀ U, f U ∈ I₁) (r : ℝ) :
    let m := average β t Y v f
    let J := fun x ↦ average β t Y v (fun V ↦ atom (f V) x)
    J r = J m + atom m r ∧ J m ∈ Set.Icc (0:ℝ) (-(m * Real.log m)) := by
  intro m J
  have hm := bounded_mean β t hc v cf hf
  let g := fun U ↦ f U * Real.log (f U)
  have cg : Continuous g := Real.continuous_mul_log.comp cf
  have he (x) : J x = average β t Y v g - Real.log x * m := by
    unfold J atom
    erw [avg_sub β t hc v cg (continuous_const.mul cf),expectation_scale β t hc v cf]
  refine ⟨by rw [he,he,atom]; ring,?_,?_⟩
  · by_cases h : 0 < m
    · have hh (V) : f V - m ≤ atom (f V) m := by
        have ha : 0 < f V → 0 < m := fun _ ↦ h
        have hx := hell_part (hf V).1 hm.1 ha
        rcases (hf V).1.eq_or_lt with he'|he'
        · simp only [atom,← he',zero_mul,mul_zero,sub_zero]; linarith only [h]
        rw [Real.log_div he'.ne' h.ne'] at hx
        unfold atom
        linarith only [hx,sq_nonneg (Real.sqrt (f V) - Real.sqrt m)]
      have ht := ordered_mean β t hc v (cf.sub continuous_const)
        (cg.sub (continuous_const.mul cf)) hh
      erw [avg_sub β t hc v cf continuous_const,
        mean_on_fiber β t hc v (fun _ ↦ m) m (fun _ ↦ rfl)] at ht
      change m - m ≤ J m at ht
      rwa [sub_self] at ht
    have hh : J m = 0 := mean_on_fiber β t hc v _ 0 fun U ↦ by
      simp [atom,supported β t hc v cf (fun _ ↦ (hf _).1) (le_of_not_gt h) U]
    exact hh.ge
  have hh := ordered_mean β t hc v (g := fun _ ↦ 0) cg continuous_const
    fun U ↦ mul_nonpos_of_nonneg_of_nonpos (hf U).1 (Real.log_nonpos (hf U).1 (hf U).2)
  rw [mean_on_fiber β t hc v (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at hh
  rw [he]
  linarith only [hh]

theorem entropy_cap {m : ℕ → ℝ} (n : ℕ) (hm : ∀ i, 0 ≤ m i)
    (hs : ∑ i ∈ Finset.range (n + 1), m i = 1) :
    ∑ i ∈ Finset.range (n+1), -(m i * Real.log (m i)) ≤ Real.log (n+1:ℝ) := by
  let N : ℝ := n+1
  have hn : 0 < N := by unfold N; positivity
  have h (i) : -(m i * Real.log (m i)) ≤ N⁻¹ - m i + m i * Real.log N := by
    rcases (hm i).eq_or_lt with he|he
    · simp [← he,hn.le]
    have hh := hell_part (hm i) (inv_nonneg.mpr hn.le) (fun _ ↦ inv_pos.mpr hn)
    rw [Real.log_div he.ne' (inv_pos.mpr hn).ne',Real.log_inv] at hh
    linarith only [hh,sq_nonneg (Real.sqrt (m i) - Real.sqrt N⁻¹)]
  have ht := Finset.sum_le_sum (s := Finset.range (n+1)) fun i _ ↦ h i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hs,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    show (n:ℝ)+1 = N from rfl,mul_inv_cancel₀ hn.ne',sub_self,zero_add,one_mul] at ht
  exact ht

def firstCost (p q : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, through p i * bern (p i) (q i)

def outputCost (p q : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), atom (p i) (q i)

omit [NeZero M] in
theorem outcome_ct {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (k i : ℕ) :
    Continuous (fun V ↦ outcome (fun j ↦ f j V) k i) := by
  by_cases hi : i < k
  · simp only [outcome,ite_eq_left hi]
    exact (prefix_ct cf i).mul (continuous_const.sub (cf i))
  simp only [outcome,ite_eq_right hi]
  exact prefix_ct cf k

set_option maxHeartbeats 1400000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- On the full record the redraw is exactly the realized trial.
Group the exact survivor product by the index of first failure,
including the extra outcome of complete survival. -/
theorem first_information (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (U : Ω) :
    let V := fill u U
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let p := fun Z i ↦ f i Z
    let q := fun i ↦ frozenMean β t Y u T a k ρ i V
    let m := fun i ↦ average β t Y v (fun Z ↦ outcome (p Z) k i)
    let I := average β t Y v (fun Z ↦ outputCost (outcome (p Z) k) m k)
    (∀ i < k, redraw β t Y (record T a k B ρ k) u (f i) = f i) ∧
    (∀ i, 0 < m i → 0 < outcome q k i) ∧
    average β t Y v (fun Z ↦ firstCost (p Z) q k) =
      I + outputCost m (outcome q k) k ∧ I ∈ Set.Icc (0:ℝ) (Real.log (k+1:ℝ)) := by
  intro V v f p q m I
  let g := fun i Z ↦ outcome (p Z) k i
  have cp (i) : Continuous (f i) := trial_ct β t hc u T a k ρ i
  have cg (i) : Continuous (g i) := outcome_ct cp k i
  have hp (Z i) : p Z i ∈ I₁ := accept_bounds _ _
  have hg (i Z) : g i Z ∈ I₁ := outcome_range (hp Z) _ _
  have hm (i) : m i ∈ I₁ := bounded_mean β t hc v (cg i) (hg i)
  have hs (W i) : (0 < p (fill v W) i → 0 < q i) ∧
      (0 < 1-p (fill v W) i → 0 < 1-q i) :=
    (anchor_law β t hc u T a k ρ i U).2.2 W
  have hx : ∑ i ∈ Finset.range (k+1), m i = 1 := by
    unfold m
    rw [← run_mean β t hc v cg]
    exact mean_on_fiber β t hc v _ 1 (fun _ ↦ total_mass _ _)
  let J := fun (r : ℕ → ℝ) i ↦ average β t Y v (fun Z ↦ atom (g i Z) (r i))
  have hJ (r : ℕ → ℝ) : average β t Y v (fun Z ↦ outputCost (outcome (p Z) k) r k) =
      ∑ i ∈ Finset.range (k+1), J r i :=
    run_mean β t hc v (f := fun i Z ↦ atom (g i Z) (r i))
      (fun i ↦ (Real.continuous_mul_log.comp (cg i)).sub (continuous_const.mul (cg i))) _
  have he : average β t Y v (fun Z ↦ firstCost (p Z) q k) =
      average β t Y v (fun Z ↦ outputCost (outcome (p Z) k) (outcome q k) k) := by
    have s : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    apply s.test
    intro W
    exact grouped_chain (hp _) (hs W) k
  have hj (i) := atom_average β t hc v (cg i) (hg i) (outcome q k i)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    exact funext fun Z ↦ mean_on_fiber β t hc _ _ _ ((actual_records β t Y u T a k B ρ).2 i k hi Z)
  · intro i h
    by_contra! hn
    have hz : m i = 0 := mean_on_fiber β t hc v (g i) 0 fun W ↦
      le_antisymm (le_of_not_gt fun e ↦ hn.not_gt (outcomes_supported (hp _) (hs W) k i e))
        (hg i _).1
    exact h.ne' hz
  · unfold I
    rw [he,hJ,hJ,outputCost,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hj i).1
  unfold I
  rw [hJ]
  exact ⟨Finset.sum_nonneg fun i _ ↦ (hj i).2.1,
    (Finset.sum_le_sum fun i _ ↦ (hj i).2.2).trans (entropy_cap k (fun i ↦ (hm i).1) hx)⟩

/-! ## Product reference on distinct, free walls -/

def price (β : ℝ) (D : Finset L) := 8 * |β| * (WilsonReturnBand4D.touches D).card

theorem exp_price (β : ℝ) (D : Finset L) :
    Real.exp (price β D) = (WilsonReturnBand4D.ratio β D)^2 := by
  rw [price,WilsonReturnBand4D.ratio,sq,← Real.exp_add]
  congr 1
  ring

/-- Test the joint wall law against products of nonnegative continuous
functions. The reference uses the actual normalized global marginal on
each wall. The comparison conditions on all remaining links. -/
theorem product_comparison (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u v : L → Option G) (D : ℕ → Finset L) (k : ℕ)
    (hu : ∀ i < k, FreeShell Y u (D i)) (hv : ∀ i < k, FreeShell Y v (D i))
    (hd : ∀ i j, i < j → j < k → ∀ l ∈ D i, l ∉ D j)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, 0 ≤ f i V)
    (hr : ∀ i, Reads (D i) (f i)) :
    average β t Y v (prefixWeight f k) ≤
      Real.exp (∑ i ∈ Finset.range k, price β (D i)) *
        through (fun i ↦ average β t Y u (f i)) k := by
  induction k with
  | zero =>
    simp only [through,Finset.range_zero,Finset.prod_empty,Finset.sum_empty,
      Real.exp_zero,one_mul]
    exact (mean_on_fiber β t hc v _ _ fun _ ↦ rfl).le
  | succ k ih =>
    have hi := ih (fun i h ↦ hu i (by omega)) (fun i h ↦ hv i (by omega))
      (fun i j h h' ↦ hd i j h (by omega))
    let A := prefixWeight f k
    let H := (D k)ᶜ
    have ca : Continuous A := prefix_ct cf k
    have ha : known v H A := by
      intro V W
      refine Finset.prod_congr rfl fun i h ↦ hr i _ _ fun l hl ↦ ?_
      have he : l ∈ H := Finset.mem_compl.mpr
        (hd i k (Finset.mem_range.mp h) (Nat.lt_succ_self k) l hl)
      simp [fill,fasten,he]
    let b := Real.exp (price β (D k)) * average β t Y u (f k)
    have hb : 0 ≤ b := by
      have h := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const (cf k) (hf k)
      rw [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl)] at h
      exact mul_nonneg (Real.exp_pos _).le h
    have h₁ (V) : redraw β t Y H v (f k) V ≤ b := by
      have hg : FreeShell Y (fasten H v V) (D k) := by
        refine ⟨?_,(hv k (Nat.lt_succ_self k)).2⟩
        intro l hl
        simp [fasten,H,hl,(hv k (Nat.lt_succ_self k)).1 l hl]
      unfold b
      rw [exp_price]
      exact WilsonBandFloor4D.shell_transfer β t hc hg (hu k (Nat.lt_succ_self k))
        (cf k) (hf k) (hr k)
    have h₂ : average β t Y v (prefixWeight f (k+1)) = pairing β t Y v A (f k) :=
      congrArg (average β t Y v) (funext fun _ ↦ Finset.prod_range_succ _ _)
    rw [h₂,← pull β t hc v H ca (cf k) ha,through_step,Finset.sum_range_succ,Real.exp_add]
    calc
      _ ≤ average β t Y v (fun V ↦ b * A V) :=
        ordered_mean β t hc v (ca.mul (redraw_cont β t hc (cf k) H v))
          (continuous_const.mul ca) fun V ↦ by
            rw [mul_comm b]
            exact mul_le_mul_of_nonneg_left (h₁ V) (Finset.prod_nonneg fun i _ ↦ hf i V)
      _ = b * average β t Y v A := expectation_scale β t hc v ca _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hi hb).trans (by unfold b; exact le_of_eq (by ring))

def component (s j : ℕ) (x : ℝ) := if j < s then x else if j = s then 1-x else 1

theorem split_output (s k : ℕ) (p : ℕ → ℝ) :
    outcome p k s = through (fun j ↦ component s j (p j)) k := by
  by_cases h : s < k
  · rw [outcome,ite_eq_left h]
    have he : through (fun j ↦ component s j (p j)) (s+1) =
        through (fun j ↦ component s j (p j)) k :=
      Finset.prod_subset (Finset.range_mono h) (by
        intro i _ hi
        have hh := mt Finset.mem_range.mpr hi
        simp [component,show ¬i < s by omega,show i ≠ s by omega])
    rw [← he,through_step]
    have hh : through (fun j ↦ component s j (p j)) s = through p s :=
      Finset.prod_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
    rw [hh]
    simp [component]
  rw [outcome,ite_eq_right h]
  exact Finset.prod_congr rfl fun j hj ↦ (ite_eq_left
    ((Finset.mem_range.mp hj).trans_le (le_of_not_gt h))).symm

def separate (Y : Ω → ℝ) (u : L → Option G) (A : Finset L) (D : ℕ → Finset L) (k : ℕ) :=
  (∀ i < k, FreeShell Y u (D i)) ∧ (∀ i < k, ∀ l ∈ D i, l ∉ A) ∧
  ∀ i j, i < j → j < k → ∀ l ∈ D i, l ∉ D j

set_option maxHeartbeats 1300000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- A direct comparison on each output of the first-failure kernel,
including complete survival. No independence of Wilson walls. -/
theorem output_ratio (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k ρ) k) (V : Ω) (s : ℕ) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let p := fun Z i ↦ f i Z
    let q := fun i ↦ frozenMean β t Y u T a k ρ i V
    let D := WilsonFresh4D.sampled T a k ρ
    average β t Y v (fun Z ↦ outcome (p Z) k s) ≤
      Real.exp (∑ i ∈ Finset.range k, price β (D i)) * outcome q k s := by
  intro v f p q D
  let x := wallSignal β t Y u (T a) V
  let g := fun i W ↦ accept x (wallSignal β t Y u (D i) W)
  let F := fun i W ↦ component s i (g i W)
  have cg (i) : Continuous (g i) := accept_ct continuous_const (wallSignal_cont β t hc u _)
  have cf (i) : Continuous (F i) := by
    unfold F component
    split
    · exact cg i
    split
    · exact continuous_const.sub (cg i)
    exact continuous_const
  have hf (i W) : 0 ≤ F i W := by
    unfold F component
    split
    · exact (accept_bounds _ _).1
    split
    · exact sub_nonneg.mpr (accept_bounds _ _).2
    exact zero_le_one
  have hr (i) : Reads (D i) (F i) := fun W Z h ↦
    congrArg (component s i) (congrArg (accept x) (WilsonBandFloor4D.free_read β t Y u _ W Z h))
  have hv (i) (hi : i < k) : FreeShell Y v (D i) := by
    refine ⟨?_,(hd.1 i hi).2⟩
    intro l hl
    simp [v,fasten,hd.2.1 i hi l hl,(hd.1 i hi).1 l hl]
  have h₁ : average β t Y v (fun Z ↦ outcome (p Z) k s) =
      average β t Y v (prefixWeight F k) := by
    have he : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    apply he.test
    intro W
    rw [split_output]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [p,f,trial,checkWall,v,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W,
        F,g,x,D]
  have h₂ : (fun i ↦ average β t Y u (F i)) = fun i ↦ component s i (q i) := by
    funext i
    unfold F component
    split
    · rfl
    split
    · rw [avg_sub β t hc u continuous_const (cg i),mean_on_fiber β t hc u _ 1 (fun _ ↦ rfl)]
      rfl
    exact mean_on_fiber β t hc u _ _ fun _ ↦ rfl
  have ht := product_comparison β t hc u v D k hd.1 hv hd.2.2 cf hf hr
  rw [h₁,split_output s k q]
  rwa [h₂] at ht

theorem atom_upper {x y C : ℝ} (hx : 0 ≤ x) (h : x ≤ Real.exp C * y) :
    atom x y ≤ C * x := by
  rcases hx.eq_or_lt with he|he
  · simp [← he,atom]
  have hy := pos_of_mul_pos_right (he.trans_le h) (Real.exp_pos _).le
  have hh := (Real.log_le_iff_le_exp (by positivity : 0 < x/y)).mpr
    ((div_le_iff₀ hy).mpr h)
  rw [Real.log_div he.ne' hy.ne'] at hh
  unfold atom
  linarith only [mul_le_mul_of_nonneg_right hh hx]

theorem mismatch_price (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k ρ) k) (V : Ω) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let p := fun Z i ↦ f i Z
    let q := fun i ↦ frozenMean β t Y u T a k ρ i V
    let m := fun i ↦ average β t Y v (fun Z ↦ outcome (p Z) k i)
    outputCost m (outcome q k) k ≤
      ∑ i ∈ Finset.range k, price β (WilsonFresh4D.sampled T a k ρ i) := by
  intro v f p q m
  have cg (i) : Continuous (fun Z ↦ outcome (p Z) k i) :=
    outcome_ct (trial_ct β t hc u T a k ρ) k i
  have hm (i) : m i ∈ I₁ := bounded_mean β t hc v (cg i)
    (fun _ ↦ outcome_range (fun _ ↦ accept_bounds _ _) _ _)
  have hx : ∑ i ∈ Finset.range (k+1), m i = 1 := by
    unfold m
    rw [← run_mean β t hc v cg]
    exact mean_on_fiber β t hc v _ 1 (fun _ ↦ total_mass _ _)
  have ht := Finset.sum_le_sum (s := Finset.range (k+1))
    fun i _ ↦ atom_upper (hm i).1 (output_ratio β t hc u T a k ρ hd V i)
  rw [← Finset.mul_sum,hx,mul_one] at ht
  exact ht

open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary)
open Aperanton.WilsonReturnBand4D (touches)

/-- Each boundary has at most four distinct links, also on a torus. -/
theorem multiplicity (D : ℕ → Finset L) (k : ℕ)
    (hd : ∀ i j, i < j → j < k → ∀ l ∈ D i, l ∉ D j) :
    (∑ i ∈ Finset.range k, (touches (D i)).card) ≤
      4 * ((Finset.range k).biUnion (fun i ↦ touches (D i))).card := by
  classical
  let F := (Finset.range k).biUnion (fun i ↦ touches (D i))
  let I := fun p ↦ (Finset.range k).filter (fun i ↦ p ∈ touches (D i))
  have h (p : Plaquette4D (cube4 M)) : (I p).card ≤ 4 := by
    have he (i) (hi : i ∈ I p) : ∃ l ∈ plaqBoundary p, l ∈ D i :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
    let : Nonempty L := ⟨(0,0)⟩
    choose! g hg hg' using he
    suffices (I p).card ≤ (plaqBoundary p).card from this.trans Finset.card_le_four
    refine Finset.card_le_card_of_injOn g (fun i hi ↦ hg i hi) ?_
    intro i hi j hj eq
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rcases lt_trichotomy i j with hh|hh|hh
    · exact False.elim (hd i j hh hj' _ (hg' i hi) (eq.symm ▸ hg' j hj))
    · exact hh
    exact False.elim (hd j i hh hi' _ (hg' j hj) (eq ▸ hg' i hi))
  have hh (i) (hi : i ∈ Finset.range k) :
      (touches (D i)).card = ∑ p ∈ F, if p ∈ touches (D i) then 1 else 0 := by
    have he : F.filter (fun p ↦ p ∈ touches (D i)) = touches (D i) := by
      ext p
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hp ↦ Finset.mem_biUnion.mpr ⟨i,hi,hp⟩)
    rw [← Finset.sum_filter,he]
    simp
  rw [Finset.sum_congr rfl hh,Finset.sum_comm,mul_comm]
  have hx := Finset.sum_le_sum (s := F) fun p _ ↦ h p
  simpa only [I,Finset.sum_const,smul_eq_mul,Finset.card_filter] using hx

/-- The terminal wall itself is also free. Use its closed radius,
without invoking a strict interior hypothesis. -/
theorem rim_buffer {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    {z : Λ} {u v : L → Option G} (hu : throughRadius z (4 * R / 5) u)
    (hv : throughRadius z (4 * R / 5) v) :
    buffered (· ∈ rim z R d) u v ∧
    (∀ l ∈ rim z R d, u l = none ∧
      ∀ y, y = z ∨ 4*R < torusInfDist M y z → R/2+2 < torusInfDist M y l.1) := by
  constructor
  · rintro p ⟨l,hl,h⟩ k hk
    have he := (rim_mem z R d l).mp h
    unfold radius Nat.dist at he
    have hm := face_dist p hl hk
    have h₁ := torusInfDist_triangle z l.1 k.1
    have h₂ : torusInfDist M z k.1 ≤ 4*R/5 := by omega
    rw [(hu k).mpr h₂,(hv k).mpr h₂]
  intro l h
  have he := (rim_mem z R d l).mp h
  unfold radius Nat.dist at he
  refine ⟨(hu l).mpr (by omega),?_⟩
  rintro y (rfl|hy)
  · omega
  have := torusInfDist_triangle y l.1 z
  rw [torusInfDist_symm M l.1 z] at this
  omega

omit [NeZero M] in
theorem consecutive {Y : Ω → ℝ} {u : L → Option G} (T : ℕ → Finset L) (a k : ℕ)
    (hf : ∀ i ≤ a + k, FreeShell Y u (T i))
    (hd : ∀ i j, i < j → j ≤ a + k → ∀ l ∈ T j, l ∉ T i) :
    separate Y u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k := by
  have hs (i) (hi : i < k) : WilsonFresh4D.sampled T a k Nat.succ i = T (a+(i+1)) := by
    rw [WilsonFresh4D.sampled,min_eq_right (show i.succ ≤ k by omega)]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [hs i hi]
    exact hf _ (by omega)
  · intro i hi
    rw [hs i hi]
    exact hd _ _ (by omega) (by omega)
  intro i j hij hj
  rw [hs i (hij.trans hj),hs j hj]
  intro l h h'
  exact hd (a+(i+1)) (a+(j+1)) (by omega) (by omega) l h' h

set_option maxHeartbeats 1000000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- The reference comparison applies through the last radius under
the full source and separately under every pinned mixed source. -/
theorem both_separate (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k : ℕ) (hk : a + k ≤ R / 32)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    let OK := fun (Z : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) ↦
      separate Z u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k
    OK Y blank (joined x R) ∧
    ∀ j, ∀ u v : L → Option G, throughRadius (x j) (4 * R / 5) u →
      throughRadius (x j) (4 * R / 5) v →
      OK (mixed β Y u v) u (rim (x j) R) := by
  intro Y OK
  constructor
  · refine consecutive _ _ _ ?_ (fun _ _ h hd ↦ (joint_bridge β hr c b σ x sep h (hd.trans hk)).1)
    intro i hi
    refine ⟨fun _ _ ↦ rfl,?_⟩
    apply outside_fixed (· ∈ joined x R i)
    intro l h
    obtain ⟨j,_,he⟩ := Finset.mem_biUnion.mp h
    refine (both_miss β R c b σ x l ?_).2
    have hh := (rim_buffer hr (hi.trans hk) (cover (x j) R 1) (cover (x j) R 1)).2 l he
    intro r
    by_cases eq : r = j
    · exact hh.2 (x r) (.inl (congrArg x eq))
    exact hh.2 (x r) (.inr (sep r j eq))
  intro j u v hu hv
  refine consecutive _ _ _ ?_ (fun _ _ h hd ↦
    (held_bridge β hr c (b j) (σ j) (x j) hu hv h (hd.trans hk)).1)
  intro i hi
  obtain ⟨h₂,h₃⟩ := rim_buffer hr (hi.trans hk) hu hv
  refine ⟨fun l h ↦ (h₃ l h).1,?_⟩
  intro U W h
  apply buffered_miss β R c b σ x h₂ _ U W h
  intro l hl m
  by_cases eq : m = j
  · exact (h₃ l hl).2 (x m) (.inl (congrArg x eq))
  exact (h₃ l hl).2 (x m) (.inr (sep m j eq))

/-! ## A charge on the anchor, with a uniform survival threshold -/

def surplus (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :=
  let C := envelope β t Y u T a k
  let Z := rest β t w p l Y u T R e a k B ρ
  let x := wallSignal β t Y u (T a) V
  max 0 (redraw β t Y (T a) u Z V - p * (C + x^2) / 32)

theorem rest_cap (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (V : Ω) :
    rest β t w p l Y u T R e a k B ρ V ≤ p * wallSignal β t Y u (T a) V ^ 2 *
      prefixWeight (trial β t Y u T a k ρ) k V := by
  let U := low β t w p l Y u T R e a k V
  let Z := rest β t w p l Y u T R e a k B ρ V
  have h₀ : 0 ≤ U := le_max_left _ _
  have hu : Z ≤ U := max_le h₀ (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) h₀)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (risk_nonneg β t hc u T a k B ρ V)))))
  rcases (show 0 ≤ Z from le_max_left _ _).eq_or_lt with he|he
  · exact he.ge.trans (mul_nonneg (mul_nonneg hp.1 (sq_nonneg _))
      (prefix_bounds (f := trial β t Y u T a k ρ) (fun _ _ ↦ accept_bounds _ _) k V).1)
  let F := pathAt β t Y u T a V
  have ht := low_le β t Y u T R e a k hw hw' hp hl V
  have hh : 2 < common F k := sub_pos.mp
    ((lt_max_iff.mp (pos_of_mul_pos_right ((he.trans_le hu).trans_le ht) hp.1)).resolve_left
      (lt_irrefl _))
  have hx : 2 < F 0 ^ 2 - 4 * excursion F k :=
    (lt_max_iff.mp hh).resolve_left (by norm_num)
  have hf : prefixWeight (trial β t Y u T a k ρ) k V = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    change accept (F 0) (F (min k (ρ i))) = 1
    exact accept_of_margin (by linarith only [hx,excursion_ge F (min_le_left k (ρ i))])
  rw [hf,mul_one]
  refine (hu.trans ht).trans (mul_le_mul_of_nonneg_left (max_le (sq_nonneg _) ?_) hp.1)
  have hn : 0 ≤ excursion F k := by unfold excursion; positivity
  exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans
    (max_le (sq_nonneg _) (sub_le_self _ (mul_nonneg (by norm_num) hn)))

theorem rest_ct (β w p l : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    regular (fun t ↦ rest β t w p l Y u T R e a k B ρ) := by
  have ca := low_regular β w p l hc u T R e a k
  have cb := risk_regular β hc u T a k B ρ
  unfold regular at *
  exact continuous_const.max (ca.sub ((continuous_const.mul ca).mul (cb.rexp.sub continuous_const)))

theorem survival_ratio {s r : ℝ} {k : ℕ} (hk : 0 < k) (hs : s ∈ I₁) (hs' : 1 / 32 < s)
    (hr : 0 < r) (hr' : r ≤ Real.exp (-(k : ℝ) / 129)) :
    (k:ℝ)/4128 - Real.log 2 ≤ bern s r := by
  have hr₁ : r < 1 := hr'.trans_lt (Real.exp_lt_one_iff.mpr (by
    have h : 0 < (k:ℝ) := by exact_mod_cast hk
    linarith only [h]))
  have h₀ := sub_pos.mpr hr₁
  rw [bern_eq hs (fun _ ↦ hr) (fun _ ↦ h₀)]
  have hi := (Real.log_le_iff_le_exp hr).mpr hr'
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2)
    (Real.log_nonpos h₀.le (sub_le_self _ hr.le))
  linarith only [(negEntropy_range hs).1,hn,mul_le_mul_of_nonneg_left hi hs.1,
    mul_le_mul_of_nonneg_right hs'.le (Nat.cast_nonneg (α := ℝ) k)]

set_option maxHeartbeats 1400000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- On the part still unpaid the reference no-failure probability is
exponentially small while actual conditional survival exceeds 1/32.
This lower bound uses the exact frozen probabilities, regardless of
whether the wall product comparison applies. -/
theorem obstruction (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (hk : 0 < k) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (U : Ω) (h : 0 < surplus β t w p l Y u T R e a k B ρ (fill u U)) :
    let V := fill u U
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let s := average β t Y v (prefixWeight f k)
    let q := fun i ↦ frozenMean β t Y u T a k ρ i V
    let r := through q k
    1/32 < s ∧ s ≤ 1 ∧ (∀ i, q i < 128/129) ∧ 0 < r ∧ r ≤ Real.exp (-(k:ℝ)/129) ∧
      (k:ℝ)/4128 - Real.log 2 ≤ bern s r := by
  intro V v f s q r
  let x := wallSignal β t Y u (T a) V
  let C := envelope β t Y u T a k
  let Z := rest β t w p l Y u T R e a k B ρ
  have hC : 0 ≤ C :=
    (wall_nonneg β t hc u _).trans (energy_envelope β t hc u T a (k := k) (Nat.zero_le k))
  have he : p * (C + x^2) / 32 < average β t Y v Z :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have cz := regular_section (rest_ct β w p l hc u T R e a k B ρ) ht
  change Continuous Z at cz
  have cf : Continuous (prefixWeight f k) := prefix_ct (trial_ct β t hc u T a k ρ) k
  have hs : s ∈ I₁ := bounded_mean β t hc v cf
    (prefix_bounds (fun _ _ ↦ accept_bounds _ _) k)
  have h₁ : average β t Y v Z ≤ p * x^2 * s := by
    let G₀ := fun W ↦ p * wallSignal β t Y u (T a) W ^ 2 * prefixWeight f k W
    have cg : Continuous G₀ :=
      (continuous_const.mul ((wallSignal_cont β t hc u _).pow 2)).mul cf
    refine (ordered_mean β t hc v cz cg
      (rest_cap β t hc u T R e a k B ρ hw hw' hp hl)).trans_eq ?_
    unfold s
    rw [← expectation_scale β t hc v cf]
    have eq : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    apply eq.test
    intro W
    simp only [G₀,v,x,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W]
  have h₂ : p * (C+x^2) / 32 < p * x^2 * s := he.trans_le h₁
  have hs' : 1/32 < s := by
    apply lt_of_mul_lt_mul_left _ (mul_nonneg hp.1 (sq_nonneg x))
    linarith only [h₂,mul_nonneg hp.1 hC]
  have hx : C < 32 * x^2 := by
    apply lt_of_mul_lt_mul_left _ hp.1
    linarith only [h₂,mul_le_of_le_one_right (mul_nonneg hp.1 (sq_nonneg x)) hs.2,
      mul_nonneg hp.1 (sq_nonneg x)]
  have hq (i) : q i < 128/129 := by
    let D := WilsonFresh4D.sampled T a k ρ i
    let E := wallEnergy β t Y u D
    have hE : E < 32 * x^2 :=
      (energy_envelope β t hc u T a (min_le_left k (ρ i))).trans_lt hx
    have hn : 0 ≤ E := wall_nonneg β t hc u _
    have h₀ := mean_comparison β t hc u (Finset.Subset.refl (T a)) D V
    dsimp only at h₀
    rw [frozen β t Y u (Finset.Subset.refl (T a)),sub_add_sub_cancel] at h₀
    change x^2 ≤ (x^2 + 4*E) * (1-q i) at h₀
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ x^2+4*E by positivity)
    linarith only [h₀,hE]
  have hr : 0 < r := by
    have hh := (first_information β t hc u T a k B ρ U).2.1 k
    simp only [outcome,lt_self_iff_false,ite_false] at hh
    exact hh (lt_trans (by norm_num : (0:ℝ) < 1/32) hs')
  have hr' : r ≤ Real.exp (-(k:ℝ)/129) := by
    calc
      _ ≤ ∏ _i ∈ Finset.range k, Real.exp (-(1:ℝ)/129) :=
        Finset.prod_le_prod₀ (fun i _ ↦ (anchor_law β t hc u T a k ρ i U).1.1)
          fun i _ ↦ by linarith only [hq i,Real.add_one_le_exp (-(1:ℝ)/129)]
      _ = _ := by
        rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul]
        congr 1
        ring
  exact ⟨hs',hs.2,hq,hr,hr',survival_ratio hk hs hs' hr hr'⟩

/-! ## Normalized partition densities on sampled links -/

def volumeMean (F : Ω → ℝ) := average 0 0 (fun _ ↦ 0) blank F

def rho (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (V : Ω) :=
  wilsonBoltzmann4D χ β (fill u V) * PinnedHeadTest4D.tilt Y t (fill u V) /
    parent β u (PinnedHeadTest4D.tilt Y t)

def marginal (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (D : Finset L) :=
  redraw 0 0 (fun _ ↦ 0) D blank (rho β t Y u)

theorem rho_ct (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) :
    Continuous (rho β t Y u) :=
  (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul
    (tilt_cont t hc)).comp (pin_field u)).div_const _

theorem marginal_ct (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (D : Finset L) : Continuous (marginal β t Y u D) :=
  redraw_cont 0 0 continuous_const (rho_ct β t hc u) D blank

theorem marginal_read (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (D : Finset L) :
    Reads D (marginal β t Y u D) := by
  intro V W h
  have he : fasten D blank V = fasten D blank W := by
    funext l
    by_cases hl : l ∈ D
    · simp [fasten,hl,h l hl]
    simp [fasten,hl]
  unfold marginal redraw
  rw [he]

/-- Both normalizers are visible. The numerator integrates all the
links outside D, with the original pins retained. -/
theorem marginal_formula (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (D : Finset L) (hu : ∀ l ∈ D, u l = none) (V : Ω) :
    marginal β t Y u D V =
      parent β (fasten D u V) (PinnedHeadTest4D.tilt Y t) /
        parent β u (PinnedHeadTest4D.tilt Y t) := by
  have he (W) : fill u (fill (fasten D blank V) W) = fill (fasten D u V) W := by
    funext l
    by_cases hl : l ∈ D
    · simp [fill,fasten,hl,hu l hl]
    simp [fill,fasten,blank,hl]
  unfold marginal redraw
  rw [haar_formula]
  unfold rho
  simp_rw [he]
  rw [integral_div]
  rfl

theorem marginal_pos (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (D : Finset L) (V : Ω) : 0 < marginal β t Y u D V := by
  unfold marginal redraw
  rw [haar_formula]
  exact ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D.integral_pos_cont
    ((rho_ct β t hc u).comp (pin_field _)) fun _ ↦
      div_pos (mul_pos (wilsonBoltzmann4D_pos _ _ _) (Real.exp_pos _)) (denominator_pos β t hc u)

theorem marginal_test (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (D : Finset L) (hu : ∀ l ∈ D, u l = none)
    (cf : Continuous f) (hf : Reads D f) :
    volumeMean (fun V ↦ marginal β t Y u D V * f V) = average β t Y u f := by
  have h : redraw 0 0 (fun _ ↦ 0) D blank f = f := funext fun V ↦
    mean_on_fiber 0 0 continuous_const _ _ _ fun W ↦ hf _ _ fun l hl ↦ by simp [fill,fasten,hl]
  change pairing 0 0 (fun _ ↦ 0) blank (marginal β t Y u D) f = _
  rw [marginal,WilsonReturnBand4D.redraw_symmetric 0 0 continuous_const blank
    (rho_ct β t hc u) cf,h,pairing,haar_formula]
  have he (V : Ω) : fill blank V = V := by funext l; simp [fill,blank]
  simp_rw [he]
  unfold rho average meanAt parent
  rw [← integral_div]
  apply integral_congr_ae
  refine .of_forall fun V ↦ ?_
  dsimp only
  rw [hf V (fill u V) (fun l hl ↦ by simp [fill,hu l hl])]
  exact (div_mul_eq_mul_div _ _ _).trans (congrArg (· / _) (mul_assoc _ _ _))

theorem reference_product (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (D : ℕ → Finset L) (k : ℕ)
    (hu : ∀ i < k, ∀ l ∈ D i, u l = none)
    (hd : ∀ i j, i < j → j < k → ∀ l ∈ D i, l ∉ D j)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (hr : ∀ i, Reads (D i) (f i)) :
    volumeMean (fun V ↦ (∏ i ∈ Finset.range k, marginal β t Y u (D i) V) *
      prefixWeight f k V) = through (fun i ↦ average β t Y u (f i)) k := by
  let g := fun i V ↦ marginal β t Y u (D i) V * f i V
  have cg (i) : Continuous (g i) := (marginal_ct β t hc u _).mul (cf i)
  have hg (i) : Reads (D i) (g i) := fun V W h ↦
    congrArg₂ (· * ·) (marginal_read β t Y u _ V W h) (hr i V W h)
  have he : (fun V ↦ (∏ i ∈ Finset.range k, marginal β t Y u (D i) V) *
      prefixWeight f k V) = prefixWeight g k :=
    funext fun _ ↦ (Finset.prod_mul_distrib).symm
  rw [he]
  clear he
  induction k with
  | zero =>
    simp only [through,Finset.range_zero,Finset.prod_empty]
    exact mean_on_fiber 0 0 continuous_const blank _ _ fun _ ↦ rfl
  | succ k ih =>
    have hi := ih (fun i h ↦ hu i (by omega)) (fun i j h h' ↦ hd i j h (by omega))
    let A := prefixWeight g k
    have ca : Continuous A := prefix_ct cg k
    have hf : known blank (D k) (g k) := fun V W ↦ hg k _ _ fun l hl ↦ by simp [fill,fasten,hl]
    have ha : redraw 0 0 (fun _ ↦ 0) (D k) blank A = fun _ ↦ volumeMean A := by
      rw [WilsonReturnBand4D.forget blank _ (D k) (g := A) (by
        intro V W h
        exact Finset.prod_congr rfl fun j hj ↦ hg j _ _ fun l hl ↦
          h l (hd j k (Finset.mem_range.mp hj) (Nat.lt_succ_self k) l hl)),Finset.sdiff_self]
      funext V
      unfold redraw volumeMean
      rw [show fasten ∅ blank V = blank by funext l; simp [fasten]]
    have hh : volumeMean (prefixWeight g (k+1)) =
        pairing 0 0 (fun _ ↦ 0) blank (g k) A := by
      apply congrArg (average 0 0 (fun _ ↦ 0) blank)
      funext V
      exact (Finset.prod_range_succ _ _).trans (mul_comm _ _)
    rw [hh,← pull 0 0 continuous_const blank (D k) (cg k) ca hf,ha,through_step]
    have h₁ : volumeMean (g k) = average β t Y u (f k) :=
      marginal_test β t hc u _ (hu k (Nat.lt_succ_self k)) (cf k) (hr k)
    rw [← hi,← h₁,WilsonWallNeighborhood4D.flip,pairing]
    exact expectation_scale 0 0 continuous_const blank (cg k) _

def contrast (P Q : Ω → ℝ) (V : Ω) := Real.log (P V) - Real.log (Q V)

def pathMoment (F Q g : Ω → ℝ) (s : ℝ) :=
  maskedMass 0 blank F Set.univ (fun V ↦ Q V * g V) s

def pathVar (F Q : Ω → ℝ) (s : ℝ) :=
  let Z := pathMoment F Q (fun _ ↦ 1) s
  pathMoment F Q (fun V ↦ F V * F V) s / Z - (pathMoment F Q F s / Z)^2

theorem moment_formula (F Q g : Ω → ℝ) (s : ℝ) :
    pathMoment F Q g s = volumeMean (fun V ↦ Real.exp (s*F V) * (Q V * g V)) := by
  unfold pathMoment maskedMass volumeMean average meanAt
  simp [parent,Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,PinnedHeadTest4D.tilt]


theorem moment_deriv {F Q g : Ω → ℝ} (cf : Continuous F) (cq : Continuous Q)
    (cg : Continuous g) (s : ℝ) :
    HasDerivAt (pathMoment F Q g) (pathMoment F Q (fun V ↦ g V * F V) s) s := by
  have h := mask_deriv 0 blank (f := fun V ↦ Q V * g V) cf (cq.mul cg) MeasurableSet.univ s
  simp only [mul_assoc] at h
  exact h

set_option maxHeartbeats 1200000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- Interpolation uses a separate parameter from the physical tilt.
The base density is the full product of effective marginals. -/
theorem interpolate {P Q : Ω → ℝ} (cp : Continuous P) (cq : Continuous Q)
    (hp : ∀ V, 0 < P V) (hq : ∀ V, 0 < Q V)
    (h₀ : volumeMean P = 1) (h₁ : volumeMean Q = 1) :
    let F := contrast P Q
    (∫ s in (0:ℝ)..1, s * pathVar F Q s) = volumeMean (fun V ↦ P V * F V) := by
  intro F
  have cf : Continuous F := (cp.log (fun V ↦ (hp V).ne')).sub (cq.log (fun V ↦ (hq V).ne'))
  let Z := pathMoment F Q (fun _ ↦ 1)
  let A := pathMoment F Q F
  let B := pathMoment F Q (fun V ↦ F V * F V)
  have hz (s) : 0 < Z s := by
    unfold Z
    rw [moment_formula,volumeMean,haar_formula]
    apply ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D.integral_pos_cont
      ((((continuous_const.mul cf).rexp).mul (cq.mul continuous_const)).comp (pin_field blank))
    exact fun _ ↦ mul_pos (Real.exp_pos _) (mul_pos (hq _) zero_lt_one)
  have dz (s) : HasDerivAt Z (A s) s := by
    simpa only [one_mul] using moment_deriv cf cq
      (show Continuous (fun _ : Ω ↦ (1:ℝ)) from continuous_const) s
  have da (s) : HasDerivAt A (B s) s := moment_deriv cf cq cf s
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun s ↦ (dz s).continuousAt
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun s ↦ (da s).continuousAt
  have cb : Continuous B := continuous_iff_continuousAt.mpr fun s ↦
    (moment_deriv cf cq (cf.mul cf) s).continuousAt
  have c : Continuous (fun s ↦ s * pathVar F Q s) := continuous_id'.mul
    ((cb.div cz fun s ↦ (hz s).ne').sub ((ca.div cz fun s ↦ (hz s).ne').pow 2))
  have h (s : ℝ) : HasDerivAt (fun r ↦ r * (A r / Z r) - Real.log (Z r))
      (s * pathVar F Q s) s := by
    refine (((hasDerivAt_id' s).mul ((da s).div (dz s) (hz s).ne')).sub
      ((dz s).log (hz s).ne')).congr_deriv ?_
    change 1 * (A s / Z s) + s * ((B s * Z s - A s * A s) / Z s ^ 2) -
      A s / Z s = s * (B s / Z s - (A s / Z s)^2)
    have ne := (hz s).ne'
    field_simp
    ring
  have hm (g : Ω → ℝ) : pathMoment F Q g 1 = volumeMean (fun V ↦ P V * g V) := by
    rw [moment_formula]
    apply congrArg volumeMean
    funext V
    rw [one_mul,show F V = Real.log (P V) - Real.log (Q V) from rfl,Real.exp_sub,
      Real.exp_log (hp V),
      Real.exp_log (hq V)]
    field_simp [(hq V).ne']
  have he : Z 0 = 1 := by unfold Z; rw [moment_formula]; simpa using h₁
  have he' : Z 1 = 1 := by unfold Z; rw [hm]; simpa using h₀
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
    (c.intervalIntegrable _ _),he,he',Real.log_one,zero_mul,one_mul,
    div_one,sub_zero,sub_zero,sub_zero]
  exact hm F

theorem output_dual {p q f : ℝ} (hp : 0 < p) (hq : 0 < q) (hf : f ∈ I₁) (b : ℝ) :
    b * (p*f) + p ≤ p * (Real.log p - Real.log q) + q + Real.exp b * (q*f) := by
  have h (z : ℝ) : p * (z + Real.log q - Real.log p + 1) ≤ Real.exp z * q := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z + Real.log q - Real.log p)) hp.le
    rw [Real.exp_sub,Real.exp_add,Real.exp_log hq,Real.exp_log hp,mul_div_cancel₀ _ hp.ne'] at ht
    exact ht
  have h₀ := h 0
  rw [Real.exp_zero,one_mul] at h₀
  linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hf.2),
    mul_le_mul_of_nonneg_right (h b) hf.1,mul_nonneg hq.le hf.1]

theorem variance_floor {P Q f : Ω → ℝ} (cp : Continuous P) (cq : Continuous Q)
    (hp : ∀ V, 0 < P V) (hq : ∀ V, 0 < Q V)
    (h₀ : volumeMean P = 1) (h₁ : volumeMean Q = 1)
    (cf : Continuous f) (hf : ∀ V, f V ∈ I₁) {k : ℕ}
    (hs : 1 / 32 < volumeMean (fun V ↦ P V * f V))
    (hr : volumeMean (fun V ↦ Q V * f V) ≤ Real.exp (-(k : ℝ) / 129)) :
    (k:ℝ)/4128 - 1 ≤ ∫ s in (0:ℝ)..1, s * pathVar (contrast P Q) Q s := by
  let b := (k:ℝ)/129
  let F := contrast P Q
  have cF : Continuous F := (cp.log (fun V ↦ (hp V).ne')).sub (cq.log (fun V ↦ (hq V).ne'))
  have h := ordered_mean 0 0 (Y := fun _ : Ω ↦ 0) continuous_const blank
    (f := fun V ↦ b * (P V * f V) + P V)
    (g := fun V ↦ P V * F V + Q V + Real.exp b * (Q V * f V))
    ((continuous_const.mul (cp.mul cf)).add cp)
    (((cp.mul cF).add cq).add (continuous_const.mul (cq.mul cf)))
    fun V ↦ output_dual (hp V) (hq V) (hf V) b
  erw [expectation_add 0 0 continuous_const blank (continuous_const.mul (cp.mul cf)) cp,
    expectation_add 0 0 continuous_const blank ((cp.mul cF).add cq)
      (continuous_const.mul (cq.mul cf)),
    expectation_add 0 0 continuous_const blank (cp.mul cF) cq,
    expectation_scale 0 0 continuous_const blank (cp.mul cf),
    expectation_scale 0 0 continuous_const blank (cq.mul cf)] at h
  have he := mul_le_mul_of_nonneg_left hr (Real.exp_pos b).le
  rw [← Real.exp_add,show b + -(k:ℝ)/129 = 0 by unfold b; ring,Real.exp_zero] at he
  have hi := mul_le_mul_of_nonneg_left hs.le (show 0 ≤ b by unfold b; positivity)
  rw [interpolate cp cq hp hq h₀ h₁]
  change (k:ℝ)/4128 - 1 ≤ volumeMean (fun V ↦ P V * F V)
  unfold volumeMean at *
  rw [h₀,h₁] at h
  unfold b at *
  change (k:ℝ)/129 * average 0 0 (fun _ ↦ 0) blank (fun V ↦ P V * f V) + 1 ≤
    average 0 0 (fun _ ↦ 0) blank (fun V ↦ P V * F V) + 1 +
      Real.exp ((k:ℝ)/129) * average 0 0 (fun _ ↦ 0) blank (fun V ↦ Q V * f V) at h
  linarith only [h,he,hi]

def allD (D : ℕ → Finset L) (k : ℕ) := (Finset.range k).biUnion D
def productLaw (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (D : ℕ → Finset L)
    (k : ℕ) (V : Ω) := ∏ i ∈ Finset.range k, marginal β t Y u (D i) V

omit [NeZero M] in
theorem separate_free {Y : Ω → ℝ} {u : L → Option G} {A : Finset L}
    {D : ℕ → Finset L} {k : ℕ} (hd : separate Y u A D k) (V : Ω) :
    ∀ l ∈ allD D k, fasten A u V l = none := by
  intro l hl
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hl
  have he := Finset.mem_range.mp hi
  simp [fasten,hd.2.1 i he l h,(hd.1 i he).1 l h]

theorem reference_density (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {A : Finset L} {D : ℕ → Finset L} {k : ℕ}
    (hd : separate Y u A D k) (V : Ω) :
    let P := marginal β t Y (fasten A u V) (allD D k)
    let Q := productLaw β t Y u D k
    volumeMean P = 1 ∧ volumeMean Q = 1 ∧
    (∀ W, 0 < P W ∧ 0 < Q W) ∧
    ∀ W, contrast P Q W =
      Real.log (parent β (fasten (allD D k) (fasten A u V) W) (PinnedHeadTest4D.tilt Y t)) -
      Real.log (parent β (fasten A u V) (PinnedHeadTest4D.tilt Y t)) -
      ∑ i ∈ Finset.range k,
        (Real.log (parent β (fasten (D i) u W) (PinnedHeadTest4D.tilt Y t)) -
          Real.log (parent β u (PinnedHeadTest4D.tilt Y t))) := by
  intro P Q
  have hf := separate_free hd V
  have hu (i) (hi : i < k) := (hd.1 i hi).1
  have h (w : L → Option G) := mean_on_fiber β t hc w (fun _ ↦ 1) 1 (fun _ ↦ rfl)
  refine ⟨?_,?_,fun W ↦ ⟨marginal_pos β t hc _ _ W,
    Finset.prod_pos (fun i _ ↦ marginal_pos β t hc _ _ W)⟩,?_⟩
  · simpa only [P,mul_one,h] using marginal_test β t hc _ _ hf (f := fun _ ↦ 1)
      continuous_const (fun _ _ _ ↦ rfl)
  · change volumeMean (fun W ↦ ∏ i ∈ Finset.range k, marginal β t Y u (D i) W) = 1
    simpa [through,prefixWeight,h] using
      reference_product β t hc u D k hu hd.2.2 (f := fun _ _ ↦ 1)
        (fun _ ↦ continuous_const) (fun _ _ _ _ ↦ rfl)
  intro W
  unfold contrast P Q productLaw
  rw [marginal_formula β t Y _ _ hf,Real.log_div (denominator_pos β t hc _).ne'
    (denominator_pos β t hc _).ne',Real.log_prod (fun _ _ ↦ (marginal_pos β t hc _ _ W).ne')]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [marginal_formula β t Y u _ (hu i (Finset.mem_range.mp hi)),Real.log_div
    (denominator_pos β t hc _).ne' (denominator_pos β t hc _).ne']

set_option maxHeartbeats 1600000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- A lower bound for the full variance integral, with every signed
cross covariance left in it. It is conditional on a positive surplus,
not an assertion that those anchors have large mass. -/
theorem interface_floor (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (hk : 0 < k) (B : Finset L) (ρ : ℕ → ℕ)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k ρ) k)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (U : Ω) (h : 0 < surplus β t w p l Y u T R e a k B ρ (fill u U)) :
    let V := fill u U
    let v := fasten (T a) u V
    let D := WilsonFresh4D.sampled T a k ρ
    let P := marginal β t Y v (allD D k)
    let Q := productLaw β t Y u D k
    (k:ℝ)/4128 - 1 ≤ ∫ s in (0:ℝ)..1, s * pathVar (contrast P Q) Q s := by
  intro V v D P Q
  let x := wallSignal β t Y u (T a) V
  let g := fun i W ↦ accept x (wallSignal β t Y u (D i) W)
  let f := prefixWeight g k
  have cg (i) : Continuous (g i) := accept_ct continuous_const (wallSignal_cont β t hc u _)
  have hr (i) : Reads (D i) (g i) := fun W Z h' ↦
    congrArg (accept x) (WilsonBandFloor4D.free_read β t Y u _ W Z h')
  have hf : Reads (allD D k) f := by
    intro W Z e'
    exact Finset.prod_congr rfl fun i hi ↦ hr i W Z fun l hl' ↦
      e' l (Finset.mem_biUnion.mpr ⟨i,hi,hl'⟩)
  have cP : Continuous P := marginal_ct β t hc v _
  have cQ : Continuous Q := continuous_finsetProd _ fun i _ ↦ marginal_ct β t hc u _
  obtain ⟨nP,nQ,hp',_⟩ := reference_density β t hc hd V
  have hh := obstruction β t hc u T R e a k hk B ρ hw hw' hp hl ht U h
  apply variance_floor cP cQ (fun W ↦ (hp' W).1) (fun W ↦ (hp' W).2) nP nQ (prefix_ct cg k)
    (prefix_bounds (fun _ _ ↦ accept_bounds _ _) k)
  · have he := marginal_test β t hc v _ (separate_free hd V) (prefix_ct cg k) hf
    rw [he]
    refine hh.1.trans_eq ?_
    have eq : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
    apply eq.test
    intro W
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [trial,checkWall,v,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W,
      g,x,D]
  exact (reference_product β t hc u D k (fun i hi ↦ (hd.1 i hi).1) hd.2.2 cg hr).trans_le
    hh.2.2.2.2.1


def surplusSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p L₀ : ℝ) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :=
  ∫ t in (0 : ℝ)..w, S.indicator (fun s ↦ average β s Y u (surplus β s w p L₀ Y u T R e a k B ρ)) t

set_option maxHeartbeats 1200000 in
-- Charge the projected difference on the common masked interval.
theorem slice_surplus (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) :
    let Q := restSlice β Y u T S w p l R e a k B ρ
    let P := surplusSlice β Y u T S w p l R e a k B ρ
    0 ≤ P ∧ P ≤ Q ∧ 16 * (Q-P) ≤
      p * (2 * commonSlice β Y u T S w a k + tariffSlice β Y u T S w a k) := by
  let U := fun t ↦ low β t w p l Y u T R e a k
  let Z := fun t ↦ rest β t w p l Y u T R e a k B ρ
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  let W := S.indicator (fun t ↦ tariffAt β t Y u T a k)
  let P := fun t ↦ surplus β t w p l Y u T R e a k B ρ
  let D := S.indicator (fun t ↦ commonAt β t Y u T a k)
  have ca : regular U := low_regular β w p l hc u T R e a k
  have cb := risk_regular β hc u T a k B ρ
  unfold regular at ca cb
  have cc : Continuous (fun z : I₁ × Ω ↦ Z z.1 z.2) :=
    continuous_const.max (ca.sub ((continuous_const.mul ca).mul (cb.rexp.sub continuous_const)))
  have cr := regular_read β hc u (T a) (rest_ct β w p l hc u T R e a k B ρ)
  have cx : regular (fun t ↦ wallSignal β t Y u (T a)) :=
    signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd
  unfold regular at cr cx
  have cp : Continuous (fun z : I₁ × Ω ↦ P z.1 z.2) :=
    continuous_const.max (cr.sub ((continuous_const.mul
      (((envelope_ct β hc u T a k).comp continuous_fst).add (cx.pow 2))).div_const _))
  have it (g : ℝ → Ω → ℝ) (cg : Continuous (fun z : I₁ × Ω ↦ g z.1 z.2)) :
      IntervalIntegrable (test g) volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V) cg
  have hwc : IntervalIntegrable W volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (tariff_time β hc u T a k))
  have hd : IntervalIntegrable D volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (common_time β hc u T a k))
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 w) :
      0 ≤ test P t ∧ test P t ≤ test Z t ∧
      16 * (test Z t - test P t) ≤ p * (2 * D t + W t) := by
    by_cases h : t ∈ S
    · simp only [test,D,W,Set.indicator_of_mem h]
      have ht₀ : t ∈ I₁ := ⟨ht.1,ht.2.trans hw'⟩
      have cP := regular_section (f := P) cp ht₀
      have cZ := regular_section (f := Z) cc ht₀
      let C := envelope β t Y u T a k
      let X := wallSignal β t Y u (T a)
      let A := redraw β t Y (T a) u (Z t)
      have ce₀ := energy_envelope β t hc u T a (k := k) (Nat.zero_le k)
      rw [Nat.add_zero] at ce₀
      have hn : 0 ≤ C := (wall_nonneg β t hc u (T a)).trans ce₀
      have cA : Continuous A := redraw_cont β t hc cZ _ _
      have cX : Continuous X := wallSignal_cont β t hc u _
      have ha₀ (V) : 0 ≤ A V := by
        have he := ordered_mean β t hc (fasten (T a) u V) (f := fun _ ↦ 0)
          continuous_const cZ (fun _ ↦ le_max_left _ _)
        rw [mean_on_fiber β t hc _ _ 0 (fun _ ↦ rfl)] at he
        exact he
      have h₁ := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const cP
        (fun V ↦ le_max_left _ _)
      rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at h₁
      have h₂ := ordered_mean β t hc u cP cA (fun V ↦ max_le (ha₀ V)
        (sub_le_self _ (div_nonneg (mul_nonneg hp.1 (add_nonneg hn (sq_nonneg _))) (by norm_num))))
      have h₃ := ordered_mean β t hc u (f := fun V ↦ A V - P t V)
        (g := fun V ↦ p/32 * (C + X V ^ 2))
        (cA.sub cP) (continuous_const.mul (continuous_const.add (cX.pow 2))) (fun V ↦ by
          rw [show p/32 * (C + X V ^ 2) = p * (C + X V ^ 2) / 32 by ring]
          exact sub_le_comm.mpr (le_max_right _ _))
      have ea : average β t Y u A = average β t Y u (Z t) := move_through β t hc cZ u _
      rw [ea] at h₂
      erw [avg_sub β t hc u cA cP,ea,expectation_scale β t hc u
        (continuous_const.add (cX.pow 2)),expectation_add β t hc u continuous_const (cX.pow 2),
        mean_on_fiber β t hc u (fun _ ↦ C) C (fun _ ↦ rfl)] at h₃
      refine ⟨h₁,h₂,?_⟩
      change 16 * (average β t Y u (Z t) - average β t Y u (P t)) ≤ p * C
      change _ ≤ p/32 * (C + wallEnergy β t Y u (T a)) at h₃
      linarith only [h₃,mul_le_mul_of_nonneg_left ce₀ hp.1]
    simp [test,D,W,Set.indicator_of_notMem h]
  change 0 ≤ (∫ t in (0:ℝ)..w, test P t) ∧
    (∫ t in (0:ℝ)..w, test P t) ≤ (∫ t in (0:ℝ)..w, test Z t) ∧
    16 * ((∫ t in (0:ℝ)..w, test Z t) - (∫ t in (0:ℝ)..w, test P t)) ≤
      p * (2 * (∫ t in (0:ℝ)..w, D t) + (∫ t in (0:ℝ)..w, W t))
  refine ⟨intervalIntegral.integral_nonneg hw.le (fun t h ↦ (hh t h).1),
    intervalIntegral.integral_mono_on hw.le (it P cp) (it Z cc) (fun t h ↦ (hh t h).2.1),?_⟩
  rw [← intervalIntegral.integral_sub (it Z cc) (it P cp),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hd.const_mul 2) hwc,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hw.le (((it Z cc).sub (it P cp)).const_mul _)
    (((hd.const_mul _).add hwc).const_mul _) (fun t h ↦ (hh t h).2.2)

def surplusTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ surplusSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) R (4 * D + J) (i*D+j*k) k
      (B i j) (ρ i j)) (rounds R)

theorem five_surplus (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :
    let F := restTotal β q R Y u T D J z B ρ
    let Z := surplusTotal β q R Y u T D J z B ρ
    0 ≤ Z ∧ Z ≤ F ∧ 16 * (F-Z) ≤
      2 * kept β q R Y u T D J + paid β q R Y u T D J := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let F := fun i j ↦ restSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
    (B i j) (ρ i j)
  let Z := fun i j ↦ surplusSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
    (B i j) (ρ i j)
  let C := fun i j ↦ commonSlice β Y u T S (w i) (i*D+j*k) k
  let E := fun i j ↦ tariffSlice β Y u T S (w i) (i*D+j*k) k
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i j : ℕ) :
      0 ≤ Z i j ∧ Z i j ≤ F i j ∧ 16 * (F i j - Z i j) ≤ q^i * (2 * C i j + E i j) := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    exact slice_surplus β hc u T hs R (4*D+J) (i*D+j*k) k (B i j) (ρ i j)
      hw.1 hw.2 ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
      (l := floorAt z j)
  have hn (j : ℕ) : 0 ≤ ratio^j / 113 := by unfold ratio; positivity
  change 0 ≤ (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ∧
    (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ≤
      (∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) ∧
    16 * ((∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) -
      (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R))) ≤
      2 * (∑ i ∈ Finset.range 5, q^i * blocks (C i) (rounds R)) +
        ∑ i ∈ Finset.range 5, q^i * blocks (E i) (rounds R)
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (hn _) (hh i j).1,Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hh i j).2.1 (hn j),?_⟩
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold blocks
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hh' := mul_le_mul_of_nonneg_left (hh i j).2.2 (hn j)
  linarith only [hh']


set_option maxHeartbeats 4200000 in
-- Normalize the pinned averages before using scalar inequalities.
/-- A uniform charge of the entire low total except for anchor
surpluses. The last terms require survival above 1/32 on the actual
conditional law at exponentially small reference probability. -/
theorem physical_survival {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧ max N 130 ≤ span R J ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i*D)
    let B := allEnds β q Y blank T
    let U := residual β q R Y blank (joined x R) D J
    let G₁ := kept β q R Y blank (joined x R) D J
    let A₁ := paid β q R Y blank (joined x R) D J
    (∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * jointAbs β a w R d c b σ x ≤ ε * n) ∧
    (∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β Y blank T ≤ ε * n) ∧
    (∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w Y blank (joined x R i)
      jointAbs β a w R d c b σ x - F d ∈ Set.Icc (0:ℝ) (jointAbs β a w R r c b σ x - F r)) ∧
    0 ≤ A₁ ∧ U + A₁ ≤ G₁ + ε * n ∧
    outstanding β q R Y blank T - U ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U ≤ 2 * B ∧ B ≤ U + 2 * ε * n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let W := ∑ j, residual β q R (Z j) (u j) (rim (x j) R) D J
    let B' := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (mixed β Y (u j) (v j)) (u j) 5 (E j)
    let G₂ := ∑ j, kept β q R (Z j) (u j) (rim (x j) R) D J
    let A₂ := ∑ j, paid β q R (Z j) (u j) (rim (x j) R) D J
    let X := fun j ↦ mixed β Y (u j) (v j)
    let H := high β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, high β q R (X j) (u j) (rim (x j) R) D J ε
    let F := deficits β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, deficits β q R (X j) (u j) (rim (x j) R) D J ε
    let L₁ := lowTotal β q R Y blank (joined x R) D J (ε*n)
    let L₂ := ∑ j, lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j) ≤ ε) ∧
    (∀ j, ∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β (Z j) (u j) T ≤ ε) ∧
    (∀ j, ∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w (Z j) (u j) (rim (x j) R i)
      let A := fun i ↦ mixedAbs β a w R i c (b j) (σ j) (x j) (u j) (v j)
      A d - F d ∈ Set.Icc (0:ℝ) (A r - F r)) ∧
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 → (w-a) * (R:ℝ)^2 ≤ 1 →
      let A := mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j)
      let I := windowEnergy β a w (Z j) (u j) (rim (x j) R d)
      q^4 * |heldEdge β a w R d c (b j) (σ j) (x j) (u j) (v j)| ≤ ε ∧
      q^4 * (A - I) ∈ Set.Icc (0:ℝ) (2*ε)) ∧
    0 ≤ A₂ ∧ W + A₂ ≤ G₂ + ε * n ∧
    U + W + (A₁ + A₂) ≤ G₁ + G₂ + 2 * ε * n ∧
    H - F ∈ Set.Icc (0 : ℝ) (1920 * n) ∧
    U + W + (A₁ + A₂) ≤ F + (1920 + 22 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ F + (1920 + 26 * ε) * n ∧
    ordinaryBand β Y blank (joined x R) (4*D+J) ∧
    (∀ j, ordinaryBand β (X j) (u j) (rim (x j) R) (4*D+J)) ∧
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧ F - (L₁ + L₂) ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n ∧
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n ∧
    ∀ (H₁ : ℕ → ℕ → Finset (Link4D (cube4 M₂))) (ρ₁ : ℕ → ℕ → ℕ → ℕ)
      (H₂ : Fin n → ℕ → ℕ → Finset (Link4D (cube4 M₂))) (ρ₂ : Fin n → ℕ → ℕ → ℕ → ℕ),
    let Q₁ := restTotal β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁
    let Q₂ := ∑ j, restTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
    let I₁' := surplusTotal β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁
    let I₂' := ∑ j, surplusTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
    0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 2 * (L₁-Q₁) ≤ A₁ ∧
    0 ≤ Q₂ ∧ Q₂ ≤ L₂ ∧ 2 * (L₂-Q₂) ≤ A₂ ∧
    L₁ + L₂ ≤ 2 * (Q₁ + Q₂) + (1920 + 23 * ε) * n ∧
    U + W + (A₁ + A₂)/2 ≤ Q₁ + Q₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂)/2 ≤ Q₁ + Q₂ + (1920 + 27 * ε) * n ∧
    0 ≤ I₁' ∧ I₁' ≤ Q₁ ∧ 0 ≤ I₂' ∧ I₂' ≤ Q₂ ∧
    5 * (L₁ + L₂) ≤ 16 * (I₁' + I₂') + (21120 + 249 * ε) * n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_band (M₁ := M₁) hℓ hδ hb hd ha hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c N ε hε
  filter_upwards [h c (max N 130) ε hε, h c (max N 130) 1 zero_lt_one,
    physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK] with m hm h₁ hp hx
  intro R β M₂ q J
  have hJ : 32 ≤ J := hm.2.2.1
  have hR : 128 ≤ R := by unfold J at hJ; omega
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hcut : cutoff β q R ≤ 1 := h₁.2.1.trans (by
    rw [one_mul]
    exact pow_le_one₀ (start_mem hβ).1.le (start_mem hβ).2)
  have hqR : q * R ≤ 1 := hp _ (by positivity) le_rfl
  have hq : q ∈ I₁ := by
    have hq₀ : 0 ≤ q := by unfold q; positivity
    exact ⟨hq₀, (le_mul_of_one_le_right hq₀
      (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ))).trans hqR⟩
  refine ⟨hm.1,hm.2.1,hJ,hm.2.2.2.1,?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  obtain ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',hh⟩ := hm.2.2.2.2 n b σ x sep
  refine ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',?_⟩
  intro u v hu hv E hE Z Ls W B' C G₂ A₂ X H F L₁ L₂
  obtain ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc'⟩ := hh u v hu hv E hE
  refine ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc',?_⟩
  intro H₁ ρ₁ H₂ ρ₂ Q₁ Q₂ I₁' I₂'
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have h₀ : 0 ≤ U := base_nonneg β hy blank (joined x R) hq.1 R D J hm.1
  have h₀' : 0 ≤ W := Finset.sum_nonneg fun j _ ↦
    base_nonneg β (mixed_cont _ (source_cont _ _ _ _ _ _) _ _)
      (u j) (rim (x j) R) hq.1 R D J hm.1
  have hQ : 0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 2 * (L₁-Q₁) ≤ A₁ :=
    five_charge β hy blank (joined x R) hq (z := ε*n) (by positivity) R D J hm.1 hcut H₁ ρ₁
  have hP (j : Fin n) :
      let Q := restTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
      let L₀ := lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
      0 ≤ Q ∧ Q ≤ L₀ ∧ 2 * (L₀-Q) ≤ paid β q R (Z j) (u j) (rim (x j) R) D J := by
    have h := five_charge β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R)
      hq hε.le R D J hm.1 hcut (H₂ j) (ρ₂ j)
    exact ⟨h.1,h.2.1,h.2.2.trans_eq
      (selected_budget β q hR c b σ x hs j (hu j) (v j) D J).2.2.2.1⟩
  have hQ' : 2 * (L₂-Q₂) ≤ A₂ := by
    unfold L₂ Q₂ A₂
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hP j).2.2
  refine ⟨hQ.1,hQ.2.1,hQ.2.2,Finset.sum_nonneg fun j _ ↦ (hP j).1,
    Finset.sum_le_sum fun j _ ↦ (hP j).2.1,hQ',?_,?_,?_,?_⟩
  · change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
    linarith only [hU,hQ.2.2,hQ',h₀,h₀']
  · change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
    linarith only [hU,hQ.2.2,hQ']
  · change B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n at hB
    linarith only [hB,hQ.2.2,hQ']
  have hj : 0 ≤ I₁' ∧ I₁' ≤ Q₁ ∧ 16 * (Q₁-I₁') ≤ 2 * G₁ + A₁ :=
    five_surplus β hy blank (joined x R) (z := ε*n) hq R D J hm.1 hcut H₁ ρ₁
  let Gj := fun j ↦ kept β q R (Z j) (u j) (rim (x j) R) D J
  let Aj := fun j ↦ paid β q R (Z j) (u j) (rim (x j) R) D J
  let Hj := fun j ↦ high β q R (X j) (u j) (rim (x j) R) D J ε
  have hk (j : Fin n) :
      let Q := restTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
      let I := surplusTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
      0 ≤ I ∧ I ≤ Q ∧ 16 * (Q-I) ≤ 2 * Gj j + Aj j ∧ Gj j ≤ Hj j + 10 * ε := by
    have h := five_surplus β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R)
      (z := ε) hq R D J hm.1 hcut (H₂ j) (ρ₂ j)
    have s := (selected_budget β q hR c b σ x hs j (hu j) (v j) D J).2.2
    refine ⟨h.1,h.2.1,h.2.2.trans_eq ?_,?_⟩
    · rw [s.1,s.2.1]
    exact s.1.symm.trans_le (kept_high β q hm.1 hcut
      (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R) D J hε.le)
  refine ⟨hj.1,hj.2.1,Finset.sum_nonneg fun j _ ↦ (hk j).1,
    Finset.sum_le_sum fun j _ ↦ (hk j).2.1,?_⟩
  have hk' : 16 * (Q₂-I₂') ≤ 2 * G₂ + A₂ := by
    unfold Q₂ I₂' G₂ A₂
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ (hk j).2.2.1
  have hg' : G₁ + G₂ ≤ H + 20 * ε * n := by
    have hl₁ := kept_high β q hm.1 hcut hy blank (joined x R) D J
      (show 0 ≤ ε * n by positivity)
    have hl₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hk j).2.2.2
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hl₂
    change G₁ ≤ _ at hl₁
    change G₂ ≤ (∑ j, Hj j) + _ at hl₂
    change _ ≤ high β q R Y blank (joined x R) D J (ε * n) + (∑ j, Hj j) + _
    linarith only [hl₁,hl₂]
  change H - F ∈ Set.Icc (0:ℝ) (1920 * n) at hprice
  change F - (L₁ + L₂) ∈ Set.Icc (0:ℝ) (ε * n) at hdiff
  change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
  linarith only [hQ.2.2,hQ',hj.2.2,hk',hg',hprice.2,hdiff.2,hU,h₀,h₀']


set_option maxHeartbeats 4200000 in
-- One schedule before all tuples, pins, pass orders and trial records.
/-- The complete innovation energy and its independent conditional
copy cost at most 10 n and 20 n. The last signed correction is
comparable to the unpaid integrals after division by the block length.
The bound on that correction independent of the cutoff remains open. -/
theorem physical_covariance {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧ max N 130 ≤ span R J ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i*D)
    let B := allEnds β q Y blank T
    let U := residual β q R Y blank (joined x R) D J
    let G₁ := kept β q R Y blank (joined x R) D J
    let A₁ := paid β q R Y blank (joined x R) D J
    (∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * jointAbs β a w R d c b σ x ≤ ε * n) ∧
    (∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β Y blank T ≤ ε * n) ∧
    (∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w Y blank (joined x R i)
      jointAbs β a w R d c b σ x - F d ∈ Set.Icc (0:ℝ) (jointAbs β a w R r c b σ x - F r)) ∧
    0 ≤ A₁ ∧ U + A₁ ≤ G₁ + ε * n ∧
    outstanding β q R Y blank T - U ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U ≤ 2 * B ∧ B ≤ U + 2 * ε * n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let W := ∑ j, residual β q R (Z j) (u j) (rim (x j) R) D J
    let B' := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (mixed β Y (u j) (v j)) (u j) 5 (E j)
    let G₂ := ∑ j, kept β q R (Z j) (u j) (rim (x j) R) D J
    let A₂ := ∑ j, paid β q R (Z j) (u j) (rim (x j) R) D J
    let X := fun j ↦ mixed β Y (u j) (v j)
    let H := high β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, high β q R (X j) (u j) (rim (x j) R) D J ε
    let F := deficits β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, deficits β q R (X j) (u j) (rim (x j) R) D J ε
    let L₁ := lowTotal β q R Y blank (joined x R) D J (ε*n)
    let L₂ := ∑ j, lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j) ≤ ε) ∧
    (∀ j, ∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β (Z j) (u j) T ≤ ε) ∧
    (∀ j, ∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w (Z j) (u j) (rim (x j) R i)
      let A := fun i ↦ mixedAbs β a w R i c (b j) (σ j) (x j) (u j) (v j)
      A d - F d ∈ Set.Icc (0:ℝ) (A r - F r)) ∧
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 → (w-a) * (R:ℝ)^2 ≤ 1 →
      let A := mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j)
      let I := windowEnergy β a w (Z j) (u j) (rim (x j) R d)
      q^4 * |heldEdge β a w R d c (b j) (σ j) (x j) (u j) (v j)| ≤ ε ∧
      q^4 * (A - I) ∈ Set.Icc (0:ℝ) (2*ε)) ∧
    0 ≤ A₂ ∧ W + A₂ ≤ G₂ + ε * n ∧
    U + W + (A₁ + A₂) ≤ G₁ + G₂ + 2 * ε * n ∧
    H - F ∈ Set.Icc (0 : ℝ) (1920 * n) ∧
    U + W + (A₁ + A₂) ≤ F + (1920 + 22 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ F + (1920 + 26 * ε) * n ∧
    ordinaryBand β Y blank (joined x R) (4*D+J) ∧
    (∀ j, ordinaryBand β (X j) (u j) (rim (x j) R) (4*D+J)) ∧
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧ F - (L₁ + L₂) ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n ∧
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n ∧
    ∀ (H₁ : ℕ → ℕ → Finset (Link4D (cube4 M₂))) (ρ₁ : ℕ → ℕ → ℕ → ℕ)
      (H₂ : Fin n → ℕ → ℕ → Finset (Link4D (cube4 M₂))) (ρ₂ : Fin n → ℕ → ℕ → ℕ → ℕ),
    let Q₁ := restTotal β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁
    let Q₂ := ∑ j, restTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
    let I₁' := biasTotal β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁
    let I₂' := ∑ j, biasTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
    0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 2 * (L₁-Q₁) ≤ A₁ ∧
    0 ≤ Q₂ ∧ Q₂ ≤ L₂ ∧ 2 * (L₂-Q₂) ≤ A₂ ∧
    L₁ + L₂ ≤ 2 * (Q₁ + Q₂) + (1920 + 23 * ε) * n ∧
    U + W + (A₁ + A₂)/2 ≤ Q₁ + Q₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂)/2 ≤ Q₁ + Q₂ + (1920 + 27 * ε) * n ∧
    0 ≤ I₁' ∧ I₁' ≤ Q₁ ∧ 0 ≤ I₂' ∧ I₂' ≤ Q₂ ∧
    5 * (L₁ + L₂) ≤ 16 * (I₁' + I₂') + (21120 + 249 * ε) * n ∧
    let k := span R J
    let E₁ := billTotal β q R Y blank (joined x R) D J H₁ ρ₁
    let E₂ := ∑ j, billTotal β q R (X j) (u j) (rim (x j) R) D J (H₂ j) (ρ₂ j)
    let K₁ := corrected β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁
    let K₂ := ∑ j, corrected β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
    0 ≤ E₁ ∧ 0 ≤ E₂ ∧ E₁ + E₂ ≤ 2 * (4 + cutoff β q R) * n ∧
    E₁ + E₂ ≤ 10 * n ∧ 2 * (E₁ + E₂) ≤ 20 * n ∧
    account β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁ ∧
    (∀ j, account β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)) ∧
    (K₁ + K₂) / k ∈ Set.Icc ((I₁' + I₂') / 130) (I₁' + I₂') ∧
    5 * (L₁ + L₂) ≤ 2080 * ((K₁ + K₂) / k) + (21120 + 249 * ε) * n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_half (M₁ := M₁) hℓ hδ hb hd ha hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c N ε hε
  filter_upwards [h c (N) ε hε, h c (N) 1 zero_lt_one,
    physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one] with m hm h₁ hp
  intro R β M₂ q J
  have hk : 130 ≤ span R J := le_trans (le_max_right _ _) hm.2.2.2.1
  have hJ : 32 ≤ J := hm.2.2.1
  have hR : 128 ≤ R := by unfold J at hJ; omega
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hcut : cutoff β q R ≤ 1 := h₁.2.1.trans (by
    rw [one_mul]
    exact pow_le_one₀ (start_mem hβ).1.le (start_mem hβ).2)
  have hqR : q * R ≤ 1 := hp _ (by positivity) le_rfl
  have hq : q ∈ I₁ := by
    have hq₀ : 0 ≤ q := by unfold q; positivity
    exact ⟨hq₀, (le_mul_of_one_le_right hq₀
      (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ))).trans hqR⟩
  refine ⟨hm.1,hm.2.1,hJ,hm.2.2.2.1,?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  obtain ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',hh⟩ := hm.2.2.2.2 n b σ x sep
  refine ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',?_⟩
  intro u v hu hv E hE Z Ls W B' C G₂ A₂ X H F L₁ L₂
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,a₁₃,a₁₄,a₁₅,a₁₆,a₁₇,
    a₁₈,a₁₉,a₂₀,a₂₁,a₂₂,hr⟩ := hh u v hu hv E hE
  refine ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,a₁₃,a₁₄,a₁₅,a₁₆,a₁₇,
    a₁₈,a₁₉,a₂₀,a₂₁,a₂₂,?_⟩
  intro H₁ ρ₁ H₂ ρ₂ Q₁ Q₂ I₁' I₂'
  obtain ⟨j₁,j₂,j₃,j₄,j₅,j₆,j₇,j₈,j₉,j₁₀,j₁₁,j₁₂,j₁₃,j₁₄⟩ := hr H₁ ρ₁ H₂ ρ₂
  refine ⟨j₁,j₂,j₃,j₄,j₅,j₆,j₇,j₈,j₉,j₁₀,j₁₁,j₁₂,j₁₃,j₁₄,?_⟩
  intro k E₁ E₂ K₁ K₂
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have h₀ : 0 < R := by omega
  have h₁' := full_account β hy blank (joined x R) hq (z := ε*n)
    (by positivity) h₀ D J hk hm.1 hcut H₁ ρ₁
  have h₂' (j : Fin n) := full_account β (mixed_cont β hy (u j) (v j)) (u j)
    (rim (x j) R) hq hε.le h₀ D J hk hm.1 hcut (H₂ j) (ρ₂ j)
  obtain ⟨hE₁,hE₂,hE₃,hE₄⟩ := both_bills β R D J ⟨hm.1.le,hcut⟩ c b σ x u v H₁ ρ₁ H₂ ρ₂
  have hE₅ : E₁ + E₂ ≤ 10 * n := hE₃.trans hE₄
  refine ⟨hE₁,hE₂,hE₃,hE₅,by linarith only [hE₅],h₁',h₂',?_⟩
  have hp' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by unfold k; omega)
  have hK₁ : K₁ ∈ Set.Icc ((k:ℝ)/130 * I₁') (k * I₁') := h₁'.2.2
  have hK₂ : K₂ ∈ Set.Icc ((k:ℝ)/130 * I₂') (k * I₂') := by
    unfold K₂ I₂'
    rw [Finset.mul_sum,Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ ↦ (h₂' j).2.2.1,
      Finset.sum_le_sum fun j _ ↦ (h₂' j).2.2.2⟩
  have hl : (I₁' + I₂') / 130 ≤ (K₁ + K₂) / k := by
    rw [le_div_iff₀ hp']
    linarith only [hK₁.1,hK₂.1]
  change 5 * (L₁ + L₂) ≤ 16 * (I₁' + I₂') + (21120 + 249 * ε) * n at j₁₄
  refine ⟨⟨hl,?_⟩,?_⟩
  · rw [div_le_iff₀ hp']
    linarith only [hK₁.2,hK₂.2]
  linarith only [j₁₄,hl]

end
end Aperanton.WilsonFirstFailure4D
