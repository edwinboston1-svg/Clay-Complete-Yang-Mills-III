import Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
import Aperanton.IndependentMarksAndConditionalComparison
import Mathlib.MeasureTheory.Integral.Pi

/-! Locality of the actual isolated-centre rule of root 2915.
All radii use link bases. No factorization across touching output sets is assumed. -/

set_option autoImplicit false
namespace Aperanton.LocalRepairsAndExteriorMarginals4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D
open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)

noncomputable section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s q : ℕ}
abbrev Mark (N : Fin 4 → ℕ) := Bool × Plaquette4D N
abbrev selected (s q : ℕ) (m : Finset (Mark N)) :=
  centres s q (askPlaces m) (allPlaces m)

theorem selected_iff (hq : 2*s ≤ q) (m : Finset (Mark N)) (x : Site4D N) :
    x ∈ selected s q m ↔ Isolated s q (askPlaces m) (allPlaces m) x ∧
      x = Classical.epsilon fun y ↦ y ∈ friends s q (askPlaces m) (allPlaces m) x := by
  classical
  constructor
  · intro h
    obtain ⟨z,hz,hm,he⟩ := mem_centres h
    obtain ⟨hx,hd⟩ := mem_friends.1 hm
    rw [friends_eq hq (askPlaces_subset m) hz hx hd] at he
    exact ⟨hx,he⟩
  · rintro ⟨hx,he⟩
    exact Finset.mem_image.2 ⟨x,Finset.mem_filter.2 ⟨Finset.mem_univ _,hx⟩,he.symm⟩

variable {m m' : Finset (Mark N)}
omit [∀ μ, NeZero (N μ)] in
theorem places_congr {x : Site4D N}
    (h : ∀ a : Mark N, a.2.1 = x → (a ∈ m ↔ a ∈ m')) :
    (x ∈ askPlaces m ↔ x ∈ askPlaces m') ∧ (x ∈ allPlaces m ↔ x ∈ allPlaces m') := by
  unfold askPlaces allPlaces
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · constructor
    · rintro ⟨a,⟨ha,hb⟩,e⟩
      exact ⟨a,⟨(h a e).1 ha,hb⟩,e⟩
    · rintro ⟨a,⟨ha,hb⟩,e⟩
      exact ⟨a,⟨(h a e).2 ha,hb⟩,e⟩
  · constructor
    · rintro ⟨a,ha,e⟩
      exact ⟨a,(h a e).1 ha,e⟩
    · rintro ⟨a,ha,e⟩
      exact ⟨a,(h a e).2 ha,e⟩

theorem selected_local (hq : 2*s ≤ q) (x : Site4D N)
    (h : ∀ a : Mark N, siteInfDist x a.2.1 ≤ s+q → (a ∈ m ↔ a ∈ m')) :
    x ∈ selected s q m ↔ x ∈ selected s q m' := by
  have hp (z : Site4D N) (hz : siteInfDist x z ≤ s+q) :=
    places_congr (x := z) (m := m) (m' := m') fun a e ↦ h a (by rwa [e])
  have hi (y : Site4D N) (hy : siteInfDist x y ≤ s) :
      Isolated s q (askPlaces m) (allPlaces m) y ↔
      Isolated s q (askPlaces m') (allPlaces m') y := by
    have hz (z : Site4D N) (hd : siteInfDist y z ≤ q) :=
      (hp z ((siteInfDist_triangle x y z).trans (Nat.add_le_add hy hd))).2
    exact and_congr (hp y (by omega)).1
      ⟨fun a z b d ↦ a z ((hz z d).2 b) d, fun a z b d ↦ a z ((hz z d).1 b) d⟩
  rw [selected_iff hq, selected_iff hq]
  have hx := hi x (by rw [siteInfDist_self]; omega)
  by_cases ha : Isolated s q (askPlaces m) (allPlaces m) x
  · have hb := hx.1 ha
    have he : friends s q (askPlaces m) (allPlaces m) x =
        friends s q (askPlaces m') (allPlaces m') x := by
      ext y
      rw [mem_friends, mem_friends]
      exact ⟨fun ⟨a,d⟩ ↦ ⟨(hi y (ha.2 y (askPlaces_subset m a.1) d)).1 a,d⟩,
        fun ⟨a,d⟩ ↦ ⟨(hi y (hb.2 y (askPlaces_subset m' a.1) d)).2 a,d⟩⟩
    rw [he,hx]
  · simp only [← hx, ha, false_and]

variable {G : Type*} [Group G] {U U' : Link4D N → G}

theorem single_repair (hN : ∀ μ, 2*(s+1)+1 < N μ) (hq : 2*s+4 ≤ q)
    (U : Link4D N → G) {x : Site4D N} (hx : x ∈ selected s q m)
    {e : Link4D N} (he : InsideLink (cubeCorner (s+1) x) (2*(s+1)) e) :
    repairList (cubesOf s q m) U e = cubeRepair (cubeCorner (s+1) x) (2*(s+1)) U e := by
  apply repairAt_inside hN U he (selected s q m).toList (Finset.nodup_toList _)
    (Finset.mem_toList.2 hx)
  intro a ha b hb l h1 h2
  have hn : ∀ μ, 2*(s+1) < N μ := fun μ ↦ Nat.lt_of_succ_lt (hN μ)
  have d1 := dist_le_of_inside hn h1
  have d2 := dist_le_of_inside hn h2
  have d := siteInfDist_triangle a l.1 b
  rw [siteInfDist_symm l.1 b] at d
  exact centres_far (by omega : 2*s ≤ q) (askPlaces_subset m)
    (Finset.mem_toList.1 ha) (Finset.mem_toList.1 hb) (by omega)

theorem repair_local (hN : ∀ μ, 2*(s+1)+1 < N μ) (hq : 2*s+4 ≤ q) (e : Link4D N)
    (hu : ∀ l : Link4D N, siteInfDist e.1 l.1 ≤ 2*(s+1) → U l = U' l)
    (hm : ∀ a : Mark N, siteInfDist e.1 a.2.1 ≤ 2*s+q+1 → (a ∈ m ↔ a ∈ m')) :
    repairList (cubesOf s q m) U e = repairList (cubesOf s q m') U' e := by
  have hn : ∀ μ, 2*(s+1) < N μ := fun μ ↦ Nat.lt_of_succ_lt (hN μ)
  have close (x : Site4D N) (he : InsideLink (cubeCorner (s+1) x) (2*(s+1)) e) :
      siteInfDist e.1 x ≤ s+1 := by rw [siteInfDist_symm]; exact dist_le_of_inside hn he
  have same (x : Site4D N) (he : InsideLink (cubeCorner (s+1) x) (2*(s+1)) e) :
      x ∈ selected s q m ↔ x ∈ selected s q m' := by
    refine selected_local (by omega) x fun a ha ↦ hm a ?_
    have := siteInfDist_triangle e.1 x a.2.1
    have := close x he
    omega
  by_cases h : ∃ x ∈ selected s q m, InsideLink (cubeCorner (s+1) x) (2*(s+1)) e
  · obtain ⟨x,hx,he⟩ := h
    rw [single_repair hN hq U hx he, single_repair hN hq U' ((same x he).1 hx) he]
    refine cubeRepair_congr hN (fun l hl ↦ hu l ?_) he
    exact (siteInfDist_triangle e.1 x l.1).trans (by
      have := close x he
      have := dist_le_of_inside hn hl
      omega)
  · have h1 := repairAt_outside (b := s+1) (e := e) U (selected s q m).toList
      fun x hx he ↦ h ⟨x,Finset.mem_toList.1 hx,he⟩
    have h2 := repairAt_outside (b := s+1) (e := e) U' (selected s q m').toList
      fun x hx he ↦ h ⟨x,(same x he).2 (Finset.mem_toList.1 hx),he⟩
    exact h1.trans ((hu e (by rw [siteInfDist_self]; omega)).trans h2.symm)

open Aperanton.IndependentMarksAndConditionalComparison
variable {C : Fin 4 → ℕ} {L : ℕ}
variable {k : Link4D C → (Link4D N → G) → G → ℝ}

def BaseReads (L : ℕ) (k : Link4D C → (Link4D N → G) → G → ℝ) : Prop :=
  ∀ e U V v, (∀ l : Link4D N, siteInfDist (dblSite4D (Nf := N) e.1) l.1 ≤ L → U l = V l) →
    k e U v = k e V v

def touches (N : Fin 4 → ℕ) (S : Finset (Link4D C)) (r : ℕ) (x : Site4D N) : Prop :=
  ∃ e ∈ S, siteInfDist (dblSite4D (Nf := N) e.1) x ≤ r

def factors (s q : ℕ) (k : Link4D C → (Link4D N → G) → G → ℝ)
    (S : Finset (Link4D C)) (U : Link4D N → G) (v : Link4D C → G) (m : Finset (Mark N)) :=
  ∏ e ∈ S, k e (repairList (cubesOf s q m) U) (v e)

def probs (χ : Bool → ℝ → ℝ) (f : G → ℝ) (U : Link4D N → G) (a : Mark N) :=
  χ a.1 (f (plaquetteHolonomy4D U a.2))

def marginal (s q : ℕ) (k : Link4D C → (Link4D N → G) → G → ℝ)
    (χ : Bool → ℝ → ℝ) (f : G → ℝ) (S : Finset (Link4D C)) (U : Link4D N → G)
    (v : Link4D C → G) :=
  draw (probs χ f U) Finset.univ (factors s q k S U v)

theorem marginal_sum (χ : Bool → ℝ → ℝ) (f : G → ℝ) (S : Finset (Link4D C))
    (U : Link4D N → G) (v : Link4D C → G) :
    marginal s q k χ f S U v =
      ∑ m : Finset (Mark N), markWeight χ f m U * factors s q k S U v m := by
  unfold marginal draw
  rw [Finset.powerset_univ]
  rfl

theorem factors_local (hN : ∀ μ, 2*(s+1)+1 < N μ) (hq : 2*s+4 ≤ q)
    (hk : BaseReads L k) (S : Finset (Link4D C)) (v : Link4D C → G)
    (hu : ∀ l : Link4D N, touches N S (L+2*(s+1)) l.1 → U l = U' l)
    (hm : ∀ a : Mark N, touches N S (L+2*s+q+1) a.2.1 → (a ∈ m ↔ a ∈ m')) :
    factors s q k S U v m = factors s q k S U' v m' := by
  refine Finset.prod_congr rfl fun e he ↦ hk e _ _ _ fun l hl ↦ repair_local hN hq l ?_ ?_
  · intro t ht
    exact hu t ⟨e,he,(siteInfDist_triangle _ l.1 _).trans (Nat.add_le_add hl ht)⟩
  · intro a ha
    refine hm a ⟨e,he,(siteInfDist_triangle _ l.1 _).trans ?_⟩
    omega

theorem factors_read (hN : ∀ μ, 2*(s+1)+1 < N μ) (hq : 2*s+4 ≤ q)
    (hk : BaseReads L k) (S : Finset (Link4D C)) (U : Link4D N → G) (v : Link4D C → G) :
    Reads (fun a : Mark N ↦ touches N S (L+2*s+q+1) a.2.1) (factors s q k S U v) :=
  fun _ _ ↦ factors_local hN hq hk S v (fun _ _ ↦ rfl)

theorem marginal_local (hN : ∀ μ, 2*(s+1)+1 < N μ) (hq : 2*s+4 ≤ q)
    (hk : BaseReads L k) (χ : Bool → ℝ → ℝ) (f : G → ℝ)
    (S : Finset (Link4D C)) (v : Link4D C → G)
    (h : ∀ l : Link4D N, touches N S (L+2*s+q+2) l.1 → U l = U' l) :
    marginal s q k χ f S U v = marginal s q k χ f S U' v := by
  have he : factors s q k S U v = factors s q k S U' v := by
    refine funext fun m ↦ factors_local hN hq hk S v ?_ (fun _ _ ↦ Iff.rfl)
    rintro l ⟨e,he,hl⟩
    exact h l ⟨e,he,by omega⟩
  unfold marginal
  rw [he]
  apply draw_local _ (factors_read hN hq hk S U' v)
  rintro a ⟨e,he,ha⟩
  have hp : plaquetteHolonomy4D U a.2 = plaquetteHolonomy4D U' a.2 := by
    refine holonomy_congr fun l hl ↦ h l ⟨e,he,(siteInfDist_triangle _ a.2.1 _).trans ?_⟩
    have := dist_of_corner (p := a.2) hl
    omega
  unfold probs
  rw [hp]

theorem marginal_split (hN : ∀ μ, 2*(s+1)+1 < N μ) (hq : 2*s+4 ≤ q)
    (hk : BaseReads L k) (χ : Bool → ℝ → ℝ) (f : G → ℝ) (S T : Finset (Link4D C))
    (hd : Disjoint S T)
    (sep : ∀ x, touches N S (L+2*s+q+1) x → ¬ touches N T (L+2*s+q+1) x)
    (U : Link4D N → G) (v : Link4D C → G) :
    marginal s q k χ f (S ∪ T) U v =
      marginal s q k χ f S U v * marginal s q k χ f T U v := by
  have he : factors s q k (S ∪ T) U v =
      fun m ↦ factors s q k S U v m * factors s q k T U v m :=
    funext fun _ ↦ Finset.prod_union hd
  unfold marginal
  rw [he]
  exact draw_split _ _ (factors_read hN hq hk S U v) (factors_read hN hq hk T U v)
    fun a ↦ sep a.2.1

open MeasureTheory in
/-- The coarse field is integrated with the specified coordinates replaced by their pins.
    The measure on the unused dummy coordinates is probability Haar. -/
theorem integrate_pinned [∀ μ, NeZero (C μ)] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (χ : Bool → ℝ → ℝ) (f : G → ℝ)
    (hi : ∀ e X, Integrable (k e X) μ) (hn : ∀ e X, ∫ y, k e X y ∂μ = 1)
    (S : Finset (Link4D C)) (U : Link4D N → G) (v : Link4D C → G) :
    (∫ w : Link4D C → G, repairedKernel χ f (cubesOf s q)
      (fun X y ↦ ∏ e, k e X (y e)) U (fun e ↦ if e ∈ S then v e else w e)
      ∂(Measure.pi fun _ ↦ μ)) = marginal s q k χ f S U v := by
  let X := fun m : Finset (Mark N) ↦ repairList (cubesOf s q m) U
  let g := fun m e (y : G) ↦ k e (X m) (if e ∈ S then v e else y)
  have hg (m) (e) : Integrable (g m e) μ := by
    by_cases he : e ∈ S
    · simpa only [g, ite_eq_left he] using (integrable_const (μ := μ) (k e (X m) (v e)))
    · simpa only [g, ite_eq_right he] using hi e (X m)
  have mass (m) : (∫ w : Link4D C → G, ∏ e, g m e (w e) ∂(Measure.pi fun _ ↦ μ)) =
      factors s q k S U v m := by
    rw [integral_fintype_prod_eq_prod (g m)]
    unfold factors
    refine Finset.prod_subset (Finset.subset_univ S) ?_ |>.symm.trans ?_
    · intro e _ he
      simp only [g, ite_eq_right he, hn]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [g, he, X]
  rw [marginal_sum]
  unfold repairedKernel mixKernel
  rw [integral_finsetSum _ (fun m _ ↦
    (Integrable.fintype_prod (μ := fun _ ↦ μ) (hg m)).const_mul (markWeight χ f m U))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul]
  exact congrArg (markWeight χ f m U * ·) (mass m)

private theorem doubled_sub {a b : ℕ} [NeZero a] [NeZero b] (hb : b = 2*a)
    (x y : ZMod a) (X Y : ZMod b) (hx : X.val = 2*x.val) (hy : Y.val = 2*y.val) :
    (X-Y).val = 2*(x-y).val := by
  rcases le_or_gt y.val x.val with h|h
  · rw [ZMod.val_sub (by omega : Y.val ≤ X.val), ZMod.val_sub h]
    omega
  · have h1 : y-x ≠ 0 := by
      intro he
      have := sub_eq_zero.mp he
      subst y
      omega
    have h2 : Y-X ≠ 0 := by
      intro he
      have := sub_eq_zero.mp he
      subst Y
      omega
    rw [← neg_sub Y X, ← neg_sub y x, ZMod.neg_val, ZMod.neg_val,
      ite_eq_right h1, ite_eq_right h2, ZMod.val_sub h.le,
      ZMod.val_sub (by omega : X.val ≤ Y.val)]
    omega

variable [∀ μ, NeZero (C μ)]
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
theorem doubled_distance (hC : ∀ μ, N μ = 2*C μ) (x y : Site4D C) :
    siteInfDist (dblSite4D (Nf := N) x) (dblSite4D (Nf := N) y) = 2 * siteInfDist x y := by
  have hv (z : Site4D C) (i : Fin 4) :
      (dblSite4D (Nf := N) z i).val = 2 * (z i).val := by
    apply ZMod.val_natCast_of_lt
    have := ZMod.val_lt (z i)
    rw [hC]
    omega
  have hc (i : Fin 4) : torusCoordDist (N i) (dblSite4D (Nf := N) x i)
      (dblSite4D (Nf := N) y i) = 2 * torusCoordDist (C i) (x i) (y i) := by
    unfold torusCoordDist
    rw [doubled_sub (hC i) (x i) (y i) _ _ (hv x i) (hv y i),
      doubled_sub (hC i) (y i) (x i) _ _ (hv y i) (hv x i), Nat.mul_min_mul_left]
  unfold siteInfDist
  simp only [hc]
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ Nat.mul_le_mul_left _ (Finset.le_sup
      (f := fun j ↦ torusCoordDist (C j) (x j) (y j)) hi)
  · obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j ↦ torusCoordDist (C j) (x j) (y j))
    rw [h]
    exact Finset.le_sup (f := fun j ↦ 2 * torusCoordDist (C j) (x j) (y j)) hi

theorem outside_read (hC : ∀ μ, N μ = 2*C μ) {T : Finset (Link4D C)} {P : Site4D C}
    {d R : ℕ} (ht : ∀ e ∈ T, d < siteInfDist P e.1)
    {x : Site4D N} (hx : touches N T R x) :
    2*d - R < siteInfDist (dblSite4D (Nf := N) P) x ∨ 2*d < R := by
  obtain ⟨e,he,h⟩ := hx
  have hd := ht e he
  have h1 := siteInfDist_triangle (dblSite4D (Nf := N) P) x (dblSite4D (Nf := N) e.1)
  rw [doubled_distance hC, siteInfDist_symm x] at h1
  omega

theorem disjoint_reads (hC : ∀ μ, N μ = 2*C μ) {S T : Finset (Link4D C)} {P : Site4D C}
    {a d R : ℕ} (hs : ∀ e ∈ S, siteInfDist P e.1 ≤ a)
    (ht : ∀ e ∈ T, d < siteInfDist P e.1) (hd : a+R ≤ d) :
    ∀ x, touches N S R x → ¬ touches N T R x := by
  intro x hx hy
  obtain ⟨e,he,h⟩ := hx
  have ha := hs e he
  have h1 := siteInfDist_triangle (dblSite4D (Nf := N) P) (dblSite4D (Nf := N) e.1) x
  rw [doubled_distance hC] at h1
  have := outside_read hC ht hy
  omega

open MeasureTheory in
/-- The actual exterior likelihood of the mixture is unchanged by any filling
    of the free fine ball. R may include endpoint padding. -/
theorem exterior_pins [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (hC : ∀ i, N i = 2*C i) (hN : ∀ i, 2*(s+1)+1 < N i) (hq : 2*s+4 ≤ q)
    (hk : BaseReads L k) (χ : Bool → ℝ → ℝ) (f : G → ℝ)
    (hi : ∀ e X, Integrable (k e X) μ) (hn : ∀ e X, ∫ y, k e X y ∂μ = 1)
    (T : Finset (Link4D C)) (v : Link4D C → G) {P : Site4D C} {R d : ℕ}
    (hr : L+2*s+q+2 ≤ R) (hd : R ≤ d) (ht : ∀ e ∈ T, d < siteInfDist P e.1)
    (hu : ∀ l : Link4D N, 2*d-R < siteInfDist (dblSite4D (Nf := N) P) l.1 → U l = U' l) :
    (∫ w : Link4D C → G, repairedKernel χ f (cubesOf s q)
      (fun X y ↦ ∏ e, k e X (y e)) U (fun e ↦ if e ∈ T then v e else w e)
      ∂(Measure.pi fun _ ↦ μ)) = marginal s q k χ f T U' v := by
  rw [integrate_pinned μ χ f hi hn]
  apply marginal_local hN hq hk
  intro l hl
  have := outside_read hC ht hl
  exact hu l (by omega)

open MeasureTheory in
/-- Both joint and separate pinned densities are pointwise, including at Haar-null pins. -/
theorem buffered_pins [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (hC : ∀ i, N i = 2*C i) (hN : ∀ i, 2*(s+1)+1 < N i) (hq : 2*s+4 ≤ q)
    (hk : BaseReads L k) (χ : Bool → ℝ → ℝ) (f : G → ℝ)
    (hi : ∀ e X, Integrable (k e X) μ) (hn : ∀ e X, ∫ y, k e X y ∂μ = 1)
    (S T : Finset (Link4D C)) (v : Link4D C → G) {P : Site4D C} {a d : ℕ}
    (hs : ∀ e ∈ S, siteInfDist P e.1 ≤ a) (ht : ∀ e ∈ T, d < siteInfDist P e.1)
    (hd : a+(L+2*s+q+1) ≤ d) (U : Link4D N → G) :
    (∫ w : Link4D C → G, repairedKernel χ f (cubesOf s q)
      (fun X y ↦ ∏ e, k e X (y e)) U (fun e ↦ if e ∈ S ∪ T then v e else w e)
      ∂(Measure.pi fun _ ↦ μ)) =
        marginal s q k χ f S U v * marginal s q k χ f T U v := by
  rw [integrate_pinned μ χ f hi hn]
  refine marginal_split hN hq hk χ f S T ?_ (disjoint_reads hC hs ht hd) U v
  exact Finset.disjoint_left.2 fun {e} h1 h2 ↦ by
    have := hs e h1
    have := ht e h2
    omega



def ramp (t x : ℝ) := max 0 (min 1 ((2*x-t)/t))

def chances (r r' : ℝ) (b : Bool) := ramp (if b then r else r')

theorem continuous_chances (r r' : ℝ) (b : Bool) : Continuous (chances r r' b) :=
  continuous_const.max (continuous_const.min
    (((continuous_const.mul continuous_id).sub continuous_const).div_const _))

theorem chances_bounds (r r' : ℝ) (b : Bool) (x : ℝ) :
    0 ≤ chances r r' b x ∧ chances r r' b x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem chances_thresholds {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    Thresholds (chances r r') r r' := by
  have up (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : t ≤ x) : ramp t x = 1 := by
    have h : 1 ≤ (2*x-t)/t := (le_div_iff₀ ht).2 (by linarith)
    rw [ramp, min_eq_left h, max_eq_right zero_le_one]
  have down (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ≤ t/2) : ramp t x = 0 := by
    have h : (2*x-t)/t ≤ 0 := (div_le_iff₀ ht).2 (by linarith)
    exact max_eq_left ((min_le_right _ _).trans h)
  exact ⟨up r hr, down r hr, up r' hr', down r' hr'⟩

omit [∀ μ, NeZero (C μ)] in
/-- Even live low-threshold marks cannot start a repair without a request. -/
theorem clean_step {χ : Bool → ℝ → ℝ} {r r' : ℝ} (hχ : Thresholds χ r r')
    (K : (Link4D N → G) → (Link4D C → G) → ℝ) (f : G → ℝ)
    (hu : ∀ p, f (plaquetteHolonomy4D U p) ≤ r/2) (v : Link4D C → G) :
    repairedKernel χ f (cubesOf s q) K U v = K U v := by
  unfold repairedKernel mixKernel
  calc
    _ = ∑ m : Finset (Mark N), markWeight χ f m U * K U v := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only
      by_cases hm : markWeight χ f m U = 0
      · rw [hm, zero_mul, zero_mul]
      have he : selected s q m = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
        have ha := (isolated_of_mem_centres hx).1
        unfold askPlaces at ha
        obtain ⟨a,ha,_⟩ := Finset.mem_image.1 ha
        obtain ⟨ham,hb⟩ := Finset.mem_filter.1 ha
        apply (markWeight_ne_zero hm a).1 ham
        rw [hb]
        exact hχ.ask_zero _ (hu _)
      have h0 : cubesOf s q m = [] := by
        unfold cubesOf
        unfold selected at he
        rw [he, Finset.toList_empty, List.map_nil]
      rw [h0]
      rfl
    _ = K U v := by rw [← Finset.sum_mul, sum_markWeight, one_mul]

end
end Aperanton.LocalRepairsAndExteriorMarginals4D
