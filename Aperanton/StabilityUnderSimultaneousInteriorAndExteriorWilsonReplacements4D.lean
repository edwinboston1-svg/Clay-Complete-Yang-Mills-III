import Aperanton.LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D

/-!
# Local Wilson stability after arbitrary exterior replacements

Only one retained field must satisfy the annulus estimate. Replace
all its exterior values at once, and then replace every value in the
inner ball. Under the new conditional Wilson measure, compare every
nonnegative exterior observable with its average before the second
change. The bound is relative, uniform in both replacements and
independent of the size or mass of the test. The argument also
compares the inner observation with its value before the first change.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
  (Relative likelihood likelihood_pos likelihood_continuous likelihood_mass
    likelihood_change retained_positive)
open Aperanton.LocalRelativeMixingForRawWilsonLinksAtFixedRetainedField4D
  (reads touches avoids raw_product_bound)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (pickup pickup_eq retainedWeight)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
  (stapledLinkAct_congr_of_twoBlocks)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_triangle siteInfDist_symm siteInfDist_shiftSite4D_le_one)
open Aperanton.SemiNormLayeredExteriorFadingAndRegionBlockShellLocality4D
  (fineBlock4D_shiftSite4D_siteInfDist_le_one)
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)

namespace Aperanton.StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

private theorem hχ : Continuous chi := continuous_charPlaq G su2FundRep

variable {M N : Fin 4 → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
  {a β : ℝ} {V W T : Link4D M → G} {z : Site4D M} {I R J : ℕ}
  {f k : (Link4D N → SU2Group) → ℝ}

local notation "Q" => (Link4D N → SU2Group)
local notation "L" => (likelihood (Nf := N) chi (a * β))
local notation "p" => (pickup (N := N) (M := M) a β)

theorem one (a β : ℝ) (V : Link4D M → G) :
    pickup (N := N) a β (fun _ ↦ 1) V = 1 := by
  rw [pickup_eq]
  simp only [mul_one]
  exact div_self (retained_positive (N := N) a β V).ne'

theorem nonneg (hk : ∀ U, 0 ≤ k U) (a β : ℝ) (V : Link4D M → G) :
    0 ≤ pickup a β k V := by
  rw [pickup_eq]
  refine div_nonneg ?_ (retained_positive _ _ _).le
  unfold stepStapledWeight
  exact integral_nonneg fun U ↦ mul_nonneg (stapledBlockKer_pos G hχ _ _ _).le
    (mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le (hk U))

theorem positive (a β : ℝ) (V W : Link4D M → G) :
    0 < pickup (N := N) a β (likelihood chi (a * β) V W) V := by
  rw [likelihood_mass]
  exact div_pos (retained_positive _ _ _) (retained_positive _ _ _)

theorem weighted_change (a β : ℝ) (V W : Link4D M → G) (f : Q → ℝ) :
    pickup a β (fun U ↦ likelihood chi (a * β) V W U * f U) V =
      pickup (N := N) a β (likelihood chi (a * β) V W) V * pickup a β f W := by
  exact (div_eq_iff (positive (N := N) a β V W).ne').mp
    (likelihood_change a β V W f) |>.trans (mul_comm _ _)

variable (h : ∀ i, N i = 2 * M i)

def inside (z : Site4D M) (r : ℕ) (e : Link4D N) : Prop :=
  siteInfDist z (fineBlock4D h e.1) ≤ r

def outside (z : Site4D M) (r : ℕ) (e : Link4D N) : Prop :=
  r < siteInfDist z (fineBlock4D h e.1)

theorem support {B : Link4D N → Prop} (a β : ℝ)
    (hs : ∀ e, W e ≠ V e → ∀ k : Link4D N,
      fineBlock4D h k.1 = e.1 ∨ fineBlock4D h k.1 = shiftSite4D e.1 e.2 → B k) :
    reads B (likelihood chi (a * β) V W) := by
  intro U U' hu
  unfold likelihood stapledBlockKer
  rw [← prod_div_distrib,← prod_div_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases he : W e = V e
  · rw [he,div_self (stapledLinkKer_pos G hχ _ _ _ _).ne',
      div_self (stapledLinkKer_pos G hχ _ _ _ _).ne']
  have hi (v) : stapledLinkAct chi (a * β) U e v = stapledLinkAct chi (a * β) U' e v :=
    stapledLinkAct_congr_of_twoBlocks h chi _ e (fun k hk ↦ hu k (hs e he k hk)) v
  have hn : stapledLinkNorm G chi (a * β) U e = stapledLinkNorm G chi (a * β) U' e := by
    unfold stapledLinkNorm
    simp_rw [hi]
  unfold stapledLinkKer
  rw [hi,hi,hn]

theorem inside_likelihood (a β : ℝ)
    (ha : ∀ e, I + 2 < siteInfDist z e.1 → W e = V e) :
    reads (inside h z (I + 3)) (likelihood chi (a * β) V W) := by
  apply support h
  intro e he k hk
  have hx : siteInfDist z e.1 ≤ I + 2 := le_of_not_gt (fun ht ↦ he (ha e ht))
  unfold inside
  rcases hk with h₁|h₁
  · rw [h₁]; omega
  rw [h₁]
  exact (siteInfDist_triangle _ e.1 _).trans
    (by have := siteInfDist_shiftSite4D_le_one e.1 e.2; omega)

theorem outside_likelihood (a β : ℝ)
    (ha : ∀ e, siteInfDist z e.1 ≤ R + 1 → W e = V e) :
    reads (outside h z R) (likelihood chi (a * β) V W) := by
  apply support h
  intro e he k hk
  have hx : R + 1 < siteInfDist z e.1 := lt_of_not_ge (fun ht ↦ he (ha e ht))
  unfold outside
  rcases hk with h₁|h₁
  · rw [h₁]; omega
  rw [h₁]
  have h₂ := siteInfDist_shiftSite4D_le_one e.1 e.2
  rw [siteInfDist_symm] at h₂
  have h₃ := siteInfDist_triangle z (shiftSite4D e.1 e.2) e.1
  omega

theorem local_relative (hgap : I + 5 ≤ R) (hr : Relative L₂ a β h z I R J V)
    (hf : Continuous f) (hk : Continuous k) (hp : ∀ U, 0 ≤ f U) (hq : ∀ U, 0 ≤ k U)
    (hi : reads (inside h z (I + 3)) f) (ho : reads (outside h z R) k) :
    |p (fun U ↦ f U * k U) V - p f V * p k V| ≤
      8 * (1 / 2 : ℝ) ^ J * p f V * p k V := by
  let A : Set (Site4D N) := {x | siteInfDist z (fineBlock4D h x) ≤ I + 4}
  have ha (e) (he : inside h z (I + 3) e) : touches A e := by
    unfold inside at he
    have hm := Nat.add_le_add he (fineBlock4D_shiftSite4D_siteInfDist_le_one h e.1 e.2).2
    exact ⟨he.trans (show I + 3 ≤ I + 4 by omega),(siteInfDist_triangle z _ _).trans hm⟩
  have hd (e) (he : outside h z R e) : avoids A e := by
    unfold outside at he
    have h₂ := (fineBlock4D_shiftSite4D_siteInfDist_le_one h e.1 e.2).2
    rw [siteInfDist_symm] at h₂
    have h₃ := siteInfDist_triangle z (fineBlock4D h (shiftSite4D e.1 e.2)) (fineBlock4D h e.1)
    simp only [avoids,A,Set.mem_ofPred_eq]
    omega
  exact raw_product_bound h A hr hf hk hp hq hi ho ha hd
    (fun e he ↦ mem_filter.mpr ⟨mem_univ _,he⟩)
    (fun e he hm ↦ (show R < siteInfDist z (fineBlock4D h e.1) from he).not_ge
      (mem_filter.mp hm).2)

theorem after_exterior (hgap : I + 5 ≤ R) (hr : Relative L₂ a β h z I R J V)
    (hw : ∀ e, siteInfDist z e.1 ≤ R + 1 → W e = V e)
    (hf : Continuous f) (hk : Continuous k) (hp : ∀ U, 0 ≤ f U) (hq : ∀ U, 0 ≤ k U)
    (hi : reads (inside h z (I + 3)) f) (ho : reads (outside h z R) k) :
    |p (fun U ↦ f U * k U) W - p f V * p k W| ≤
      8 * (1 / 2 : ℝ) ^ J * p f V * p k W := by
  let g : Q → ℝ := fun U ↦ L V W U * k U
  have hg : Continuous g := (likelihood_continuous hχ _ V W).mul hk
  have hn (U) : 0 ≤ g U := mul_nonneg (likelihood_pos hχ _ V W U).le (hq U)
  have ho' : reads (outside h z R) g := fun U U' he ↦
    congrArg₂ (· * ·) (outside_likelihood h a β hw U U' he) (ho U U' he)
  have hh := local_relative h hgap hr hf hg hp hn hi ho'
  have he : (fun U ↦ f U * g U) = fun U ↦ L V W U * (f U * k U) :=
    funext fun U ↦ mul_left_comm _ _ _
  rw [he,weighted_change a β V W (fun U ↦ f U * k U),show p g V = p (L V W) V * p k W from
    weighted_change a β V W k] at hh
  have hx : 0 < p (L V W) V := positive a β V W
  apply le_of_mul_le_mul_left _ hx
  rw [← abs_of_pos hx,← abs_mul,abs_of_pos hx,mul_sub,mul_left_comm (p (L V W) V) (p f V),
    mul_left_comm (p (L V W) V) (8 * (1 / 2 : ℝ) ^ J * p f V)]
  exact hh

theorem local_predictor (hgap : I + 5 ≤ R) (hr : Relative L₂ a β h z I R J V)
    (hw : ∀ e, siteInfDist z e.1 ≤ R + 1 → W e = V e)
    (hf : Continuous f) (hp : ∀ U, 0 ≤ f U) (hi : reads (inside h z (I + 3)) f) :
    |p f W - p f V| ≤ 8 * (1 / 2 : ℝ) ^ J * p f V := by
  have he := after_exterior h hgap hr hw hf
    (show Continuous (fun _ : Q ↦ (1 : ℝ)) from continuous_const) hp
    (fun _ ↦ zero_le_one) hi (fun _ _ _ ↦ rfl)
  simpa only [one,mul_one] using he

private theorem divide_change {x y c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hy : 0 ≤ y)
    (he : 0 ≤ ε) (hs : ε ≤ 1 / 2) (h₁ : |c * x - d * y| ≤ ε * d * y)
    (h₂ : |c - d| ≤ ε * d) : |x - y| ≤ 4 * ε * y := by
  have hz : d ≤ 2 * c := by
    linarith only [(abs_le.mp h₂).1,mul_le_mul_of_nonneg_right hs hd.le]
  apply le_of_mul_le_mul_left _ hc
  rw [← abs_of_pos hc,← abs_mul,abs_of_pos hc,mul_sub]
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  have ha := mul_le_mul_of_nonneg_right h₅ hy
  have hb := mul_le_mul_of_nonneg_right h₆ hy
  have hx := mul_le_mul_of_nonneg_right hz (mul_nonneg he hy)
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hx,h₃,h₄]

theorem after_both (hgap : I + 5 ≤ R) (hr : Relative L₂ a β h z I R J V)
    (hs : 8 * (1 / 2 : ℝ) ^ J ≤ 1 / 2)
    (hw : ∀ e, siteInfDist z e.1 ≤ R + 1 → W e = V e)
    (ht : ∀ e, I + 2 < siteInfDist z e.1 → T e = W e)
    (hk : Continuous k) (hq : ∀ U, 0 ≤ k U) (ho : reads (outside h z R) k) :
    |p k T - p k W| ≤ 4 * (8 * (1 / 2 : ℝ) ^ J) * p k W := by
  have hf : Continuous (L W T) := likelihood_continuous hχ _ W T
  have hp (U : Q) : 0 ≤ L W T U := (likelihood_pos hχ _ W T U).le
  have hi := inside_likelihood h a β ht
  have h₂ := local_predictor h hgap hr hw hf hp hi
  have h₁ := after_exterior h hgap hr hw hf hk hp hq hi ho
  rw [weighted_change a β W T k] at h₁
  have hc : 0 < p (L W T) W := positive a β W T
  have hd : 0 < p (L W T) V := by
    by_contra! hn
    linarith only [(abs_le.mp h₂).2,
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8 * (1 / 2 : ℝ) ^ J) hn,hc,hn]
  exact divide_change hc hd (nonneg hq a β W) (by positivity) hs h₁ h₂


section Family

variable {D : Type} (centres : D → Site4D M)

open Classical in
def replaceOn (centres : D → Site4D M) (r : ℕ) (s : Finset D) (V T : Link4D M → G)
    (e : Link4D M) :=
  if ∃ i ∈ s, siteInfDist (centres i) e.1 ≤ r then T e else V e

omit [∀ i, NeZero (M i)] in
theorem replace_empty (r : ℕ) (V T : Link4D M → G) : replaceOn centres r ∅ V T = V := by
  funext e
  simp [replaceOn]

theorem unchanged [DecidableEq D] {s : Finset D} {i : D} (hi : i ∉ s) (hg : I + 5 ≤ R)
    (hd : ∀ x ∈ insert i s, ∀ y ∈ insert i s, x ≠ y →
      2 * R < siteInfDist (centres x) (centres y)) (V T : Link4D M → G)
    (e : Link4D M) (he : siteInfDist (centres i) e.1 ≤ R + 1) :
    replaceOn centres (I + 2) s V T e = V e := by
  classical
  apply ite_eq_right
  rintro ⟨y,hy,hl⟩
  have hxy := hd i (mem_insert_self _ _) y (mem_insert_of_mem hy)
    (fun hiy ↦ hi (hiy.symm ▸ hy))
  rw [siteInfDist_symm] at hl
  have ht := siteInfDist_triangle (centres i) e.1 (centres y)
  omega

omit [∀ i, NeZero (M i)] in
theorem only_inside [DecidableEq D] (s : Finset D) (i : D) (r : ℕ) (V T : Link4D M → G)
    (e : Link4D M) (he : r < siteInfDist (centres i) e.1) :
    replaceOn centres r (insert i s) V T e = replaceOn centres r s V T e := by
  simp [replaceOn,he.not_ge]

private theorem accumulate {x y t d n : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hn : 0 ≤ n) (hb : (1 - n * d) * t ≤ x) (he : |y - x| ≤ d * x) :
    (1 - (n + 1) * d) * t ≤ y := by
  by_cases h : 1 ≤ d
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [h,mul_nonneg hn hd]) ht).trans hy
  have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (le_of_not_ge h))
  have h₂ := mul_nonneg (mul_nonneg hn (sq_nonneg d)) ht
  linarith only [h₁,h₂,(abs_le.mp he).1]

theorem many_replacements (hgap : I + 5 ≤ R)
    (hs : 8 * (1 / 2 : ℝ) ^ J ≤ 1 / 2) (T : Link4D M → G)
    (hk : Continuous k) (hq : ∀ U, 0 ≤ k U)
    (s : Finset D)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * R < siteInfDist (centres x) (centres y))
    (hr : ∀ i ∈ s, Relative L₂ a β h (centres i) I R J V)
    (ho : ∀ i ∈ s, reads (outside h (centres i) R) k) :
    (1 - s.card * (4 * (8 * (1 / 2 : ℝ) ^ J))) * p k V ≤
      p k (replaceOn centres (I + 2) s V T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [replace_empty]
  | @insert i s hi ih =>
    have hss := subset_insert i s
    have hx := ih (fun x hx y hy ↦ hd x (hss hx) y (hss hy))
      (fun x hx ↦ hr x (hss hx)) (fun x hx ↦ ho x (hss hx))
    have he := after_both h hgap (hr i (mem_insert_self _ _)) hs
      (unchanged centres hi hgap hd V T) (only_inside centres s i (I + 2) V T)
      hk hq (ho i (mem_insert_self _ _))
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact accumulate (nonneg hq _ _ _) (nonneg hq _ _ _) (by positivity)
      (by positivity) hx he

end Family

end Aperanton.StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D
