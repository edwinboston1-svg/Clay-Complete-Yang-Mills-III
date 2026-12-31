/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WilsonRectanglePairedCollarIncrements4D
import Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

/-!
# After folding, two Wilson cuts over one wire record

The cut likelihood uses the integrated symmetric Wilson slabs. A conditional
kernel may retain unused coordinates. Each replica integrand factors through
the two spatial slices because the whole complement has already been redrawn.
The disintegration hypotheses specify the short law and the wire fibres. The
signed estimate on the integrated covariance is a separate question.
-/

namespace Aperanton.WilsonEdgeOnTwoConditionedCuts4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.WilsonRectanglePairedCollarIncrements4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (cont)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

section Replica

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (K : Measure Ω) [IsProbabilityMeasure K]

/-- K is the short conditional. The prefactor converts its wire law to
the long one and the inner quotient is the conditional likelihood. -/
def twoDraws (D b : Ω → ℝ) (a : ℝ) : ℝ :=
  a * (∫ x, ∫ y, ((D x - D y) * (b x - b y)) / a ∂K ∂K) / 2

theorem twoDraws_eq (D b : Ω → ℝ) (hd : Continuous D) (hb : Continuous b)
    {a : ℝ} (ha : 0 < a) (hm : ∫ x, D x ∂K = a) :
    twoDraws K D b a = ∫ x, (D x - a) * b x ∂K := by
  have id1 : Integrable D K :=
    hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ib : Integrable b K :=
    hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have idb : Integrable (fun x ↦ D x * b x) K :=
    (hd.mul hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have row (x : Ω) :
      (∫ y, (D x - D y) * (b x - b y) / a ∂K) =
      ((D x * b x - D x * (∫ y, b y ∂K)) -
        (a * b x - (∫ y, D y * b y ∂K))) / a := by
    have hc : Integrable (fun y ↦ D x * b x - D x * b y) K :=
      (integrable_const _).sub (ib.const_mul _)
    have he : Integrable (fun y ↦ D y * b x - D y * b y) K :=
      (id1.mul_const _).sub idb
    simp only [integral_div, sub_mul]
    simp only [mul_sub]
    rw [integral_sub hc he,
        integral_sub (integrable_const _) (ib.const_mul _),
        integral_sub (id1.mul_const _) idb, integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_mul_const, hm]
  unfold twoDraws
  simp_rw [row]
  have hc : Integrable (fun x ↦ D x * b x - D x * (∫ y, b y ∂K)) K :=
    idb.sub (id1.mul_const _)
  have he : Integrable (fun x ↦ a * b x - (∫ y, D y * b y ∂K)) K :=
    (ib.const_mul _).sub (integrable_const _)
  rw [integral_div, integral_sub hc he,
      integral_sub idb (id1.mul_const _), integral_sub (ib.const_mul _) (integrable_const _),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul, hm]
  simp only [sub_mul]
  rw [integral_sub idb (ib.const_mul _), integral_const_mul]
  field_simp
  ring

end Replica

abbrev space (N : ℕ) : Fin 3 → ℕ := fun _ ↦ 2 * N
abbrev box (N : ℕ) := cons4 N (space N)
abbrev Config (N : ℕ) := Link4D (box N) → SU2Group
abbrev Slice (N : ℕ) := Link3D (space N) → SU2Group

theorem sides (N : ℕ) : box N = boxHalf4D N := by
  funext i
  fin_cases i <;> rfl

variable {N : ℕ}

def cuts (U : Config N) : Slice N × Slice N :=
  (sliceAt (-(↑(N / 4) : ZMod N)) U, sliceAt (↑(N / 4) : ZMod N) U)

def away (e : Link4D (box N)) : Prop :=
  ¬∃ (s : ZMod N) (a : Link3D (space N)),
    (s = -(↑(N / 4) : ZMod N) ∨ s = ↑(N / 4)) ∧ e = (consSite4D s a.1, a.2.succ)

theorem same_cuts (U V : Config N) (h : ∀ e, ¬away e → U e = V e) :
    cuts U = cuts V := by
  apply Prod.ext
  · funext a
    exact h _ (fun he ↦ he ⟨_, a, Or.inl rfl, rfl⟩)
  · funext a
    exact h _ (fun he ↦ he ⟨_, a, Or.inr rfl, rfl⟩)

theorem cuts_cont : Continuous (cuts (N := N)) :=
  (continuous_sliceAt _).prodMk (continuous_sliceAt _)

theorem off_cuts (U V : Config N) (h : cuts U = cuts V) :
    ∀ e, ¬away e → U e = V e := by
  classical
  intro e he
  unfold away at he
  obtain ⟨s, a, hs, rfl⟩ := not_not.mp he
  rcases hs with rfl | rfl
  · exact congrFun (congrArg Prod.fst h) a
  · exact congrFun (congrArg Prod.snd h) a

/-- Ordered straight product in a spatial slice, with the period already
built into the site shift. -/
def straight (X : Slice N) (a : Fin 3) : ℕ → Site3D (space N) → SU2Group
  | 0, _ => 1
  | k+1, x => X (x,a) * straight X a k (shiftSite3D x a)

theorem straight_cont (a : Fin 3) (k : ℕ) (x : Site3D (space N)) :
    Continuous (fun X : Slice N ↦ straight X a k x) := by
  induction k generalizing x with
  | zero => exact continuous_const
  | succ k ih => exact (continuous_apply (x,a)).mul (ih (shiftSite3D x a))

/-- The chosen enumerated record is fixed before the field and coupling.
The identities below work even without the disjointness used in smoothing. -/
def observe {ι : Type*} (list : ι → Bool × Link3D (space N))
    (p : Slice N × Slice N) (j : ι) : SU2Group :=
  straight (if (list j).1 then p.2 else p.1) (list j).2.2 N (list j).2.1

theorem observe_cont {ι : Type*} (list : ι → Bool × Link3D (space N)) :
    Continuous (observe list) := by
  apply continuous_pi
  intro j
  unfold observe
  by_cases h : (list j).1 = true
  · simp only [ite_eq_left h]
    exact (straight_cont _ _ _).comp continuous_snd
  · simp only [ite_eq_right h]
    exact (straight_cont _ _ _).comp continuous_fst

variable [NeZero N]

def bridge (t : ℝ) (m : ℕ) (U : Config N) : ℝ :=
  wilsonSlab su2GaugeCarrier t (space N) (m-1) (cuts U).1 (cuts U).2

theorem bridge_cont (t : ℝ) (m : ℕ) : Continuous (bridge (N := N) t m) :=
  (continuous_slab (sliceHaar3D SU2Group (space N))
    (wilsonLayer_continuous su2GaugeCarrier t (space N)) (m-1)).comp cuts_cont

theorem bridge_pos (t : ℝ) (m : ℕ) (U : Config N) : 0 < bridge t m U :=
  slab_pos (sliceHaar3D SU2Group (space N))
    (wilsonLayer_continuous su2GaugeCarrier t (space N))
    (wilsonLayer_pos su2GaugeCarrier t (space N)) (m-1) _ _

def shortZ (N : ℕ) [NeZero N] (t : ℝ) := wilsonPartition4D SU2Group chi t (boxHalf4D N)
def longZ (N : ℕ) [NeZero N] (t : ℝ) := wilsonPartition4D SU2Group chi t (boxFull4D N)

/-- For 4 dividing N these are the half-period and three-half-period kernels. -/
def likelihood (N : ℕ) [NeZero N] (t : ℝ) : Obs (box N) :=
  ⟨fun U ↦ shortZ N t * bridge t (3 * N/2) U / (longZ N t * bridge t (N/2) U),
   (continuous_const.mul (bridge_cont t _)).div (continuous_const.mul (bridge_cont t _))
     (fun U ↦ (mul_pos (wilsonPartition4D_pos SU2Group cont t (boxFull4D N))
       (bridge_pos t _ U)).ne')⟩

theorem likelihood_pos (t : ℝ) (U : Config N) : 0 < likelihood N t U :=
  div_pos (mul_pos (wilsonPartition4D_pos SU2Group cont t (boxHalf4D N)) (bridge_pos t _ U))
    (mul_pos (wilsonPartition4D_pos SU2Group cont t (boxFull4D N)) (bridge_pos t _ U))

theorem density_change (t : ℝ) (U : Config N) :
    bridge t (N/2) U ^ 2 / shortZ N t * likelihood N t U =
      bridge t (N/2) U * bridge t (3 * N/2) U / longZ N t := by
  have h : 0 < shortZ N t := wilsonPartition4D_pos SU2Group cont t _
  have f : 0 < longZ N t := wilsonPartition4D_pos SU2Group cont t _
  have b := bridge_pos t (N/2) U
  change _ * (shortZ N t * bridge t (3 * N/2) U / (longZ N t * bridge t (N/2) U)) = _
  field_simp

theorem likelihood_exterior (t : ℝ) : exterior away (likelihood N t) := by
  intro U V h
  simp only [likelihood, ContinuousMap.coe_mk, bridge, same_cuts U V h]

/-- This projection is performed *after* the backward recursion. -/
def cutReading (N : ℕ) [NeZero N] (t : ℝ) (w : ℕ → ℝ) (n : ℕ) : Obs (box N) :=
  redraw t away (folded t w n (cell t (box N)))

theorem reading_exterior (t : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    exterior away (cutReading N t w n) := exterior_redraw t away _

variable {W : Type*} [MeasurableSpace W]

/-- One fixed observation of the two spatial slices. K is a lift of the
conditional cut law. Only functions constant off the cuts are tested.
The hypotheses make no assertion about the size of a response. -/
structure WireLaw (N : ℕ) [NeZero N] (t : ℝ) (wire : Slice N × Slice N → W) where
  marginal : Measure W
  prob : IsProbabilityMeasure marginal
  K : W → Measure (Config N)
  probability : ∀ z, IsProbabilityMeasure (K z)
  onWire : ∀ z, ∀ᵐ U ∂K z, wire (cuts U) = z
  disintegrate : ∀ X : Obs (box N), exterior away X →
    ymExpect4D SU2Group chi t (box N) X = ∫ z, ∫ U, X U ∂K z ∂marginal
  ell : W → ℝ
  pos : ∀ z, 0 < ell z
  mean : ∀ z, ∫ U, likelihood N t U ∂K z = ell z
  regular : Continuous (fun U ↦ ell (wire (cuts U)))

variable {t : ℝ} {wire : Slice N × Slice N → W} (L : WireLaw N t wire)

theorem conditional_normalization (z : W) :
    (∫ U, likelihood N t U / L.ell z ∂L.K z) = 1 := by
  rw [integral_div, L.mean, div_self (L.pos z).ne']

def wireMean : Obs (box N) := ⟨_, L.regular⟩

def forgotten : Obs (box N) := likelihood N t - wireMean L

theorem forgotten_exterior : exterior away (forgotten L) := by
  intro U V h
  change likelihood N t U - L.ell (wire (cuts U)) =
    likelihood N t V - L.ell (wire (cuts V))
  rw [likelihood_exterior t U V h, same_cuts U V h]

def covariance (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ z, twoDraws (L.K z) (likelihood N t) (cutReading N t w n) (L.ell z) ∂L.marginal

theorem after_folding (w : ℕ → ℝ) (n : ℕ) :
    branches t w n 1 true 0 (redraw t (free 0) (forgotten L))
      (redraw t (free 0) (cell t (box N))) = covariance L w n := by
  rw [← paired, ← keep t away _ _ (forgotten_exterior L)]
  let B := cutReading N t w n
  let X : Obs (box N) := forgotten L * B
  have hx : exterior away X := by
    intro U V h
    exact congrArg₂ (· * ·) (forgotten_exterior L U V h) (reading_exterior t w n U V h)
  change ymExpect4D SU2Group chi t (box N) X = _
  rw [L.disintegrate X hx, covariance]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have := L.probability z
  change (∫ U, X U ∂L.K z) = twoDraws (L.K z) (likelihood N t) B (L.ell z)
  rw [twoDraws_eq _ _ _ (likelihood N t).continuous B.continuous (L.pos z) (L.mean z)]
  apply integral_congr_ae
  filter_upwards [L.onWire z] with U hu
  change (likelihood N t U - L.ell (wire (cuts U))) * B U =
    (likelihood N t U - L.ell z) * B U
  rw [hu]

theorem joined (w : ℕ → ℝ) (n : ℕ) :
    bracket t (likelihood N t - 1) (folded t w n (cell t (box N))) =
      covariance L w n +
        bracket t (wireMean L - 1) (folded t w n (cell t (box N))) := by
  rw [← after_folding, ← paired, forgotten, sub_left, sub_left, sub_left]
  ring

section SlabMass

open Aperanton.BondMoveDecimation4D

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Close three slabs against one by first joining the opposite pairs. -/
theorem three_against_one (k : X → X → ℝ) (hc : Continuous (Function.uncurry k))
    (hs : ∀ x y, k x y = k y x) (m : ℕ) :
    (∫ p : X × X, slab μ k m p.1 p.2 * slab μ k ((m+m+1) + m + 1) p.1 p.2 ∂μ.prod μ) =
      mass μ (joinSlabs μ (slab μ k m) (slab μ k m)) := by
  let l := slab μ k m
  let d := slab μ k (m+m+1)
  have hl : Continuous (Function.uncurry l) := continuous_slab μ hc _
  have hd : Continuous (Function.uncurry d) := continuous_slab μ hc _
  have sym (y z : X) : l z y = l y z := slab_symm μ hc hs _ z y
  have h2 : joinSlabs μ l l = d := join_slab μ hc _ _
  rw [mass, join_slab μ hc, integral_prod
    (fun p : X × X ↦ slab μ k m p.1 p.2 * slab μ k ((m+m+1)+m+1) p.1 p.2)
    (integrable_of_continuous_compact _
    (hl.mul (continuous_slab μ hc ((m+m+1) + m + 1)))),
    integral_prod (fun p : X × X ↦ slab μ k (m+m+1) p.1 p.2 ^ 2)
      (integrable_of_continuous_compact _ (hd.pow 2)),
    ← join_slab μ hc (m+m+1) m]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change (∫ y, l x y * (∫ z, d x z * l z y ∂μ) ∂μ) = ∫ z, d x z ^ 2 ∂μ
  simp_rw [← integral_const_mul]
  have hi : Integrable (fun p : X × X ↦ l x p.1 * (d x p.2 * l p.2 p.1)) (μ.prod μ) :=
    integrable_of_continuous_compact _
      ((hl.comp (continuous_const.prodMk continuous_fst)).mul
        ((hd.comp (continuous_const.prodMk continuous_snd)).mul
          (hl.comp (continuous_snd.prodMk continuous_fst))))
  rw [integral_integral_swap (f := fun y z ↦ l x y * (d x z * l z y)) hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z ↦ ?_
  change (∫ y, l x y * (d x z * l z y) ∂μ) = d x z ^ 2
  have hf (y : X) : l x y * (d x z * l z y) = d x z * (l x y * l y z) := by
    rw [sym y z, mul_left_comm]
  simp_rw [hf]
  rw [integral_const_mul]
  change d x z * joinSlabs μ l l x z = _
  rw [h2, sq]

end SlabMass

section Endpoint

open Aperanton.BondMoveDecimation4D

def onCuts (t : ℝ) (m : ℕ) (p : WilsonSlice SU2Group m × WilsonSlice SU2Group m) : ℝ :=
  let k := wilsonSlab su2GaugeCarrier t (spatial m)
  shortZ (2 * (m + 1)) t * k ((m+m+1)+m+1) p.1 p.2 /
    (longZ (2 * (m + 1)) t * k m p.1 p.2)

theorem pullback (t : ℝ) (m : ℕ) (U : Config (2 * (m + 1))) :
    likelihood (2 * (m + 1)) t U = onCuts t m (cuts U) := by
  simp only [likelihood, ContinuousMap.coe_mk, bridge, onCuts,
    show 3*(2 * (m + 1))/2-1 = (m+m+1)+m+1 by omega,
    show 2 * (m + 1)/2-1 = m by omega]

theorem normalized (t : ℝ) (m : ℕ) :
    (∫ p, onCuts t m p ∂wilsonEndpointLaw su2GaugeCarrier t m) = 1 := by
  let μ := sliceHaar3D SU2Group (spatial m)
  let k := wilsonLayer su2GaugeCarrier t (spatial m)
  let l := slab μ k m
  let l' := slab μ k ((m+m+1)+m+1)
  have hc := wilsonLayer_continuous su2GaugeCarrier t (spatial m)
  have hl : Continuous (Function.uncurry l) := continuous_slab μ hc _
  have hp : ∀ x y, 0 < l x y :=
    slab_pos μ hc (wilsonLayer_pos su2GaugeCarrier t (spatial m)) _
  have hh : shortZ (2 * (m + 1)) t = mass μ l := by
    unfold shortZ
    rw [wilsonPartition4D_congr_sides SU2Group (boxHalf4D_eq_cons4 _)]
    exact wilson_partition_eq_mass su2GaugeCarrier t (spatial m) m
  have hf : longZ (2 * (m + 1)) t = mass μ (joinSlabs μ l l) := by
    unfold longZ
    rw [wilsonPartition4D_congr_sides SU2Group (boxFull4D_eq_cons4 _)]
    exact wilson_doubled_partition_eq_mass su2GaugeCarrier t (spatial m) m
  have hm := mass_pos μ hl hp
  have hf0 : 0 < longZ (2 * (m + 1)) t := wilsonPartition4D_pos SU2Group cont t _
  have hd : Measurable (fun p : WilsonSlice SU2Group m × WilsonSlice SU2Group m ↦
      ENNReal.ofReal (l p.1 p.2 ^ 2 / mass μ l)) :=
    ((hl.pow 2).div_const (mass μ l)).measurable.ennreal_ofReal
  change (∫ p, onCuts t m p ∂endpointLaw μ l) = _
  rw [endpointLaw, integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ p, (l p.1 p.2 * l' p.1 p.2) / longZ (2 * (m + 1)) t ∂μ.prod μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun p ↦ ?_
      change (ENNReal.ofReal (l p.1 p.2 ^ 2 / mass μ l)).toReal •
        (shortZ (2 * (m + 1)) t * l' p.1 p.2 / (longZ (2 * (m + 1)) t * l p.1 p.2)) = _
      rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hm.le), smul_eq_mul, hh]
      have hu := hp p.1 p.2
      field_simp
    _ = 1 := by
      rw [integral_div]
      have h3 : (∫ p, l p.1 p.2 * l' p.1 p.2 ∂μ.prod μ) = longZ (2 * (m + 1)) t :=
        (three_against_one μ k hc (wilsonLayer_symm su2GaugeCarrier t (spatial m)) m).trans hf.symm
      rw [h3, div_self hf0.ne']

end Endpoint

end
end Aperanton.WilsonEdgeOnTwoConditionedCuts4D
