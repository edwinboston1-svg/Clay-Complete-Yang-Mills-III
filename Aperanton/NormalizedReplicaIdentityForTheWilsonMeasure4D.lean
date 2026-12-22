import Aperanton.LayerReflectionForm4D

/-!
# Normalized replica identity for the continuous Wilson measure

Cut a periodic box of time length `2 * (m + 1)` at two opposite time slices.
With half of each boundary's spatial weight on either side, both slabs have
the same positive symmetric kernel `w`. The joint law of the cuts has density
`w² / Z_half` with respect to two copies of slice Haar probability.

For two independent draws `(x,z)`, `(u,v)` put `a = w(x,z) w(u,v)`,
`b = w(x,v) w(u,z)` and `η = (a - b) / (a + b)`. Swapping the upper slices
in the underlying Haar integral gives the expectation of `2η² / (1 + η²)`
as `1 - exp (-swapDefect4D)`. The proof uses the Wilson slice splitting
and reflection identities at the original continuous weights.
-/

noncomputable section

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerReflectionForm4D

namespace Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

section Chains

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {k l r : X → X → ℝ}

omit [SecondCountableTopology X] in
private lemma positive_average {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le)
    (integrable_of_continuous_compact μ hc)).mpr
  have h : Function.support f = Set.univ := Set.eq_univ_of_forall fun x ↦ (hp x).ne'
  rw [h, measure_univ]
  exact zero_lt_one

/-- Join two open slabs at their common slice. -/
def joinSlabs (k l : X → X → ℝ) (x z : X) : ℝ :=
  ∫ y, k x y * l y z ∂μ

private lemma continuous_join (hk : Continuous (Function.uncurry k))
    (hl : Continuous (Function.uncurry l)) :
    Continuous (Function.uncurry (joinSlabs μ k l)) := by
  refine continuous_integral_compact μ
    (fun p : X × X ↦ fun y ↦ k p.1 y * l y p.2) ?_
  exact (hk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    (hl.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

private lemma join_assoc (hk : Continuous (Function.uncurry k))
    (hl : Continuous (Function.uncurry l)) (hr : Continuous (Function.uncurry r)) :
    joinSlabs μ (joinSlabs μ k l) r = joinSlabs μ k (joinSlabs μ l r) := by
  funext x z
  unfold joinSlabs
  simp_rw [← integral_mul_const, ← integral_const_mul, mul_assoc]
  refine integral_integral_swap (integrable_of_continuous_compact _ ?_)
  exact (hk.comp (continuous_const.prodMk continuous_snd)).mul
    ((hl.comp (continuous_snd.prodMk continuous_fst)).mul
      (hr.comp (continuous_fst.prodMk continuous_const)))

/-- The open kernel of `m + 1` time steps, integrated over `m` interior slices. -/
def slab (k : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => k
  | m + 1 => joinSlabs μ k (slab k m)

lemma continuous_slab (hk : Continuous (Function.uncurry k)) (m : ℕ) :
    Continuous (Function.uncurry (slab μ k m)) := by
  induction m with
  | zero => exact hk
  | succ m ih => exact continuous_join μ hk ih

lemma slab_pos (hk : Continuous (Function.uncurry k)) (hp : ∀ x y, 0 < k x y)
    (m : ℕ) (x z : X) : 0 < slab μ k m x z := by
  induction m generalizing x z with
  | zero => exact hp x z
  | succ m ih =>
    refine positive_average μ (f := fun y ↦ k x y * slab μ k m y z) ?_
      (fun y ↦ mul_pos (hp x y) (ih y z))
    exact (hk.comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_slab μ hk m).comp (continuous_id.prodMk continuous_const))

lemma join_slab (hk : Continuous (Function.uncurry k)) (m n : ℕ) :
    joinSlabs μ (slab μ k m) (slab μ k n) = slab μ k (m + n + 1) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih =>
    rw [show m + 1 + n + 1 = (m + n + 1) + 1 by omega]
    rw [slab, join_assoc μ hk (continuous_slab μ hk m) (continuous_slab μ hk n), ih]
    rfl

lemma slab_symm (hk : Continuous (Function.uncurry k)) (hs : ∀ x y, k x y = k y x)
    (m : ℕ) (x z : X) : slab μ k m x z = slab μ k m z x := by
  induction m generalizing x z with
  | zero => exact hs x z
  | succ m ih =>
    have h := congrFun (congrFun (join_slab μ hk m 0) z) x
    rw [Nat.add_zero] at h
    rw [← h]
    change joinSlabs μ k (slab μ k m) x z = joinSlabs μ (slab μ k m) k z x
    unfold joinSlabs
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change k x y * slab μ k m y z = slab μ k m z y * k y x
    rw [hs x y, ih y z, mul_comm]

private def chain {m : ℕ} (k : X → X → ℝ) (f : Fin (m + 1) → X) (z : X) : ℝ :=
  (∏ i : Fin m, k (f i.castSucc) (f i.succ)) * k (f (Fin.last m)) z

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
private lemma chain_cons {m : ℕ} (x z : X) (f : Fin (m + 1) → X) :
    chain k (consFin x f) z = k x (f 0) * chain k f z := by
  unfold chain
  rw [Fin.prod_univ_succ, mul_assoc]
  rfl

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_chain {m : ℕ} (hk : Continuous (Function.uncurry k))
    {Y : Type*} [TopologicalSpace Y] {f : Y → Fin (m + 1) → X} {z : Y → X}
    (hf : Continuous f) (hz : Continuous z) :
    Continuous (fun y ↦ chain k (f y) (z y)) := by
  refine Continuous.mul (continuous_finsetProd _ fun i _ ↦ ?_) ?_
  · exact hk.comp (((continuous_apply i.castSucc).comp hf).prodMk
      ((continuous_apply i.succ).comp hf))
  · exact hk.comp (((continuous_apply (Fin.last m)).comp hf).prodMk hz)

private lemma split_head (m : ℕ) (f : (Fin (m + 1) → X) → ℝ) (hf : Continuous f) :
    (∫ v, f v ∂Measure.pi (fun _ : Fin (m + 1) ↦ μ)) =
      ∫ x, ∫ t, f (consFin x t) ∂Measure.pi (fun _ : Fin m ↦ μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) 0
  have hmp : MeasurePreserving e.symm
      (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
  have he : ∀ p : X × (Fin m → X), e.symm p = consFin p.1 p.2 := by
    rintro ⟨x,t⟩
    simp [e, MeasurableEquiv.piFinSuccAbove, consFin]
    rfl
  have hi := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
    (integrable_of_continuous_compact _ hf)
  rw [← hmp.integral_comp' f, integral_prod (fun p ↦ f (e.symm p)) hi]
  simp_rw [he]

private lemma chain_integral (hk : Continuous (Function.uncurry k)) (m : ℕ) (x z : X) :
    (∫ t, chain k (consFin x t) z ∂Measure.pi (fun _ : Fin m ↦ μ)) = slab μ k m x z := by
  induction m generalizing x with
  | zero => simp [chain, slab, Fin.last]
  | succ m ih =>
    have hc : Continuous (fun t : Fin (m + 1) → X ↦ chain k (consFin x t) z) := by
      simp_rw [chain_cons]
      exact (hk.comp (continuous_const.prodMk (continuous_apply 0))).mul
        (continuous_chain hk continuous_id continuous_const)
    rw [split_head μ m _ hc]
    simp_rw [chain_cons (m := m) x, consFin_zero, integral_const_mul, ih]
    rfl

private def mid (m n : ℕ) : Fin (n + m + 1) := ⟨m, by omega⟩

private lemma marked_chain (hk : Continuous (Function.uncurry k))
    (m n : ℕ) (x z : X) (f : X → ℝ) (hf : Continuous f) :
    (∫ t, chain k (consFin x t) z * f (t (mid m n))
      ∂Measure.pi (fun _ : Fin (n + m + 1) ↦ μ)) =
      ∫ y, slab μ k m x y * slab μ k n y z * f y ∂μ := by
  have hc (a : ℕ) (u : X) :
      Continuous (fun t : Fin (n + a + 1) → X ↦
        chain k (consFin u t) z * f (t (mid a n))) := by
    simp_rw [chain_cons]
    exact ((hk.comp (continuous_const.prodMk (continuous_apply 0))).mul
      (continuous_chain hk continuous_id continuous_const)).mul
      (hf.comp (continuous_apply _))
  induction m generalizing x with
  | zero =>
    rw [split_head μ n _ (hc 0 x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change (∫ t, chain k (consFin x (consFin y t)) z * f y
      ∂Measure.pi (fun _ : Fin n ↦ μ)) = k x y * slab μ k n y z * f y
    simp_rw [chain_cons (m := n) x, consFin_zero, integral_mul_const,
      integral_const_mul, chain_integral μ hk]
  | succ m ih =>
    refine (split_head μ (n + (m + 1)) _ (hc (m + 1) x)).trans ?_
    change (∫ u, ∫ t, chain k (consFin x (consFin u t)) z * f (t (mid m n))
      ∂Measure.pi (fun _ : Fin (n + m + 1) ↦ μ) ∂μ) =
        ∫ y, joinSlabs μ k (slab μ k m) x y * slab μ k n y z * f y ∂μ
    simp_rw [chain_cons (m := n + m + 1) x, consFin_zero, mul_assoc, integral_const_mul]
    have hi (u : X) :
        (∫ t, chain k (consFin u t) z * f (t (mid m n))
          ∂Measure.pi (fun _ : Fin (n + m + 1) ↦ μ)) =
          ∫ y, slab μ k m u y * (slab μ k n y z * f y) ∂μ := by
      simpa only [mul_assoc] using ih u
    simp_rw [hi, joinSlabs, ← integral_const_mul, ← integral_mul_const, mul_assoc]
    refine integral_integral_swap (integrable_of_continuous_compact _ ?_)
    exact (hk.comp (continuous_const.prodMk continuous_fst)).mul
      ((continuous_slab μ hk m).mul
        (((continuous_slab μ hk n).comp (continuous_snd.prodMk continuous_const)).mul
          (hf.comp continuous_snd)))

private lemma cycle_with_cuts (hk : Continuous (Function.uncurry k)) (m : ℕ) (j : Fin m)
    (F : X × X → ℝ) (hF : Continuous F) :
    (∫ f : ZMod (m + 1) → X, (∏ i, k (f i) (f (i + 1))) *
      F (f ((ZMod.finEquiv (m + 1)) 0), f ((ZMod.finEquiv (m + 1)) j.succ))
      ∂Measure.pi (fun _ : ZMod (m + 1) ↦ μ)) =
      ∫ x, ∫ t, chain k (consFin x t) x * F (x, t j) ∂Measure.pi (fun _ : Fin m ↦ μ) ∂μ := by
  let e := (ZMod.finEquiv (m + 1)).toEquiv
  have hmp := measurePreserving_piCongrLeft (fun _ : ZMod (m + 1) ↦ μ) e
  rw [← hmp.integral_comp']
  have he : ∀ t : Fin (m + 1) → X, (∏ i : ZMod (m + 1),
      k (MeasurableEquiv.piCongrLeft (fun _ ↦ X) e t i)
        (MeasurableEquiv.piCongrLeft (fun _ ↦ X) e t (i + 1))) = chain k t (t 0) := by
    intro t
    rw [← e.prod_comp, Fin.prod_univ_castSucc]
    have hc (i : Fin m) : e i.castSucc + 1 = e i.succ := by
      change (ZMod.finEquiv (m + 1)) i.castSucc + 1 = (ZMod.finEquiv (m + 1)) i.succ
      rw [← map_one (ZMod.finEquiv (m + 1)), ← map_add, Fin.coeSucc_eq_succ]
    have hl : e (Fin.last m) + 1 = e 0 := by
      change (ZMod.finEquiv (m + 1)) _ + 1 = (ZMod.finEquiv (m + 1)) _
      rw [← map_one (ZMod.finEquiv (m + 1)), ← map_add, Fin.last_add_one]
    simp only [hc, hl, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, chain]
  have hev (t : Fin (m + 1) → X) (i : Fin (m + 1)) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ X) e t ((ZMod.finEquiv (m + 1)) i) = t i :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  simp_rw [he, hev]
  rw [split_head μ m (fun t ↦ chain k t (t 0) * F (t 0, t j.succ))
    ((continuous_chain hk continuous_id (continuous_apply 0)).mul
      (hF.comp ((continuous_apply 0).prodMk (continuous_apply j.succ))))]
  rfl

end Chains

section Gluing

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {k w : X → X → ℝ}

/-- Total weight of the two oppositely oriented copies of one symmetric slab. -/
def mass (w : X → X → ℝ) : ℝ :=
  ∫ p : X × X, w p.1 p.2 ^ 2 ∂μ.prod μ

lemma mass_pos (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    0 < mass μ w :=
  positive_average (μ.prod μ) (hw.pow 2) (fun p ↦ pow_pos (hp p.1 p.2) 2)

private lemma double_chain (hk : Continuous (Function.uncurry k))
    (hs : ∀ x y, k x y = k y x) (m : ℕ) (F : X × X → ℝ) (hF : Continuous F) :
    (∫ x, ∫ t, chain k (consFin x t) x * F (x, t (mid m m))
      ∂Measure.pi (fun _ : Fin (m + m + 1) ↦ μ) ∂μ) =
      ∫ p : X × X, slab μ k m p.1 p.2 ^ 2 * F p ∂μ.prod μ := by
  rw [integral_prod (fun p : X × X ↦ slab μ k m p.1 p.2 ^ 2 * F p)
    (integrable_of_continuous_compact _ (((continuous_slab μ hk m).pow 2).mul hF))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine (marked_chain μ hk m m x x (fun y ↦ F (x,y))
    (hF.comp (continuous_const.prodMk continuous_id))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change slab μ k m x y * slab μ k m y x * F (x,y) = slab μ k m x y ^ 2 * F (x,y)
  rw [slab_symm μ hk hs m y x, sq]

/-- Law of the opposite cuts, relative to the two independent slice measures. -/
def endpointLaw (w : X → X → ℝ) : Measure (X × X) :=
  (μ.prod μ).withDensity fun p ↦ ENNReal.ofReal (w p.1 p.2 ^ 2 / mass μ w)

lemma endpointLaw_probability (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    IsProbabilityMeasure (endpointLaw μ w) := by
  have h := mass_pos μ hw hp
  have hd : Continuous (fun p : X × X ↦ w p.1 p.2 ^ 2 / mass μ w) :=
    (hw.pow 2).div_const _
  constructor
  rw [endpointLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact _ hd)
      (Filter.Eventually.of_forall fun p ↦ div_nonneg (sq_nonneg _) h.le),
    integral_div, show (∫ p : X × X, w p.1 p.2 ^ 2 ∂μ.prod μ) = mass μ w from rfl,
    div_self h.ne', ENNReal.ofReal_one]

end Gluing

section Wilson

open Aperanton.LayerBlockSplit4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
  (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]

/-- One step integrates all time links and divides each spatial weight equally
between its two incident steps. -/
def wilsonLayer (x z : Link3D M → G) : ℝ :=
  (∫ τ, tempW G (wilsonP C.wilsonPlaq β) τ x z ∂siteHaar3D G M) *
    (Real.sqrt (spatW G (wilsonP C.wilsonPlaq β) x) *
     Real.sqrt (spatW G (wilsonP C.wilsonPlaq β) z))

lemma wilsonLayer_continuous : Continuous (Function.uncurry (wilsonLayer C β M)) := by
  have hw := continuous_wilsonP (continuous_charPlaq G C.rep) β
  have hsp := (continuous_spatW G (Ms := M) hw).sqrt
  refine Continuous.mul ?_ ((hsp.comp continuous_fst).mul (hsp.comp continuous_snd))
  refine continuous_integral_compact (siteHaar3D G M)
    (fun p : (Link3D M → G) × (Link3D M → G) ↦
      fun τ ↦ tempW G (wilsonP C.wilsonPlaq β) τ p.1 p.2) ?_
  exact continuous_tempW_comp G hw continuous_snd
    (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)

omit [T2Space G] in
lemma wilsonLayer_pos (x z : Link3D M → G) : 0 < wilsonLayer C β M x z := by
  have hsp (v : Link3D M → G) : 0 < spatW G (wilsonP C.wilsonPlaq β) v :=
    Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine mul_pos (positive_average _ ?_ ?_)
    (mul_pos (Real.sqrt_pos.mpr (hsp x)) (Real.sqrt_pos.mpr (hsp z)))
  · exact continuous_tempW_comp G (continuous_wilsonP (continuous_charPlaq G C.rep) β)
      continuous_id continuous_const continuous_const
  · exact fun _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _

omit [T2Space G] in
lemma wilsonLayer_symm (x z : Link3D M → G) :
    wilsonLayer C β M x z = wilsonLayer C β M z x := by
  let e := (Homeomorph.inv (Site3D M → G)).toMeasurableEquiv
  have h : MeasurePreserving e (siteHaar3D G M) (siteHaar3D G M) :=
    measurePreserving_siteHaar3D_inv G
  unfold wilsonLayer
  congr 1
  · rw [← h.integral_comp' (fun τ ↦ tempW G (wilsonP C.wilsonPlaq β) τ x z)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ tempW_inv_swap
      (wilsonP_conj (charPlaq_conj G C.rep) β) (wilsonP_inv (charPlaq_inv G C.rep) β) τ z x)
  · exact mul_comm _ _

open Aperanton.SliceInsertionTrace4D Aperanton.WilsonTimeSymmetries4D

private lemma wilson_cycle (L : ℕ) [NeZero L] (i j : ZMod L)
    (A : (Link3D M → G) × (Link3D M → G) → ℝ) (hA : Continuous A) :
    (∫ U : Link4D (cons4 L M) → G, wilsonBoltzmann4D C.wilsonPlaq β U *
      A (sliceAt i U, sliceAt j U) ∂linkHaar4D G (cons4 L M)) =
      ∫ S : ZMod L → Link3D M → G, (∏ t, wilsonLayer C β M (S t) (S (t + 1))) *
        A (S i, S j) ∂spaceHaar G L M := by
  let w := wilsonP C.wilsonPlaq β
  have hw : ∀ p, Continuous (w p) := continuous_wilsonP (continuous_charPlaq G C.rep) β
  let F := fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
    ∏ t : ZMod L, tempW G w (p.1 t) (p.2 t) (p.2 (t + 1)) * spatW G w (p.2 t)
  have hc : Continuous F := by
    refine continuous_finsetProd _ fun t _ ↦ Continuous.mul ?_ ?_
    · exact continuous_tempW_comp G hw ((continuous_apply t).comp continuous_fst)
        ((continuous_apply t).comp continuous_snd) ((continuous_apply (t + 1)).comp continuous_snd)
    · exact (continuous_spatW G hw).comp ((continuous_apply t).comp continuous_snd)
  let B := fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
    F p * A (p.2 i, p.2 j)
  have hB : Continuous B := hc.mul (hA.comp (((continuous_apply i).comp continuous_snd).prodMk
    ((continuous_apply j).comp continuous_snd)))
  rw [← (measurePreserving_sliceSplit G L M).integral_comp']
  refine Eq.trans ?_ ((integral_prod_symm B
    (integrable_of_continuous_compact ((timeHaar G L M).prod (spaceHaar G L M)) hB)).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [wilsonBoltzmann4D_eq_planeBoltzmann4D G C.wilsonPlaq β,
      planeBoltzmann_sliceSplit, sliceAt_sliceSplit, sliceAt_sliceSplit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
  change (∫ T, F (T,S) * A (S i, S j) ∂timeHaar G L M) =
    (∏ t, wilsonLayer C β M (S t) (S (t + 1))) * A (S i, S j)
  rw [integral_mul_const]
  congr 1
  let f := fun (t : ZMod L) (τ : Site3D M → G) ↦
    tempW G w τ (S t) (S (t + 1)) * spatW G w (S t)
  have hf : ∀ t, Continuous (f t) := fun t ↦
    (continuous_tempW_comp G hw continuous_id continuous_const continuous_const).mul
      continuous_const
  refine (integral_fintype_pi_prod (siteHaar3D G M) f hf).trans ?_
  let a := fun t : ZMod L ↦ Real.sqrt (spatW G w (S t))
  have ha : (∏ t, a (t + 1)) = ∏ t, a t := Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) a
  have hb : (∏ t, spatW G w (S t)) = (∏ t, a t) * ∏ t, a (t + 1) := by
    rw [ha, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ (Real.mul_self_sqrt ?_).symm
    exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  unfold f wilsonLayer
  simp_rw [integral_mul_const, Finset.prod_mul_distrib]
  exact congrArg (fun b ↦ (∏ t, ∫ τ, tempW G w τ (S t) (S (t + 1)) ∂siteHaar3D G M) * b) hb

/-- The integrated Wilson kernel between the two opposite cuts. -/
def wilsonSlab (m : ℕ) := slab (sliceHaar3D G M) (wilsonLayer C β M) m

/-- The two cuts are at times zero and `m+1` on the circle with `2(m+1)` sites. -/
def oppositeCuts (m : ℕ) (U : Link4D (cons4 (m + m + 1 + 1) M) → G) :
    (Link3D M → G) × (Link3D M → G) :=
  (sliceAt ((ZMod.finEquiv (m + m + 1 + 1)) 0) U,
   sliceAt ((ZMod.finEquiv (m + m + 1 + 1)) (mid m m).succ) U)

private lemma integral_at_cuts (m : ℕ) (F : (Link3D M → G) × (Link3D M → G) → ℝ)
    (hF : Continuous F) :
    (∫ U, wilsonBoltzmann4D C.wilsonPlaq β U * F (oppositeCuts M m U)
      ∂linkHaar4D G (cons4 (m + m + 1 + 1) M)) =
      ∫ p, wilsonSlab C β M m p.1 p.2 ^ 2 * F p
        ∂(sliceHaar3D G M).prod (sliceHaar3D G M) := by
  have hc := wilsonLayer_continuous C β M
  exact (wilson_cycle C β M (m + m + 1 + 1) _ _ F hF).trans
    ((cycle_with_cuts _ hc (m + m + 1) (mid m m) F hF).trans
      (double_chain _ hc (wilsonLayer_symm C β M) m F hF))

private lemma partition_at_cuts (m : ℕ) :
    wilsonPartition4D G C.wilsonPlaq β (cons4 (m + m + 1 + 1) M) =
      mass (sliceHaar3D G M) (wilsonSlab C β M m) := by
  simpa only [wilsonPartition4D, mass, mul_one] using
    integral_at_cuts C β M m (fun _ ↦ 1) continuous_const

/-- Every continuous observable of the opposite slices has its exact Wilson
expectation under the endpoint probability measure. -/
theorem ymExpect4D_oppositeCuts (m : ℕ) (F : (Link3D M → G) × (Link3D M → G) → ℝ)
    (hF : Continuous F) :
    ymExpect4D G C.wilsonPlaq β (cons4 (m + m + 1 + 1) M) (fun U ↦ F (oppositeCuts M m U)) =
      ∫ p, F p ∂endpointLaw (sliceHaar3D G M) (wilsonSlab C β M m) := by
  let w := wilsonSlab C β M m
  let μ := sliceHaar3D G M
  have hc := wilsonLayer_continuous C β M
  have hw : Continuous (Function.uncurry w) := continuous_slab μ hc m
  have hp : 0 < mass μ w := mass_pos μ hw (slab_pos μ hc (wilsonLayer_pos C β M) m)
  have hd : Measurable (fun p : (Link3D M → G) × (Link3D M → G) ↦
      ENNReal.ofReal (w p.1 p.2 ^ 2 / mass μ w)) :=
    ((hw.pow 2).div_const (mass μ w)).measurable.ennreal_ofReal
  rw [ymExpect4D, integral_at_cuts C β M m F hF, partition_at_cuts, endpointLaw,
    integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  change w p.1 p.2 ^ 2 * F p / mass μ w =
    (ENNReal.ofReal (w p.1 p.2 ^ 2 / mass μ w)).toReal • F p
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hp.le), smul_eq_mul, div_mul_eq_mul_div]

/-- Two slabs give the periodic Wilson partition function at the original coupling. -/
theorem wilson_partition_eq_mass (m : ℕ) :
    wilsonPartition4D G C.wilsonPlaq β (cons4 (2 * (m + 1)) M) =
      mass (sliceHaar3D G M) (wilsonSlab C β M m) := by
  refine (wilsonPartition4D_congr_sides G
    (congrArg (fun l ↦ cons4 l M) (show 2 * (m + 1) = m + m + 1 + 1 by omega))).trans ?_
  exact partition_at_cuts C β M m

/-- Four slabs give the doubled circle with the same spatial sizes. -/
theorem wilson_doubled_partition_eq_mass (m : ℕ) :
    wilsonPartition4D G C.wilsonPlaq β (cons4 (2 * (2 * (m + 1))) M) =
      mass (sliceHaar3D G M) (joinSlabs (sliceHaar3D G M)
        (wilsonSlab C β M m) (wilsonSlab C β M m)) := by
  unfold wilsonSlab
  rw [join_slab _ (wilsonLayer_continuous C β M)]
  refine (wilsonPartition4D_congr_sides G
    (congrArg (fun l ↦ cons4 l M) (show 2 * (2 * (m + 1)) = 2 * (m + m + 1 + 1) by omega))).trans ?_
  exact wilson_partition_eq_mass C β M (m + m + 1)

end Wilson

section Replicas

variable {X : Type*}

/-- A pair of endpoint pairs, in the order `((x,z),(u,v))`. -/
abbrev Cuts (X : Type*) := (X × X) × (X × X)

def direct (w : X → X → ℝ) (p : Cuts X) := w p.1.1 p.1.2 * w p.2.1 p.2.2

def crossed (w : X → X → ℝ) (p : Cuts X) := w p.1.1 p.2.2 * w p.2.1 p.1.2

/-- The determinant divided by the permanent of the same two-by-two matrix. -/
def eta (w : X → X → ℝ) (p : Cuts X) : ℝ :=
  (direct w p - crossed w p) / (direct w p + crossed w p)

private lemma normalized_algebra {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * ((a - b) / (a + b)) ^ 2 / (1 + ((a - b) / (a + b)) ^ 2) =
      (a - b) ^ 2 / (a ^ 2 + b ^ 2) := by
  have h₁ : 0 < a + b := by positivity
  have h₂ : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_eq_div_iff (by positivity) h₂.ne']
  field_simp
  ring

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Regroup the four independent Haar variables by time boundary. -/
private def regroup : Cuts X ≃ᵐ Cuts X where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : Cuts X ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Cuts X ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    fun_prop

private lemma regroup_preserves :
    MeasurePreserving (regroup (X := X)) ((μ.prod μ).prod (μ.prod μ))
      ((μ.prod μ).prod (μ.prod μ)) := by
  have h := measurePreserving_prodAssoc μ μ μ
  have s : MeasurePreserving (@Prod.swap X X) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have t := h.comp ((s.prod (MeasurePreserving.id μ)).comp h.symm)
  have u := measurePreserving_prodAssoc μ μ (μ.prod μ)
  exact u.symm.comp (((MeasurePreserving.id μ).prod t).comp u)

private lemma exchange_preserves :
    MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (X × X))
      (MeasurableEquiv.prodComm (α := X) (β := X))) ((μ.prod μ).prod (μ.prod μ))
      ((μ.prod μ).prod (μ.prod μ)) :=
  (MeasurePreserving.id (μ.prod μ)).prod Measure.measurePreserving_swap

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] {w : X → X → ℝ}

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
private lemma direct_integral (w : X → X → ℝ) :
    (∫ p : Cuts X, direct w p ^ 2 ∂(μ.prod μ).prod (μ.prod μ)) = mass μ w ^ 2 := by
  rw [sq (mass μ w)]
  simp only [direct, mul_pow, mass]
  exact integral_prod_mul (fun p : X × X ↦ w p.1 p.2 ^ 2)
    (fun p : X × X ↦ w p.1 p.2 ^ 2)

private lemma crossed_integral (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x) :
    (∫ p : Cuts X, direct w p * crossed w p ∂(μ.prod μ).prod (μ.prod μ)) =
      mass μ (joinSlabs μ w w) := by
  let f := fun p : Cuts X ↦ direct w (regroup p) * crossed w (regroup p)
  have hc : Continuous f := by
    change Continuous (fun p : Cuts X ↦ (w p.1.1 p.2.1 * w p.1.2 p.2.2) *
      (w p.1.1 p.2.2 * w p.1.2 p.2.1))
    exact ((hw.comp (by fun_prop : Continuous (fun p : Cuts X ↦ (p.1.1, p.2.1)))).mul
      (hw.comp (by fun_prop : Continuous (fun p : Cuts X ↦ (p.1.2, p.2.2))))).mul
        ((hw.comp (by fun_prop : Continuous (fun p : Cuts X ↦ (p.1.1, p.2.2)))).mul
          (hw.comp (by fun_prop : Continuous (fun p : Cuts X ↦ (p.1.2, p.2.1)))))
  rw [← (regroup_preserves μ).integral_comp']
  refine (integral_prod f (integrable_of_continuous_compact _ hc)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  let g := fun y ↦ w p.1 y * w y p.2
  change (∫ q : X × X, f (p,q) ∂μ.prod μ) = (∫ y, g y ∂μ) ^ 2
  rw [sq, ← integral_prod_mul g g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  change (w p.1 q.1 * w p.2 q.2) * (w p.1 q.2 * w p.2 q.1) =
    (w p.1 q.1 * w q.1 p.2) * (w p.1 q.2 * w q.2 p.2)
  rw [hs p.2 q.1, hs p.2 q.2]
  ring

private lemma law_integral (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (f : Cuts X → ℝ) :
    (∫ p, f p ∂(endpointLaw μ w).prod (endpointLaw μ w)) =
      (∫ p, direct w p ^ 2 * f p ∂(μ.prod μ).prod (μ.prod μ)) / mass μ w ^ 2 := by
  let ρ := fun p : X × X ↦ ENNReal.ofReal (w p.1 p.2 ^ 2 / mass μ w)
  have hm : Measurable ρ := ((hw.pow 2).div_const (mass μ w)).measurable.ennreal_ofReal
  have ht : ∀ᵐ p ∂(μ.prod μ).prod (μ.prod μ), ρ p.1 * ρ p.2 < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h := mass_pos μ hw hp
  change (∫ p, f p ∂((μ.prod μ).withDensity ρ).prod ((μ.prod μ).withDensity ρ)) = _
  rw [prod_withDensity hm hm, integral_withDensity_eq_integral_toReal_smul
    (f := fun p : Cuts X ↦ ρ p.1 * ρ p.2)
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)) ht, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [ρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) h.le),
    smul_eq_mul, direct]
  ring

/-- Swapping the upper endpoints exchanges the straight and crossed products.
The density `a²` stays inside the integral throughout the symmetrization. -/
private lemma exchange_integral (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    (∫ p : Cuts X, direct w p ^ 2 * (2 * eta w p ^ 2 / (1 + eta w p ^ 2))
      ∂(μ.prod μ).prod (μ.prod μ)) =
      (∫ p : Cuts X, direct w p ^ 2 ∂(μ.prod μ).prod (μ.prod μ)) -
      ∫ p : Cuts X, direct w p * crossed w p ∂(μ.prod μ).prod (μ.prod μ) := by
  let ν := (μ.prod μ).prod (μ.prod μ)
  let e : Cuts X ≃ᵐ Cuts X := regroup.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans regroup)
  have hmp : MeasurePreserving e ν ν :=
    (regroup_preserves μ).comp ((exchange_preserves μ).comp (regroup_preserves μ))
  let a := direct w
  let b := crossed w
  have ha : Continuous a := (hw.comp continuous_fst).mul (hw.comp continuous_snd)
  have hb : Continuous b :=
    (hw.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))).mul
      (hw.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)))
  have pa (p : Cuts X) : 0 < a p := mul_pos (hp _ _) (hp _ _)
  have pb (p : Cuts X) : 0 < b p := mul_pos (hp _ _) (hp _ _)
  let f := fun p ↦ a p ^ 2 * ((a p - b p) ^ 2 / (a p ^ 2 + b p ^ 2))
  have hf : Continuous f :=
    (ha.pow 2).mul (((ha.sub hb).pow 2).div ((ha.pow 2).add (hb.pow 2))
      fun p ↦ (add_pos (pow_pos (pa p) 2) (pow_pos (pb p) 2)).ne')
  let g := fun p ↦ f p - (a p ^ 2 - a p * b p)
  have hg (p : Cuts X) : g (e p) = -g p := by
    change b p ^ 2 * ((b p - a p) ^ 2 / (b p ^ 2 + a p ^ 2)) - (b p ^ 2 - b p * a p) =
      -(a p ^ 2 * ((a p - b p) ^ 2 / (a p ^ 2 + b p ^ 2)) - (a p ^ 2 - a p * b p))
    have hd : 0 < a p ^ 2 + b p ^ 2 := add_pos (pow_pos (pa p) 2) (pow_pos (pb p) 2)
    rw [add_comm (b p ^ 2)]
    field_simp
    ring
  have hz : (∫ p, g p ∂ν) = 0 := by
    have he := hmp.integral_comp' g
    simp_rw [hg, integral_neg] at he
    linarith
  have hi := integrable_of_continuous_compact ν (ha.pow 2)
  have hj := integrable_of_continuous_compact ν (ha.mul hb)
  have hi' : Integrable (fun p ↦ a p ^ 2 - a p * b p) ν := hi.sub hj
  unfold g at hz
  rw [integral_sub (integrable_of_continuous_compact ν hf) hi',
    integral_sub (show Integrable (fun p ↦ a p ^ 2) ν from hi)
      (show Integrable (fun p ↦ a p * b p) ν from hj)] at hz
  refine Eq.trans ?_ (sub_eq_zero.mp hz)
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact congrArg (fun t ↦ a p ^ 2 * t) (normalized_algebra (pa p) (pb p))

/-- Normalized continuous replica identity for a positive symmetric slab kernel. -/
theorem replica_identity (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) :
    (∫ p, 2 * eta w p ^ 2 / (1 + eta w p ^ 2) ∂(endpointLaw μ w).prod (endpointLaw μ w)) =
      1 - mass μ (joinSlabs μ w w) / mass μ w ^ 2 := by
  rw [law_integral μ hw hp, exchange_integral μ hw hp, direct_integral, crossed_integral μ hw hs,
    sub_div, div_self (pow_ne_zero 2 (mass_pos μ hw hp).ne')]


omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma eta_continuous (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    Continuous (eta w) := by
  have ha : Continuous (direct w) := (hw.comp continuous_fst).mul (hw.comp continuous_snd)
  have hb : Continuous (crossed w) :=
    (hw.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))).mul
      (hw.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)))
  exact (ha.sub hb).div (ha.add hb) fun p ↦
    (add_pos (mul_pos (hp p.1.1 p.1.2) (hp p.2.1 p.2.2))
      (mul_pos (hp p.1.1 p.2.2) (hp p.2.1 p.1.2))).ne'

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
lemma eta_abs_lt_one (hp : ∀ x y, 0 < w x y) (p : Cuts X) : |eta w p| < 1 := by
  have ha : 0 < direct w p := mul_pos (hp _ _) (hp _ _)
  have hb : 0 < crossed w p := mul_pos (hp _ _) (hp _ _)
  rw [eta, abs_div, abs_of_pos (add_pos ha hb), div_lt_iff₀ (add_pos ha hb), abs_lt]
  constructor <;> linarith

lemma replica_le_twice_second_moment (hw : Continuous (Function.uncurry w))
    (hp : ∀ x y, 0 < w x y) (ν : Measure (Cuts X)) [IsProbabilityMeasure ν] :
    (∫ p, 2 * eta w p ^ 2 / (1 + eta w p ^ 2) ∂ν) ≤ 2 * ∫ p, eta w p ^ 2 ∂ν := by
  have he : Continuous (eta w) := eta_continuous hw hp
  have h2 : Continuous (fun p ↦ 2 * eta w p ^ 2) := continuous_const.mul (he.pow 2)
  have hq : Continuous (fun p ↦ 2 * eta w p ^ 2 / (1 + eta w p ^ 2)) :=
    h2.div (continuous_const.add (he.pow 2)) fun p ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  have hbnd := integral_mono (integrable_of_continuous_compact ν hq)
    (integrable_of_continuous_compact _ h2) (fun p ↦
      div_le_self (mul_nonneg (by norm_num) (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))
  rw [integral_const_mul] at hbnd
  exact hbnd

end Replicas

section PeriodicBoxes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (m : ℕ)

/-- Common spatial sides for the half and full boxes with half-period `2 * (m + 1)`. -/
abbrev spatial (m : ℕ) : Fin 3 → ℕ := fun _ ↦ 2 * (2 * (m + 1))

abbrev WilsonSlice (G : Type*) (m : ℕ) := Link3D (spatial m) → G

/-- The actual normalized Wilson density on opposite boundary fields. -/
def wilsonEndpointLaw : Measure (WilsonSlice G m × WilsonSlice G m) :=
  endpointLaw (sliceHaar3D G (spatial m)) (wilsonSlab C β (spatial m) m)

/-- The measure of two independent pairs of opposite Wilson cuts. -/
def wilsonReplicaLaw : Measure (Cuts (WilsonSlice G m)) :=
  (wilsonEndpointLaw C β m).prod (wilsonEndpointLaw C β m)

theorem wilsonEndpointLaw_probability : IsProbabilityMeasure (wilsonEndpointLaw C β m) :=
  endpointLaw_probability _ (continuous_slab _ (wilsonLayer_continuous C β (spatial m)) m)
    (slab_pos _ (wilsonLayer_continuous C β (spatial m)) (wilsonLayer_pos C β (spatial m)) m)

theorem wilsonReplicaLaw_probability : IsProbabilityMeasure (wilsonReplicaLaw C β m) := by
  let _ := wilsonEndpointLaw_probability C β m
  unfold wilsonReplicaLaw
  infer_instance

/-- Normalized determinant on two independent copies of a Wilson half-box. -/
def wilsonEta : Cuts (WilsonSlice G m) → ℝ := eta (wilsonSlab C β (spatial m) m)

/-- The signed periodic Wilson comparison as the mean of a bounded square.
All positive even half-periods and all nonnegative couplings are included. -/
theorem normalized_replica_identity (hβ : 0 ≤ β) :
    1 - Real.exp (-swapDefect4D G C.wilsonPlaq β (2 * (m + 1))) =
      ∫ p, 2 * wilsonEta C β m p ^ 2 / (1 + wilsonEta C β m p ^ 2)
        ∂wilsonReplicaLaw C β m := by
  have hc := wilsonLayer_continuous C β (spatial m)
  have hw := continuous_slab (sliceHaar3D G (spatial m)) hc m
  have hp := slab_pos (sliceHaar3D G (spatial m)) hc (wilsonLayer_pos C β (spatial m)) m
  have hs := slab_symm (sliceHaar3D G (spatial m)) hc (wilsonLayer_symm C β (spatial m)) m
  refine Eq.trans ?_ (replica_identity _ hw hp hs).symm
  let L := 2 * (m + 1)
  have hC : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hh := wilsonPartition4D_pos G hC β (boxHalf4D L)
  have hf := wilsonPartition4D_pos G hC β (boxFull4D L)
  have hH : boxHalf4D L = cons4 L (spatial m) := boxHalf4D_eq_cons4 L
  have hF : boxFull4D L = cons4 (2 * L) (spatial m) := boxFull4D_eq_cons4 L
  change 1 - Real.exp (-swapDefect4D G C.wilsonPlaq β L) =
    1 - mass (sliceHaar3D G (spatial m)) (joinSlabs (sliceHaar3D G (spatial m))
      (wilsonSlab C β (spatial m) m) (wilsonSlab C β (spatial m) m)) /
        mass (sliceHaar3D G (spatial m)) (wilsonSlab C β (spatial m) m) ^ 2
  have hL : 0 < L := by unfold L; omega
  rw [swapDefect4D, dite_eq_left hL, max_eq_left hβ, neg_sub, Real.exp_sub,
    two_mul, Real.exp_add, Real.exp_log hf, Real.exp_log hh,
    wilsonPartition4D_congr_sides G hH, wilsonPartition4D_congr_sides G hF]
  change 1 - wilsonPartition4D G C.wilsonPlaq β (cons4 (2 * (2 * (m + 1))) (spatial m)) /
    (wilsonPartition4D G C.wilsonPlaq β (cons4 (2 * (m + 1)) (spatial m)) *
     wilsonPartition4D G C.wilsonPlaq β (cons4 (2 * (m + 1)) (spatial m))) = _
  rw [wilson_doubled_partition_eq_mass, wilson_partition_eq_mass, sq]

/-- The average normalized square suffices for the strict Wilson cold threshold. -/
theorem cold_of_replica_second_moment (hβ : 0 ≤ β)
    (h : (∫ p, wilsonEta C β m p ^ 2 ∂wilsonReplicaLaw C β m) ≤ 1 / 162) :
    swapDefect4D G C.wilsonPlaq β (2 * (m + 1)) < 1 / 80 := by
  let _ := wilsonReplicaLaw_probability C β m
  have hc := wilsonLayer_continuous C β (spatial m)
  have hw := continuous_slab (sliceHaar3D G (spatial m)) hc m
  have hp := slab_pos (sliceHaar3D G (spatial m)) hc (wilsonLayer_pos C β (spatial m)) m
  have hbnd : 1 - Real.exp (-swapDefect4D G C.wilsonPlaq β (2 * (m + 1))) ≤
      2 * ∫ p, wilsonEta C β m p ^ 2 ∂wilsonReplicaLaw C β m := by
    rw [normalized_replica_identity C β m hβ]
    exact replica_le_twice_second_moment hw hp _
  have he' : Real.exp (swapDefect4D G C.wilsonPlaq β (2 * (m + 1))) ≤ 81 / 80 := by
    rw [Real.exp_neg, ← one_div] at hbnd
    have hh : (80 : ℝ) / 81 ≤ 1 / Real.exp (swapDefect4D G C.wilsonPlaq β (2 * (m + 1))) := by
      linarith
    have := (le_div_iff₀ (Real.exp_pos _)).mp hh
    linarith
  exact Real.exp_lt_exp.mp (lt_of_le_of_lt he' (by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) / 80 ≠ 0 by norm_num)]))

end PeriodicBoxes

end Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
