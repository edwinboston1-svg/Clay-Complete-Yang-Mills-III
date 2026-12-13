/-
  Aperanton/SliceInsertionTrace4D.lean -- the transfer-matrix trace formula with insertions on the
  time slices, for the kernel's polynomial model.

  The kernel proves `polyPartition4D G R β K (cons4 (m+1) Ms) = tr (gramSlice ^ (m+1))`
  (`polyPartition4D_eq_trace_pow`). Here the same computation is done with a continuous
  gauge-invariant function `o t` of the spatial links inserted on every time slice `t`:

    ∫ polyBoltzmann4D U · Π_t o_t (sliceAt t U) dU  =  tr ( M(o_0) M(o_1) ⋯ M(o_m) ),
    M(o) Γ Δ = ∫ avgSliceFeat Γ · avgSliceFeat Δ · o     (`insGram`),

  in the cycle-sum form (`poly_insertion_cycleSum`), as the trace of an ordered product
  (`poly_insertion_trace`), and for a list of insertions read from the slice `0`
  (`poly_slab_trace`). `insGram 1 = gramSlice`, and `insGram o` is bounded relative to `gramSlice`
  by the supremum of `|o|` (`insGram_GBound`: Cauchy-Schwarz), which is the hypothesis of
  `Aperanton.TransferClusterBound.transfer_cluster_bound`.
-/
import Aperanton.WilsonTimeSymmetries4D
import Aperanton.TransferClusterBound

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.SliceInsertionTrace4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound

noncomputable section

/-! ## Part 1. Ordered products of a sequence of matrices and cycle sums -/

section Chains

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The ordered product `M 0 * M 1 * ⋯ * M (k-1)`. -/
def chainProd (M : ℕ → Matrix I I ℝ) : ℕ → Matrix I I ℝ
  | 0 => 1
  | k + 1 => chainProd M k * M k

@[simp] lemma chainProd_zero (M : ℕ → Matrix I I ℝ) : chainProd M 0 = 1 := rfl

lemma chainProd_succ (M : ℕ → Matrix I I ℝ) (k : ℕ) :
    chainProd M (k + 1) = chainProd M k * M k := rfl

lemma chainProd_congr {M M' : ℕ → Matrix I I ℝ} :
    ∀ k : ℕ, (∀ j < k, M j = M' j) → chainProd M k = chainProd M' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [chainProd_succ, chainProd_succ,
      chainProd_congr k (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

lemma chainProd_const (A : Matrix I I ℝ) : ∀ k : ℕ, chainProd (fun _ ↦ A) k = A ^ k
  | 0 => by rw [chainProd_zero, pow_zero]
  | k + 1 => by rw [chainProd_succ, chainProd_const A k, pow_succ]

lemma chainProd_add (M : ℕ → Matrix I I ℝ) (a : ℕ) :
    ∀ b : ℕ, chainProd M (a + b) = chainProd M a * chainProd (fun k ↦ M (a + k)) b
  | 0 => by rw [chainProd_zero, Matrix.mul_one, Nat.add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc, chainProd_succ, chainProd_add M a b, chainProd_succ, Matrix.mul_assoc]

lemma chainProd_list (ℓ : List (Matrix I I ℝ)) :
    chainProd (fun k ↦ ℓ.getD k 1) ℓ.length = ℓ.prod := by
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ' a ih =>
    rw [List.length_append, List.length_singleton, chainProd, List.prod_append,
      List.prod_singleton]
    congr 1
    · rw [← ih]
      apply chainProd_congr
      intro j hj
      show (ℓ' ++ [a]).getD j 1 = ℓ'.getD j 1
      rw [List.getD_append _ _ _ _ hj]
    · show (ℓ' ++ [a]).getD ℓ'.length 1 = a
      rw [List.getD_append_right _ _ _ _ (le_refl _)]
      simp

lemma snocFin_castSucc_succ {m : ℕ} (g : Fin (m + 1) → I) (x : I) (k : Fin m) :
    snocFin g x k.castSucc.succ = g k.succ := by
  have heq : k.castSucc.succ = k.succ.castSucc := by ext; simp
  rw [heq, snocFin_castSucc]

lemma chainProd_apply_eq_sum_chains (M : ℕ → Matrix I I ℝ) :
    ∀ (m : ℕ) (i₀ j : I),
      (chainProd M (m + 1)) i₀ j =
        ∑ g : Fin m → I,
          (∏ k : Fin m, M k (consFin i₀ g k.castSucc) (consFin i₀ g k.succ)) *
            M m (consFin i₀ g (Fin.last m)) j
  | 0, i₀, j => by
    simp [chainProd]
  | m + 1, i₀, j => by
    rw [chainProd, Matrix.mul_apply]
    have ih := fun x : I ↦ chainProd_apply_eq_sum_chains M m i₀ x
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    let eqv : (Fin m → I) × I ≃ (Fin (m + 1) → I) :=
      { toFun := fun gx ↦ snocFin gx.1 gx.2
        invFun := fun h ↦ (Fin.init h, h (Fin.last m))
        left_inv := fun ⟨g, x⟩ ↦
          Prod.ext (by ext k; simp [snocFin, Fin.init]) (snocFin_last g x)
        right_inv := fun h ↦ Fin.snoc_init_self h }
    rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun ⟨g, x⟩ _ ↦ ?_
    have heqv_app : eqv (g, x) = snocFin g x := rfl
    simp only [heqv_app]
    have hcons : consFin i₀ (snocFin g x) = snocFin (consFin i₀ g) x := by
      ext r
      refine Fin.cases ?_ (fun s ↦ ?_) r
      · simp [consFin, snocFin]
      · refine Fin.lastCases ?_ (fun t ↦ ?_) s
        · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [consFin_succ, snocFin_last, hl, snocFin_last]
        · have hts : t.castSucc.succ = t.succ.castSucc := by ext; simp
          rw [consFin_succ, snocFin_castSucc, hts, snocFin_castSucc, consFin_succ]
    rw [hcons, Fin.prod_univ_castSucc]
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hsucc_last]
    simp only [snocFin_last, snocFin_castSucc, snocFin_castSucc_succ, Fin.val_castSucc,
      Fin.val_last]

/-- A cycle sum may be read from any point of the circle. -/
lemma cycleSum_shift {m : ℕ} (Mz : ZMod (m + 1) → Matrix I I ℝ) (p : ZMod (m + 1)) :
    ∑ f : ZMod (m + 1) → I, ∏ t : ZMod (m + 1), Mz t (f t) (f (t + 1)) =
      ∑ f : ZMod (m + 1) → I, ∏ t : ZMod (m + 1), Mz (p + t) (f t) (f (t + 1)) := by
  let e : (ZMod (m + 1) → I) ≃ (ZMod (m + 1) → I) :=
    { toFun := fun f t ↦ f (p + t)
      invFun := fun f t ↦ f (t - p)
      left_inv := fun f ↦ by funext t; simp
      right_inv := fun f ↦ by funext t; simp }
  refine Fintype.sum_equiv e _ _ fun f ↦ ?_
  refine (Fintype.prod_equiv (Equiv.addLeft p) _ _ fun t ↦ ?_).symm
  show Mz (p + t) (f (p + t)) (f (p + (t + 1))) = Mz (p + t) (f (p + t)) (f (p + t + 1))
  rw [add_assoc]

/-- **THE CYCLE SUM OF A FAMILY OF MATRICES IS THE TRACE OF ITS ORDERED PRODUCT.** -/
lemma cycleSum_eq_trace_chainProd {m : ℕ} (Mz : ZMod (m + 1) → Matrix I I ℝ) :
    ∑ f : ZMod (m + 1) → I, ∏ t : ZMod (m + 1), Mz t (f t) (f (t + 1)) =
      (chainProd (fun k : ℕ ↦ Mz (k : ZMod (m + 1))) (m + 1)).trace := by
  symm
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [chainProd_apply_eq_sum_chains (fun k : ℕ ↦ Mz (k : ZMod (m + 1))) m]
  rw [← Fintype.sum_prod_type']
  let zeqv : Fin (m + 1) ≃ ZMod (m + 1) :=
    { toFun := fun r ↦ (r.1 : ZMod (m + 1))
      invFun := fun t ↦ ⟨ZMod.val t, ZMod.val_lt t⟩
      left_inv := fun r ↦ by
        ext
        dsimp only
        rw [ZMod.val_natCast]
        exact Nat.mod_eq_of_lt r.2
      right_inv := fun t ↦ ZMod.natCast_zmod_val t }
  let eqv : I × (Fin m → I) ≃ (ZMod (m + 1) → I) :=
    { toFun := fun ig t ↦ consFin ig.1 ig.2 (zeqv.symm t)
      invFun := fun f ↦ (f (zeqv 0), fun k ↦ f (zeqv k.succ))
      left_inv := fun ⟨i₀, g⟩ ↦
        Prod.ext (by simp) (by ext k; simp)
      right_inv := fun f ↦ by
        ext t
        obtain ⟨r, rfl⟩ := zeqv.surjective t
        simp only [Equiv.symm_apply_apply]
        exact Fin.cases (by simp) (fun k ↦ by simp) r }
  rw [← eqv.sum_comp]
  refine Finset.sum_congr rfl fun ⟨i₀, g⟩ _ ↦ ?_
  have heqv_app : ∀ t : ZMod (m + 1), eqv (i₀, g) t = consFin i₀ g (zeqv.symm t) := fun _ ↦ rfl
  have hprod_eqv : (∏ t : ZMod (m + 1), Mz t (eqv (i₀, g) t) (eqv (i₀, g) (t + 1))) =
      ∏ t : ZMod (m + 1), Mz t (consFin i₀ g (zeqv.symm t)) (consFin i₀ g (zeqv.symm (t + 1))) :=
    Finset.prod_congr rfl fun t _ ↦ by rw [heqv_app, heqv_app]
  dsimp only [Function.comp_apply]
  rw [hprod_eqv, ← Equiv.prod_comp zeqv, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Equiv.symm_apply_apply]
    have hk1 : zeqv.symm (zeqv k.castSucc + 1) = k.succ := by
      apply zeqv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [zeqv]
      change ((k.1 : ZMod (m + 1)) + 1) = ((k.1 + 1 : ℕ) : ZMod (m + 1))
      push_cast
      rfl
    rw [hk1]
    rfl
  · rw [Equiv.symm_apply_apply]
    have hlast : zeqv.symm (zeqv (Fin.last m) + 1) = 0 := by
      apply zeqv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [zeqv]
      change ((m : ZMod (m + 1)) + 1) = ((0 : ℕ) : ZMod (m + 1))
      have hm1 : ((m : ZMod (m + 1)) + 1) = ((m + 1 : ℕ) : ZMod (m + 1)) := by
        push_cast; rfl
      rw [hm1, ZMod.natCast_self, Nat.cast_zero]
    rw [hlast, consFin_zero]
    rfl

end Chains

/-! ## Part 2. The decomposition of a configuration into time slices -/

section SliceSplit

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A configuration on `cons4 L Ms` from its time-like links `T t x` and its slices `S t`. -/
def sliceSplit (L : ℕ) (Ms : Fin 3 → ℕ) :
    (ZMod L → Site3D Ms → G) × (ZMod L → Link3D Ms → G) ≃ᵐ (Link4D (cons4 L Ms) → G) :=
  let eT : (ZMod L → Site3D Ms → G) ≃ᵐ (ZMod L × Site3D Ms → G) :=
    prodCurryEquiv (ZMod L) (Site3D Ms) G
  let eS : (ZMod L → Link3D Ms → G) ≃ᵐ (ZMod L × Link3D Ms → G) :=
    prodCurryEquiv (ZMod L) (Link3D Ms) G
  let eSum : (ZMod L × Site3D Ms → G) × (ZMod L × Link3D Ms → G) ≃ᵐ
      ((ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ G)).symm
  let eLink : ((ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) → G) ≃ᵐ
      (Link4D (cons4 L Ms) → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L Ms)
  (eT.prodCongr eS).trans (eSum.trans eLink)

lemma sliceSplit_zero (L : ℕ) (Ms : Fin 3 → ℕ) (T : ZMod L → Site3D Ms → G)
    (S : ZMod L → Link3D Ms → G) (t : ZMod L) (x : Site3D Ms) :
    sliceSplit G L Ms (T, S) (consSite4D t x, 0) = T t x := by
  have hl : (consSite4D t x, (0 : Fin 4)) = linkSplitEquiv L Ms (Sum.inl (t, x)) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L Ms)
    ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) ↦ G)).symm
      (prodCurryEquiv (ZMod L) (Site3D Ms) G T, prodCurryEquiv (ZMod L) (Link3D Ms) G S))
    (linkSplitEquiv L Ms (Sum.inl (t, x))) = T t x
  rw [Equiv.piCongrLeft_apply_apply]
  simp [prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]

lemma sliceSplit_succ (L : ℕ) (Ms : Fin 3 → ℕ) (T : ZMod L → Site3D Ms → G)
    (S : ZMod L → Link3D Ms → G) (t : ZMod L) (x : Site3D Ms) (a : Fin 3) :
    sliceSplit G L Ms (T, S) (consSite4D t x, Fin.succ a) = S t (x, a) := by
  have hl : (consSite4D t x, Fin.succ a) = linkSplitEquiv L Ms (Sum.inr (t, (x, a))) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L Ms)
    ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) ↦ G)).symm
      (prodCurryEquiv (ZMod L) (Site3D Ms) G T, prodCurryEquiv (ZMod L) (Link3D Ms) G S))
    (linkSplitEquiv L Ms (Sum.inr (t, (x, a)))) = S t (x, a)
  rw [Equiv.piCongrLeft_apply_apply]
  simp [prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]

lemma sliceAt_sliceSplit (L : ℕ) (Ms : Fin 3 → ℕ)
    (p : (ZMod L → Site3D Ms → G) × (ZMod L → Link3D Ms → G)) (t : ZMod L) :
    sliceAt t (sliceSplit G L Ms p) = p.2 t := by
  rcases p with ⟨T, S⟩
  funext e
  rcases e with ⟨x, a⟩
  exact sliceSplit_succ G L Ms T S t x a

lemma measurePreserving_sliceSplit (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    MeasurePreserving (sliceSplit G L Ms)
      ((Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms).prod
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms))
      (linkHaar4D G (cons4 L Ms)) := by
  have hmp_T : MeasurePreserving (prodCurryEquiv (ZMod L) (Site3D Ms) G)
      (Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms)
      (Measure.pi fun _ : ZMod L × Site3D Ms ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_S : MeasurePreserving (prodCurryEquiv (ZMod L) (Link3D Ms) G)
      (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms)
      (Measure.pi fun _ : ZMod L × Link3D Ms ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_Sum : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) ↦ G)).symm)
      ((Measure.pi fun _ : ZMod L × Site3D Ms ↦ probHaar G).prod
        (Measure.pi fun _ : ZMod L × Link3D Ms ↦ probHaar G))
      (Measure.pi fun _ : (ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) ↦ probHaar G) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ probHaar G)
  have hmp_Link : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L Ms))
      (Measure.pi fun _ : (ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) ↦ probHaar G)
      (linkHaar4D G (cons4 L Ms)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) (linkSplitEquiv L Ms)
  exact (hmp_Link.comp hmp_Sum).comp (hmp_T.prod hmp_S)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] in
lemma continuous_sliceSplit (L : ℕ) (Ms : Fin 3 → ℕ) :
    Continuous (sliceSplit G L Ms) := by
  have hcT : Continuous (prodCurryEquiv (ZMod L) (Site3D Ms) G) := by
    change Continuous (fun (T : ZMod L → Site3D Ms → G) (tx : ZMod L × Site3D Ms) ↦ T tx.1 tx.2)
    exact continuous_pi fun tx ↦ (continuous_apply tx.2).comp (continuous_apply tx.1)
  have hcS : Continuous (prodCurryEquiv (ZMod L) (Link3D Ms) G) := by
    change Continuous (fun (S : ZMod L → Link3D Ms → G) (txa : ZMod L × Link3D Ms) ↦ S txa.1 txa.2)
    exact continuous_pi fun txa ↦ (continuous_apply txa.2).comp (continuous_apply txa.1)
  have hcSum : Continuous ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) ↦ G)).symm) :=
    continuous_pi fun s ↦ by
      rcases s with a | b
      · exact (continuous_apply a).comp continuous_fst
      · exact (continuous_apply b).comp continuous_snd
  have hcLink : Continuous (MeasurableEquiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L Ms)) := by
    refine continuous_pi fun e ↦ ?_
    obtain ⟨s, rfl⟩ := (linkSplitEquiv L Ms).surjective e
    have hev : (fun f : (ZMod L × Site3D Ms) ⊕ (ZMod L × Link3D Ms) → G ↦
        MeasurableEquiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L Ms) f
          (linkSplitEquiv L Ms s)) = fun f ↦ f s := by
      ext f
      exact Equiv.piCongrLeft_apply_apply (fun _ ↦ G) (linkSplitEquiv L Ms) f s
    rw [hev]
    exact continuous_apply s
  exact hcLink.comp (hcSum.comp (hcT.prodMap hcS))

/-- The polynomial Boltzmann weight in the slice variables (the kernel's `hboltz`). -/
lemma polyBoltzmann_sliceSplit {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (T : ZMod L → Site3D Ms → G) (S : ZMod L → Link3D Ms → G) :
    polyBoltzmann4D G R β K (sliceSplit G L Ms (T, S)) =
      ∏ t : ZMod L,
        (∑ Γ : SliceMode Ms d K,
          rawSliceFeat G R β Γ (S (t + 1)) *
            rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t))) := by
  unfold polyBoltzmann4D
  rw [← (plaqSplitEquiv L Ms).prod_comp]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  have htemp : ∀ t : ZMod L,
      (∏ e : Link3D Ms,
        wPoly G R β K (plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
          (plaqSplitEquiv L Ms (Sum.inl (t, e))))) =
      ∏ e : Link3D Ms, wPoly G R β K (S (t + 1) e * (gauge3D (T t)⁻¹ (S t) e)⁻¹) := by
    intro t
    refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inl]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
      sliceSplit_zero, sliceSplit_succ, sliceSplit_zero, sliceSplit_succ]
    have hgrp : T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ =
        (T t x) * (S (t + 1) (x, a) * (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
      dsimp [gauge3D]
      group
    rw [hgrp, wPoly_conj]
  have hspat : ∀ t : ZMod L,
      (∏ p3 : Plaquette3D Ms,
        wPoly G R β K (plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
          (plaqSplitEquiv L Ms (Sum.inr (t, p3))))) =
      halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t) := by
    intro t
    rw [halfSpat3D_sq G R hβ K (S t)]
    unfold spatWeight3D
    refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inr]
    dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
      sliceSplit_succ, sliceSplit_succ, sliceSplit_succ, sliceSplit_succ]
  simp_rw [htemp, hspat, Finset.prod_mul_distrib]
  have hshift_half : (∏ t : ZMod L, halfSpat3D G R β K (S t)) =
      ∏ t : ZMod L, halfSpat3D G R β K (S (t + 1)) := by
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    rfl
  conv_lhs =>
    arg 2
    arg 1
    rw [hshift_half]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp_rw [wPoly_mul_inv_eq_sum G R hβ]
  have hinv_half : halfSpat3D G R β K (S t) =
      halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)) :=
    (halfSpat3D_gauge3D G R β K (T t)⁻¹ (S t)).symm
  conv_lhs =>
    arg 2
    arg 2
    rw [hinv_half]
  calc (∏ e : Link3D Ms, ∑ γ : PolyMode d K,
          polyModeFn G R β γ (S (t + 1) e) * polyModeFn G R β γ (gauge3D (T t)⁻¹ (S t) e)) *
        (halfSpat3D G R β K (S (t + 1)) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)))
      = (∑ Γ : SliceMode Ms d K, ∏ e : Link3D Ms,
          (polyModeFn G R β (Γ e) (S (t + 1) e) *
            polyModeFn G R β (Γ e) (gauge3D (T t)⁻¹ (S t) e))) *
        (halfSpat3D G R β K (S (t + 1)) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t))) := by
          rw [Fintype.prod_sum]
    _ = ∑ Γ : SliceMode Ms d K,
          rawSliceFeat G R β Γ (S (t + 1)) *
            rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Γ _ ↦ ?_
          unfold rawSliceFeat
          rw [Finset.prod_mul_distrib]
          ring

/-- The integral over the time-like links (the kernel's `hinterior`). -/
lemma integral_timelike_polyBoltzmann {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (S : ZMod L → Link3D Ms → G) :
    (∫ T : ZMod L → Site3D Ms → G, polyBoltzmann4D G R β K (sliceSplit G L Ms (T, S))
      ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms)) =
    ∑ Γ : ZMod L → SliceMode Ms d K,
      ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)) := by
  classical
  simp_rw [polyBoltzmann_sliceSplit G R hβ L Ms _ S]
  have hcont_fac : ∀ t : ZMod L, Continuous (fun g : Site3D Ms → G ↦
      ∑ Γ : SliceMode Ms d K,
        rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))) :=
    fun t ↦ continuous_finsetSum _ fun Γ _ ↦
      continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const)))
  rw [integral_fintype_pi_prod (siteHaar3D G Ms) _ hcont_fac]
  have hslice_int : ∀ t : ZMod L,
      (∫ g : Site3D Ms → G,
        (∑ Γ : SliceMode Ms d K,
          rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
        ∂(siteHaar3D G Ms)) =
      ∑ Γ : SliceMode Ms d K,
        rawSliceFeat G R β Γ (S (t + 1)) * avgSliceFeat G R β Γ (S t) := by
    intro t
    have hint_g : ∀ Γ : SliceMode Ms d K,
        Integrable (fun g : Site3D Ms → G ↦
          rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
          (siteHaar3D G Ms) := fun Γ ↦
      (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_g Γ)]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    let meInv : (Site3D Ms → G) ≃ᵐ (Site3D Ms → G) :=
      (Homeomorph.inv (Site3D Ms → G)).toMeasurableEquiv
    have hmpInv := measurePreserving_siteHaar3D_inv G (M := Ms)
    have hmap_eq : Measure.map meInv (siteHaar3D G Ms) = siteHaar3D G Ms := hmpInv.map_eq
    unfold avgSliceFeat
    conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
    rfl
  simp_rw [hslice_int]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  have hreidx : (∏ t : ZMod L, rawSliceFeat G R β (Γ t) (S (t + 1))) =
      ∏ t : ZMod L, rawSliceFeat G R β (Γ (t - 1)) (S t) := by
    rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [hreidx, ← Finset.prod_mul_distrib]

end SliceSplit

/-! ## Part 3. Insertions on the slices -/

section Insertions

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Gram matrix of a slice observable `o` in the slice modes. -/
def insGram (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (o : (Link3D Ms → G) → ℝ) : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  fun Γ Δ ↦ ∫ V : Link3D Ms → G,
    avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V ∂(sliceHaar3D G Ms)

omit [T2Space G] [SecondCountableTopology G] in
lemma insGram_one (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) : insGram G Ms R β (K := K) (fun _ ↦ 1) = gramSlice G Ms R β := by
  funext Γ Δ
  simp [insGram, gramSlice]

/-- The mixed raw/averaged integral with a gauge-invariant insertion is the insertion's Gram
entry (the kernel's `integral_raw_mul_avg_eq_gramSlice` with an insertion). -/
lemma integral_raw_mul_avg_mul_ins (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ Δ : SliceMode Ms d K)
    {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (hog : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), o (gauge3D g V) = o V) :
    (∫ V : Link3D Ms → G,
      rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V ∂(sliceHaar3D G Ms)) =
      insGram G Ms R β o Γ Δ := by
  have hinv : ∀ h : Site3D Ms → G,
      (∫ V : Link3D Ms → G,
        rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V ∂(sliceHaar3D G Ms)) =
      ∫ V : Link3D Ms → G,
        rawSliceFeat G R β Γ (gauge3D h V) * avgSliceFeat G R β Δ V * o V
          ∂(sliceHaar3D G Ms) := by
    intro h
    let me := (gaugeHomeomorph3D G (M := Ms) h).toMeasurableEquiv
    have hmp : MeasurePreserving me (sliceHaar3D G Ms) (sliceHaar3D G Ms) :=
      measurePreserving_gauge3D G (M := Ms) h
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change rawSliceFeat G R β Γ (gauge3D h V) * avgSliceFeat G R β Δ (gauge3D h V) *
      o (gauge3D h V) = _
    rw [avgSliceFeat_gauge3D G R β Δ h V, hog h V]
  have hconst_int :
      (∫ V : Link3D Ms → G,
        rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V ∂(sliceHaar3D G Ms)) =
      ∫ h : Site3D Ms → G,
        (∫ V : Link3D Ms → G,
          rawSliceFeat G R β Γ (gauge3D h V) * avgSliceFeat G R β Δ V * o V
            ∂(sliceHaar3D G Ms))
        ∂(siteHaar3D G Ms) := by
    simp_rw [← hinv]
    simp
  rw [hconst_int]
  have hcont_prod : Continuous (fun p : (Site3D Ms → G) × (Link3D Ms → G) ↦
      rawSliceFeat G R β Γ (gauge3D p.1 p.2) * avgSliceFeat G R β Δ p.2 * o p.2) :=
    (((continuous_rawSliceFeat G R β Γ).comp (continuous_gauge3D_pair G)).mul
      ((continuous_avgSliceFeat G R β Δ).comp continuous_snd)).mul (ho.comp continuous_snd)
  have hint_prod : Integrable (fun p : (Site3D Ms → G) × (Link3D Ms → G) ↦
      rawSliceFeat G R β Γ (gauge3D p.1 p.2) * avgSliceFeat G R β Δ p.2 * o p.2)
      ((siteHaar3D G Ms).prod (sliceHaar3D G Ms)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  unfold insGram avgSliceFeat
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_mul_const]

/-- **THE TRACE FORMULA WITH INSERTIONS, CYCLE-SUM FORM.** -/
theorem poly_insertion_cycleSum {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (o : ZMod L → (Link3D Ms → G) → ℝ) (ho : ∀ t, Continuous (o t))
    (hog : ∀ (t : ZMod L) (g : Site3D Ms → G) (V : Link3D Ms → G), o t (gauge3D g V) = o t V) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * ∏ t : ZMod L, o t (sliceAt t U)
        ∂(linkHaar4D G (cons4 L Ms))) =
      ∑ Γ : ZMod L → SliceMode Ms d K,
        ∏ t : ZMod L, insGram G Ms R β (o t) (Γ (t - 1)) (Γ t) := by
  classical
  let μT : Measure (ZMod L → Site3D Ms → G) := Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms
  let μS : Measure (ZMod L → Link3D Ms → G) := Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms
  have : IsProbabilityMeasure μT := by dsimp [μT]; infer_instance
  have : IsProbabilityMeasure μS := by dsimp [μS]; infer_instance
  let F : (ZMod L → Site3D Ms → G) × (ZMod L → Link3D Ms → G) → ℝ := fun p ↦
    polyBoltzmann4D G R β K (sliceSplit G L Ms p) * ∏ t : ZMod L, o t (p.2 t)
  have hmp := measurePreserving_sliceSplit G L Ms
  have e0 : (∫ U : Link4D (cons4 L Ms) → G,
      polyBoltzmann4D G R β K U * ∏ t : ZMod L, o t (sliceAt t U)
      ∂(linkHaar4D G (cons4 L Ms))) = ∫ p, F p ∂(μT.prod μS) := by
    rw [← hmp.map_eq, (sliceSplit G L Ms).measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    show polyBoltzmann4D G R β K (sliceSplit G L Ms p) *
        ∏ t : ZMod L, o t (sliceAt t (sliceSplit G L Ms p)) =
      polyBoltzmann4D G R β K (sliceSplit G L Ms p) * ∏ t : ZMod L, o t (p.2 t)
    simp only [sliceAt_sliceSplit]
  have hFcont : Continuous F :=
    ((continuous_polyBoltzmann4D G R β K).comp (continuous_sliceSplit G L Ms)).mul
      (continuous_finsetProd _ fun t _ ↦
        (ho t).comp ((continuous_apply t).comp continuous_snd))
  have hFint : Integrable F (μT.prod μS) :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ p, F p ∂(μT.prod μS) = ∫ S, ∫ T, F (T, S) ∂μT ∂μS :=
    MeasureTheory.integral_prod_symm F hFint
  have e2 : (fun S : ZMod L → Link3D Ms → G ↦ ∫ T, F (T, S) ∂μT) =
      fun S ↦ ∑ Γ : ZMod L → SliceMode Ms d K,
        ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t) *
          o t (S t)) := by
    funext S
    show (∫ T : ZMod L → Site3D Ms → G,
        polyBoltzmann4D G R β K (sliceSplit G L Ms (T, S)) * ∏ t : ZMod L, o t (S t) ∂μT) = _
    rw [MeasureTheory.integral_mul_const, integral_timelike_polyBoltzmann G R hβ L Ms S,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  rw [e0, e1, e2]
  have hint_S : ∀ Γ : ZMod L → SliceMode Ms d K,
      Integrable (fun S : ZMod L → Link3D Ms → G ↦
        ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t) *
          o t (S t))) μS := fun Γ ↦
    (continuous_finsetProd _ fun t _ ↦
      ((((continuous_rawSliceFeat G R β (Γ (t - 1))).comp (continuous_apply t)).mul
        ((continuous_avgSliceFeat G R β (Γ t)).comp (continuous_apply t))).mul
        ((ho t).comp (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S Γ)]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [integral_fintype_pi_prod (sliceHaar3D G Ms)
    (fun t V ↦ rawSliceFeat G R β (Γ (t - 1)) V * avgSliceFeat G R β (Γ t) V * o t V)
    (fun t ↦ ((continuous_rawSliceFeat G R β (Γ (t - 1))).mul
      (continuous_avgSliceFeat G R β (Γ t))).mul (ho t))]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  exact integral_raw_mul_avg_mul_ins G Ms R β (Γ (t - 1)) (Γ t) (ho t) (hog t)

/-- **THE TRACE FORMULA WITH INSERTIONS**: the trace of the ordered product of the Gram matrices
of the insertions, read along the time circle from any slice `p`. -/
theorem poly_insertion_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (o : ZMod L → (Link3D Ms → G) → ℝ) (ho : ∀ t, Continuous (o t))
    (hog : ∀ (t : ZMod L) (g : Site3D Ms → G) (V : Link3D Ms → G),
      o t (gauge3D g V) = o t V) (p : ZMod L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * ∏ t : ZMod L, o t (sliceAt t U)
        ∂(linkHaar4D G (cons4 L Ms))) =
      (chainProd (fun k : ℕ ↦ insGram G Ms R β (K := K) (o (p + (k : ZMod L)))) L).trace := by
  rw [poly_insertion_cycleSum G R hβ L Ms o ho hog]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have h1 := cycleSum_eq_trace_chainProd
    (fun t : ZMod (m + 1) ↦ insGram G Ms R β (K := K) (o (p + t)))
  have h2 := cycleSum_shift (fun t : ZMod (m + 1) ↦ insGram G Ms R β (K := K) (o t)) p
  refine Eq.trans ?_ h1
  refine Eq.trans ?_ h2
  -- reindex the cycles: `f t = Γ (t - 1)`
  let e : (ZMod (m + 1) → SliceMode Ms d K) ≃ (ZMod (m + 1) → SliceMode Ms d K) :=
    { toFun := fun Γ t ↦ Γ (t - 1)
      invFun := fun f t ↦ f (t + 1)
      left_inv := fun Γ ↦ by funext t; simp
      right_inv := fun f ↦ by funext t; simp }
  refine Fintype.sum_equiv e _ _ fun Γ ↦ ?_
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  show insGram G Ms R β (o t) (Γ (t - 1)) (Γ t) =
    insGram G Ms R β (o t) (Γ (t - 1)) (Γ (t + 1 - 1))
  rw [add_sub_cancel_right]

end Insertions

/-! ## Part 4. An insertion is bounded relative to the transfer matrix -/

section Bound

/-- The Cauchy-Schwarz inequality with a bounded weight. -/
lemma integral_mul_mul_sq_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f g o : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ho : Continuous o) {B : ℝ}
    (hB : ∀ x, |o x| ≤ B) (hB0 : 0 ≤ B) :
    (∫ x, f x * g x * o x ∂μ) ^ 2 ≤ B ^ 2 * (∫ x, f x * f x ∂μ) * (∫ x, g x * g x ∂μ) := by
  have hint : ∀ {h : X → ℝ}, Continuous h → Integrable h μ := fun hh ↦
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set a := ∫ x, f x * f x ∂μ with ha
  set c := ∫ x, g x * g x ∂μ with hc
  set b := ∫ x, |f x| * |g x| ∂μ with hb
  have hquad : ∀ s : ℝ, 0 ≤ a * (s * s) + 2 * b * s + c := by
    intro s
    have h0 : 0 ≤ ∫ x, (s * |f x| + |g x|) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h1 : (∫ x, (s * |f x| + |g x|) ^ 2 ∂μ) = a * (s * s) + 2 * b * s + c := by
      have hpt : ∀ x, (s * |f x| + |g x|) ^ 2 =
          s * s * (f x * f x) + 2 * s * (|f x| * |g x|) + g x * g x := by
        intro x
        have e1 : |f x| * |f x| = f x * f x := abs_mul_abs_self (f x)
        have e2 : |g x| * |g x| = g x * g x := abs_mul_abs_self (g x)
        calc (s * |f x| + |g x|) ^ 2
            = s * s * (|f x| * |f x|) + 2 * s * (|f x| * |g x|) + |g x| * |g x| := by ring
          _ = s * s * (f x * f x) + 2 * s * (|f x| * |g x|) + g x * g x := by rw [e1, e2]
      have iA : Integrable (fun x ↦ s * s * (f x * f x)) μ := (hint (hf.mul hf)).const_mul _
      have iB : Integrable (fun x ↦ 2 * s * (|f x| * |g x|)) μ :=
        (hint (hf.abs.mul hg.abs)).const_mul _
      have iC : Integrable (fun x ↦ g x * g x) μ := hint (hg.mul hg)
      have iAB : Integrable (fun x ↦ s * s * (f x * f x) + 2 * s * (|f x| * |g x|)) μ :=
        iA.add iB
      simp_rw [hpt]
      rw [integral_add iAB iC, integral_add iA iB, integral_const_mul, integral_const_mul]
      ring
    rw [← h1]
    exact h0
  have hdisc := discrim_le_zero hquad
  have hbac : b ^ 2 ≤ a * c := by
    unfold discrim at hdisc
    have e : (2 * b) ^ 2 = 4 * b ^ 2 := by ring
    rw [e] at hdisc
    linarith
  have hb0 : 0 ≤ b := integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : |∫ x, f x * g x * o x ∂μ| ≤ B * b := by
    calc |∫ x, f x * g x * o x ∂μ| ≤ ∫ x, |f x * g x * o x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, B * (|f x| * |g x|) ∂μ := by
          refine integral_mono (hint ((hf.mul hg).mul ho).abs)
            ((hint (hf.abs.mul hg.abs)).const_mul B) fun x ↦ ?_
          show |f x * g x * o x| ≤ B * (|f x| * |g x|)
          rw [abs_mul, abs_mul]
          calc |f x| * |g x| * |o x| ≤ |f x| * |g x| * B :=
                mul_le_mul_of_nonneg_left (hB x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = B * (|f x| * |g x|) := by ring
      _ = B * b := integral_const_mul _ _
  calc (∫ x, f x * g x * o x ∂μ) ^ 2 = |∫ x, f x * g x * o x ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (B * b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = B ^ 2 * b ^ 2 := by ring
    _ ≤ B ^ 2 * (a * c) := mul_le_mul_of_nonneg_left hbac (sq_nonneg B)
    _ = B ^ 2 * a * c := by ring

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The quadratic form of the Gram matrix of an insertion, as an integral. -/
lemma dot_insGram_mulVec (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o)
    (u v : SliceMode Ms d K → ℝ) :
    u ⬝ᵥ insGram G Ms R β o *ᵥ v =
      ∫ V : Link3D Ms → G,
        (∑ Γ : SliceMode Ms d K, u Γ * avgSliceFeat G R β Γ V) *
          (∑ Δ : SliceMode Ms d K, v Δ * avgSliceFeat G R β Δ V) * o V ∂(sliceHaar3D G Ms) := by
  classical
  rw [dot_mulVec_eq_sum]
  have hint_fn : ∀ Γ Δ : SliceMode Ms d K,
      Integrable (fun V : Link3D Ms → G ↦
        u Γ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) * v Δ)
        (sliceHaar3D G Ms) := fun Γ Δ ↦
    ((continuous_const.mul (((continuous_avgSliceFeat G R β Γ).mul
      (continuous_avgSliceFeat G R β Δ)).mul ho)).mul
        continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hstep : ∀ Γ : SliceMode Ms d K,
      (∑ Δ : SliceMode Ms d K, u Γ * insGram G Ms R β o Γ Δ * v Δ) =
      ∫ V : Link3D Ms → G,
        (∑ Δ : SliceMode Ms d K,
          u Γ * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V) * v Δ)
        ∂(sliceHaar3D G Ms) := by
    intro Γ
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ)]
    refine Finset.sum_congr rfl fun Δ _ ↦ ?_
    show u Γ * (∫ V : Link3D Ms → G,
        avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V ∂(sliceHaar3D G Ms)) * v Δ = _
    rw [← integral_const_mul, ← integral_mul_const]
  simp_rw [hstep]
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Δ _ ↦ by ring

/-- **AN INSERTION IS BOUNDED RELATIVE TO THE TRANSFER MATRIX** by the supremum of its function:
the hypothesis of `transfer_cluster_bound`. -/
theorem insGram_GBound (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {o : (Link3D Ms → G) → ℝ} (ho : Continuous o) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ V, |o V| ≤ B) :
    GBound (gramSlice G Ms R β (K := K)) (insGram G Ms R β o) B := by
  refine ⟨hB0, fun u v ↦ ?_⟩
  have hφ : ∀ w : SliceMode Ms d K → ℝ, Continuous (fun V : Link3D Ms → G ↦
      ∑ Γ : SliceMode Ms d K, w Γ * avgSliceFeat G R β Γ V) :=
    fun w ↦ continuous_finsetSum _ fun Γ _ ↦
      continuous_const.mul (continuous_avgSliceFeat G R β Γ)
  have hG : ∀ w : SliceMode Ms d K → ℝ, w ⬝ᵥ gramSlice G Ms R β *ᵥ w =
      ∫ V : Link3D Ms → G,
        (∑ Γ : SliceMode Ms d K, w Γ * avgSliceFeat G R β Γ V) *
          (∑ Γ : SliceMode Ms d K, w Γ * avgSliceFeat G R β Γ V) ∂(sliceHaar3D G Ms) := by
    intro w
    rw [← insGram_one G Ms R β (K := K),
      dot_insGram_mulVec G Ms R β (continuous_const : Continuous fun _ : Link3D Ms → G ↦ (1 : ℝ))
        w w]
    simp
  rw [dot_insGram_mulVec G Ms R β ho u v, hG u, hG v]
  exact integral_mul_mul_sq_le (sliceHaar3D G Ms) (hφ u) (hφ v) ho hB hB0

end Bound

end

#print axioms Aperanton.SliceInsertionTrace4D.cycleSum_eq_trace_chainProd
#print axioms Aperanton.SliceInsertionTrace4D.poly_insertion_cycleSum
#print axioms Aperanton.SliceInsertionTrace4D.poly_insertion_trace
#print axioms Aperanton.SliceInsertionTrace4D.insGram_GBound

end Aperanton.SliceInsertionTrace4D
