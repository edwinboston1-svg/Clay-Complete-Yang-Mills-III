import Aperanton.HaarTraceContractions4D

/-!
# Compact topological group of unit quaternion links

The topology induced by the four real coordinates gives the sigma algebra
used in the trace integrals. On a finite product of normalized two-sided
Haar probabilities, translating one oriented link preserves the law.
-/

set_option autoImplicit false

namespace WilsonStrip
open MeasureTheory

namespace Link

instance : TopologicalSpace Link :=
  TopologicalSpace.induced coordinates inferInstance

theorem inducing_coordinates : Topology.IsInducing coordinates :=
  Topology.IsInducing.induced coordinates

theorem embedding_coordinates : Topology.IsEmbedding coordinates := by
  refine ⟨inducing_coordinates, ?_⟩
  intro x y h
  simp only [coordinates, Prod.mk.injEq] at h
  exact ext h.1 h.2.1 h.2.2.1 h.2.2.2

instance : T2Space Link := embedding_coordinates.t2Space
instance : SecondCountableTopology Link := inducing_coordinates.secondCountableTopology
instance : BorelSpace Link := by
  constructor
  rw [borel_comap (f := coordinates), ← BorelSpace.measurable_eq]
  rfl

theorem continuous_coordinates : Continuous coordinates := continuous_induced_dom
theorem continuous_a : Continuous a := continuous_coordinates.fst
theorem continuous_b : Continuous b := continuous_coordinates.snd.fst
theorem continuous_c : Continuous c := continuous_coordinates.snd.snd.fst
theorem continuous_d : Continuous d := continuous_coordinates.snd.snd.snd
theorem continuous_tr : Continuous tr := continuous_const.mul continuous_a

theorem continuous_of_coordinates {α : Type*} [TopologicalSpace α] {f : α → Link}
    (ha : Continuous (fun x => (f x).a)) (hb : Continuous (fun x => (f x).b))
    (hc : Continuous (fun x => (f x).c)) (hd : Continuous (fun x => (f x).d)) :
    Continuous f :=
  continuous_induced_rng.mpr (ha.prodMk (hb.prodMk (hc.prodMk hd)))

instance : IsTopologicalGroup Link where
  continuous_mul := by
    have A : Continuous (fun x : Link × Link => x.1.a) := continuous_a.comp continuous_fst
    have B : Continuous (fun x : Link × Link => x.1.b) := continuous_b.comp continuous_fst
    have C : Continuous (fun x : Link × Link => x.1.c) := continuous_c.comp continuous_fst
    have D : Continuous (fun x : Link × Link => x.1.d) := continuous_d.comp continuous_fst
    have E : Continuous (fun x : Link × Link => x.2.a) := continuous_a.comp continuous_snd
    have F : Continuous (fun x : Link × Link => x.2.b) := continuous_b.comp continuous_snd
    have G : Continuous (fun x : Link × Link => x.2.c) := continuous_c.comp continuous_snd
    have H : Continuous (fun x : Link × Link => x.2.d) := continuous_d.comp continuous_snd
    apply continuous_of_coordinates
    · exact (((A.mul E).sub (B.mul F)).sub (C.mul G)).sub (D.mul H)
    · exact (((A.mul F).add (B.mul E)).add (C.mul H)).sub (D.mul G)
    · exact (((A.mul G).sub (B.mul H)).add (C.mul E)).add (D.mul F)
    · exact (((A.mul H).add (B.mul G)).sub (C.mul F)).add (D.mul E)

  continuous_inv := continuous_of_coordinates continuous_a continuous_b.neg
    continuous_c.neg continuous_d.neg

private theorem coordinate_bound (x : ℝ) (h : x ^ 2 ≤ 1) : x ∈ Set.Icc (-1:ℝ) 1 := by
  constructor
  · linarith only [h, sq_nonneg (x+1)]
  · linarith only [h, sq_nonneg (x-1)]

instance : CompactSpace Link := by
  let normSq (y : ℝ × ℝ × ℝ × ℝ) := y.1^2 + y.2.1^2 + y.2.2.1^2 + y.2.2.2^2
  have hc : Continuous normSq :=
    (((continuous_fst.pow 2).add (continuous_snd.fst.pow 2)).add
      (continuous_snd.snd.fst.pow 2)).add (continuous_snd.snd.snd.pow 2)
  have he : Set.range coordinates = {y | normSq y = 1} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.unit
    · intro h
      exact ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2, h⟩, rfl⟩
  apply isCompact_univ_iff.mp
  rw [inducing_coordinates.isCompact_iff, Set.image_univ]
  have closed : IsClosed (Set.range coordinates) := by
    rw [he]
    exact isClosed_eq hc continuous_const
  have hb : IsCompact (Set.Icc (-1:ℝ) 1) := isCompact_Icc
  apply (hb.prod (hb.prod (hb.prod hb))).of_isClosed_subset closed
  rintro _ ⟨x, rfl⟩
  exact ⟨
    coordinate_bound x.a (by linarith only [x.unit, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]),
    coordinate_bound x.b (by linarith only [x.unit, sq_nonneg x.a, sq_nonneg x.c, sq_nonneg x.d]),
    coordinate_bound x.c (by linarith only [x.unit, sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.d]),
    coordinate_bound x.d (by linarith only [x.unit, sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c])⟩

end Link

/-- Read a numbered link, using the identity for an out-of-range index. -/
def U {N : ℕ} (u : Fin N → Link) (n : ℕ) : Link := if h : n < N then u ⟨n,h⟩ else 1

theorem continuous_U {N : ℕ} (n : ℕ) : Continuous (fun u : Fin N → Link => U u n) := by
  by_cases h : n < N
  · simp only [U, dite_eq_left h]
    exact continuous_apply _
  · simp only [U, dite_eq_right h]
    exact continuous_const

theorem change_one_link {N : ℕ} (μ : Measure Link) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (n : ℕ) (hn : n < N) (b : Bool) (z : Link) :
    ∃ T : (Fin N → Link) → (Fin N → Link), MeasurePreserving T
      (Measure.pi (fun _ : Fin N => μ)) (Measure.pi (fun _ : Fin N => μ)) ∧
    ∀ u, (if b then (U (T u) n)⁻¹ else U (T u) n) =
      z * (if b then (U u n)⁻¹ else U u n) ∧ ∀ m, m ≠ n → U (T u) m = U u m := by
  let F : Fin N → Link → Link :=
    fun j => if j.val = n then (if b then (fun x => x * z⁻¹) else (fun x => z * x)) else id
  have hp (j : Fin N) : MeasurePreserving (F j) μ μ := by
    unfold F
    split
    · split
      · exact measurePreserving_mul_right μ z⁻¹
      · exact measurePreserving_mul_left μ z
    · exact MeasurePreserving.id μ
  refine ⟨fun u j => F j (u j), measurePreserving_pi (fun _ : Fin N => μ)
    (fun _ : Fin N => μ) hp, ?_⟩
  intro u
  constructor
  · cases b <;> simp [U, hn, F, mul_inv_rev]
  · intro m hm
    by_cases hm' : m < N <;> simp [U, F, hm, hm']

end WilsonStrip
