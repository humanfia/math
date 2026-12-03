import Submission.Obl.hs304_as_padic_orbit_injective.Clusters
import Submission.Obl.hs304_as_padic_orbit_injective.CarrierTransfer
import Submission.Obl.hs304_as_padic_orbit_injective.CarrierHomotopy

namespace Submission.Obl.hs304_as_padic_orbit_injective

open Set

noncomputable section

variable (G : Type*) [AddGroup G] [Fintype G] {E : Type*} [AddAction G E]

def finiteVertexMean (x : E) : OrderedChain E :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, simplex [g +ᵥ x]

theorem finiteVertexMean_vadd (a : G) (x : E) :
    finiteVertexMean G (a +ᵥ x) = finiteVertexMean G x := by
  unfold finiteVertexMean
  simp only [← add_vadd]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a)
    (fun g => simplex [(g + a) +ᵥ x]) (fun g => simplex [g +ᵥ x]) (fun _ => rfl)

theorem boundary_finiteVertexMean (x : E) :
    boundary (finiteVertexMean G x) = simplex [] := by
  have hc : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [finiteVertexMean, map_smul, map_sum, boundary_simplex, boundaryOn,
    map_zero, sub_zero, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem finiteVertexMean_eq_of_quotient {x y : E}
    (h : (Quotient.mk'' x : Quotient (AddAction.orbitRel G E)) = Quotient.mk'' y) :
    finiteVertexMean G x = finiteVertexMean G y := by
  obtain ⟨a, ha⟩ := AddAction.mem_orbit_iff.mp (Quotient.exact h)
  rw [← ha, finiteVertexMean_vadd]

def finiteEdgeMean (x y : E) : OrderedChain E :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, simplex [g +ᵥ x, g +ᵥ y]

theorem boundary_finiteEdgeMean (x y : E) :
    boundary (finiteEdgeMean G x y) = finiteVertexMean G y - finiteVertexMean G x := by
  simp only [finiteEdgeMean, finiteVertexMean, map_smul, map_sum, boundary_simplex,
    boundaryOn, map_zero, sub_zero, cone_simplex, Finset.sum_sub_distrib, smul_sub]

def tupleLifts (v : List (Quotient (AddAction.orbitRel G E))) : Set E :=
  {x | (Quotient.mk'' x : Quotient (AddAction.orbitRel G E)) ∈ v}

def liftEnumeration (v : List (Quotient (AddAction.orbitRel G E))) :
    G × Fin v.length → tupleLifts G v := fun z =>
  ⟨z.1 +ᵥ (v.get z.2).out, by
    change Quotient.mk'' (z.1 +ᵥ (v.get z.2).out) ∈ v
    have heq : (Quotient.mk'' (z.1 +ᵥ (v.get z.2).out) :
        Quotient (AddAction.orbitRel G E)) = Quotient.mk'' (v.get z.2).out :=
      AddAction.orbitRel.Quotient.quotient_vadd_eq
    have hout : (Quotient.mk'' (v.get z.2).out : Quotient (AddAction.orbitRel G E)) =
        v.get z.2 := Quotient.out_eq _
    rw [heq, hout]
    exact List.get_mem _ _⟩

theorem liftEnumeration_surjective (v : List (Quotient (AddAction.orbitRel G E))) :
    Function.Surjective (liftEnumeration G v) := by
  intro x
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp x.property
  have hq : (Quotient.mk'' x.val : Quotient (AddAction.orbitRel G E)) =
      Quotient.mk'' (v.get i).out := hi.symm.trans (Quotient.out_eq _).symm
  obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp (Quotient.exact hq)
  exact ⟨(g, i), Subtype.ext hg⟩

scoped instance tupleLiftsFinite (v : List (Quotient (AddAction.orbitRel G E))) :
    Finite (tupleLifts G v) :=
  Finite.of_surjective (liftEnumeration G v) (liftEnumeration_surjective G v)

theorem card_tupleLifts_le (v : List (Quotient (AddAction.orbitRel G E))) :
    Nat.card (tupleLifts G v) ≤ Fintype.card G * v.length := by
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod] using
    Nat.card_le_card_of_surjective (liftEnumeration G v) (liftEnumeration_surjective G v)

theorem tupleLifts_mono {v w : List (Quotient (AddAction.orbitRel G E))}
    (h : w.Sublist v) : tupleLifts G w ⊆ tupleLifts G v := fun _ hx => h.subset hx

section Metric

variable [MetricSpace E] [IsIsometricVAdd G E]

def orbitClose (ε : ℝ) (y z : Quotient (AddAction.orbitRel G E)) : Prop :=
  ∃ x w : E, Quotient.mk'' x = y ∧ Quotient.mk'' w = z ∧ dist x w < ε

def smallOrbitTuple (ε : ℝ) (v : List (Quotient (AddAction.orbitRel G E))) : Prop :=
  ∀ y ∈ v, ∀ z ∈ v, orbitClose G ε y z

theorem smallOrbitTuple_sublist {ε : ℝ}
    {v w : List (Quotient (AddAction.orbitRel G E))} (h : w.Sublist v)
    (hv : smallOrbitTuple G ε v) : smallOrbitTuple G ε w :=
  fun y hy z hz => hv y (h.subset hy) z (h.subset hz)

def orbitCarrier (ε : ℝ) (v : List (Quotient (AddAction.orbitRel G E))) (n : ℕ) :
    Submodule ℚ (OrderedChain E) :=
  chainsWith (fun w => w.length = n ∧ (∀ x ∈ w, x ∈ tupleLifts G v) ∧
    ∀ x ∈ w, ∀ y ∈ w, SameCluster (tupleLifts G v) ε x y)

theorem orbitCarrier_mono (ε : ℝ)
    {v w : List (Quotient (AddAction.orbitRel G E))} (h : w.Sublist v) (n : ℕ) :
    orbitCarrier G ε w n ≤ orbitCarrier G ε v n := by
  apply chainsWith_mono
  intro s hs
  exact ⟨hs.1, fun x hx => tupleLifts_mono G h (hs.2.1 x hx),
    fun x hx y hy => (hs.2.2 x hx y hy).mono (tupleLifts_mono G h)⟩

theorem fill_orbitCarrier (ε : ℝ) (v : List (Quotient (AddAction.orbitRel G E)))
    (hlen : 3 ≤ v.length) (c : OrderedChain E)
    (hc : c ∈ orbitCarrier G ε v (v.length - 1)) (hd : boundary c = 0) :
    ∃ b ∈ orbitCarrier G ε v v.length, boundary b = c := by
  let a := clusterAnchor (tupleLifts G v) ε
  refine ⟨variableCone a c, ?_, ?_⟩
  · apply linearMap_mem_of_support
    intro s hs
    have hm := (mem_chainsWith _ _).mp hc s hs
    cases s with
    | nil => simp at hm; omega
    | cons x s =>
      rw [variableCone_simplex_cons]
      apply simplex_mem_chainsWith
      have hx : x ∈ tupleLifts G v := hm.2.1 x (by simp)
      refine ⟨by simp only [List.length_cons] at hm ⊢; omega, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact clusterAnchor_mem hx
        · exact hm.2.1 y hy
      · intro y hy z hz
        have hax : SameCluster (tupleLifts G v) ε (a x) x := (sameCluster_anchor hx).symm
        rcases List.mem_cons.mp hy with rfl | hy
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact SameCluster.refl (clusterAnchor_mem hx)
          · exact hax.trans (hm.2.2 x (by simp) z hz)
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact (hm.2.2 y hy x (by simp)).trans hax.symm
          · exact hm.2.2 y hy z hz
  · rw [boundary_variableCone a ?_, hd, map_zero, sub_zero]
    intro s hs
    have hm := (mem_chainsWith _ _).mp hc s hs
    exact ⟨by omega, fun x hx y hy => (hm.2.2 x hx y hy).anchor_eq⟩

theorem finiteVertexMean_mem_orbitCarrier (ε : ℝ)
    (v : List (Quotient (AddAction.orbitRel G E))) (x : E)
    (hx : (Quotient.mk'' x : Quotient (AddAction.orbitRel G E)) ∈ v) :
    finiteVertexMean G x ∈ orbitCarrier G ε v 1 := by
  apply (orbitCarrier G ε v 1).smul_mem
  apply (orbitCarrier G ε v 1).sum_mem
  intro g _
  apply simplex_mem_chainsWith
  have hmem : g +ᵥ x ∈ tupleLifts G v := by
    have heq : (Quotient.mk'' (g +ᵥ x) : Quotient (AddAction.orbitRel G E)) =
        Quotient.mk'' x := AddAction.orbitRel.Quotient.quotient_vadd_eq
    simpa only [tupleLifts, Set.mem_setOf_eq, heq] using hx
  refine ⟨rfl, ?_, ?_⟩
  · intro y hy
    simpa only [List.mem_singleton.mp hy] using hmem
  · intro y hy z hz
    rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
    exact SameCluster.refl hmem

theorem finiteEdgeMean_mem_orbitCarrier (ε : ℝ)
    (v : List (Quotient (AddAction.orbitRel G E))) (x y : E)
    (hx : (Quotient.mk'' x : Quotient (AddAction.orbitRel G E)) ∈ v)
    (hy : (Quotient.mk'' y : Quotient (AddAction.orbitRel G E)) ∈ v)
    (hxy : dist x y < ε) : finiteEdgeMean G x y ∈ orbitCarrier G ε v 2 := by
  apply (orbitCarrier G ε v 2).smul_mem
  apply (orbitCarrier G ε v 2).sum_mem
  intro g _
  apply simplex_mem_chainsWith
  have hm (z : E) (hz : (Quotient.mk'' z : Quotient (AddAction.orbitRel G E)) ∈ v) :
      g +ᵥ z ∈ tupleLifts G v := by
    have heq : (Quotient.mk'' (g +ᵥ z) : Quotient (AddAction.orbitRel G E)) =
        Quotient.mk'' z := AddAction.orbitRel.Quotient.quotient_vadd_eq
    simpa only [tupleLifts, Set.mem_setOf_eq, heq] using hz
  have hR : SameCluster (tupleLifts G v) ε (g +ᵥ x) (g +ᵥ y) :=
    sameCluster_of_dist_lt (hm x hx) (hm y hy) (by simpa only [dist_vadd] using hxy)
  refine ⟨rfl, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hm x hx
    · rw [List.mem_singleton.mp hz]
      exact hm y hy
  · intro z hz w hw
    rcases List.mem_cons.mp hz with rfl | hz <;>
      rcases List.mem_cons.mp hw with rfl | hw
    · exact SameCluster.refl (hm x hx)
    · rw [List.mem_singleton.mp hw]
      exact hR
    · rw [List.mem_singleton.mp hz]
      exact hR.symm
    · rw [List.mem_singleton.mp hz, List.mem_singleton.mp hw]
      exact SameCluster.refl (hm y hy)

def chosenEdge (ε : ℝ) (y z : Quotient (AddAction.orbitRel G E)) : OrderedChain E := by
  classical
  exact if h : orbitClose G ε y z then
    finiteEdgeMean G h.choose h.choose_spec.choose else 0

theorem chosenEdge_boundary {ε : ℝ} {y z : Quotient (AddAction.orbitRel G E)}
    (h : orbitClose G ε y z) : boundary (chosenEdge G ε y z) =
      finiteVertexMean G z.out - finiteVertexMean G y.out := by
  classical
  simp only [chosenEdge, dif_pos h, boundary_finiteEdgeMean]
  have hs := h.choose_spec.choose_spec
  rw [finiteVertexMean_eq_of_quotient G (hs.2.1.trans (Quotient.out_eq z).symm),
    finiteVertexMean_eq_of_quotient G (hs.1.trans (Quotient.out_eq y).symm)]

theorem chosenEdge_mem {ε : ℝ} {y z : Quotient (AddAction.orbitRel G E)}
    (h : orbitClose G ε y z) : chosenEdge G ε y z ∈ orbitCarrier G ε [y, z] 2 := by
  classical
  simp only [chosenEdge, dif_pos h]
  have hs := h.choose_spec.choose_spec
  exact finiteEdgeMean_mem_orbitCarrier G ε [y, z] h.choose h.choose_spec.choose
    (List.mem_cons.mpr (Or.inl hs.1))
    (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr hs.2.1))) hs.2.2

def initialOrbitTransfer (ε : ℝ) :
    OrderedChain (Quotient (AddAction.orbitRel G E)) →ₗ[ℚ] OrderedChain E :=
  Finsupp.linearCombination ℚ fun
    | [] => simplex []
    | [y] => finiteVertexMean G y.out
    | [y, z] => chosenEdge G ε y z
    | _ => 0

@[simp] theorem initialOrbitTransfer_empty (ε : ℝ) :
    initialOrbitTransfer G (E := E) ε (simplex []) = simplex [] := by
  simp [initialOrbitTransfer, simplex]

@[simp] theorem initialOrbitTransfer_vertex (ε : ℝ)
    (y : Quotient (AddAction.orbitRel G E)) :
    initialOrbitTransfer G ε (simplex [y]) = finiteVertexMean G y.out := by
  simp [initialOrbitTransfer, simplex]

@[simp] theorem initialOrbitTransfer_edge (ε : ℝ)
    (y z : Quotient (AddAction.orbitRel G E)) :
    initialOrbitTransfer G ε (simplex [y, z]) = chosenEdge G ε y z := by
  simp [initialOrbitTransfer, simplex]

theorem initialOrbitTransfer_mem (ε : ℝ)
    (v : List (Quotient (AddAction.orbitRel G E))) (hv : smallOrbitTuple G ε v)
    (hlen : v.length ≤ 2) : initialOrbitTransfer G ε (simplex v) ∈ orbitCarrier G ε v v.length := by
  cases v with
  | nil =>
    rw [initialOrbitTransfer_empty]
    exact simplex_mem_chainsWith ⟨rfl, by simp, by simp⟩
  | cons y v =>
    cases v with
    | nil =>
      rw [initialOrbitTransfer_vertex]
      exact finiteVertexMean_mem_orbitCarrier G ε [y] y.out
        (List.mem_singleton.mpr (Quotient.out_eq y))
    | cons z v =>
      have heq : v = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
      subst v
      rw [initialOrbitTransfer_edge]
      exact chosenEdge_mem G (hv y (by simp) z (by simp))

theorem initialOrbitTransfer_commute (ε : ℝ)
    (v : List (Quotient (AddAction.orbitRel G E))) (hv : smallOrbitTuple G ε v)
    (hpos : 0 < v.length) (hlen : v.length ≤ 2) :
    boundary (initialOrbitTransfer G ε (simplex v)) =
      initialOrbitTransfer G ε (boundary (simplex v)) := by
  cases v with
  | nil => simp at hpos
  | cons y v =>
    cases v with
    | nil =>
      simp only [initialOrbitTransfer_vertex, boundary_finiteVertexMean, boundary_simplex,
        boundaryOn, map_zero, sub_zero, initialOrbitTransfer_empty]
    | cons z v =>
      have heq : v = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
      subst v
      simp only [initialOrbitTransfer_edge, chosenEdge_boundary G (hv y (by simp) z (by simp)),
        boundary_simplex, boundaryOn, map_zero, sub_zero, cone_simplex, map_sub,
        initialOrbitTransfer_vertex]

def finiteOrbitCarrier (ε : ℝ) : TransferCarrier E (Quotient (AddAction.orbitRel G E)) where
  small := smallOrbitTuple G ε
  small_sublist := smallOrbitTuple_sublist G
  carrier := orbitCarrier G ε
  carrier_mono h n := orbitCarrier_mono G ε h n
  carrier_degree _ _ := chainsWith_mono fun _ h => h.1
  initial := initialOrbitTransfer G ε
  initial_empty := initialOrbitTransfer_empty G ε
  initial_mem := initialOrbitTransfer_mem G ε
  initial_commute := initialOrbitTransfer_commute G ε
  fill v _ hlen c hc hd := fill_orbitCarrier G ε v hlen c hc hd

theorem orbitCarrier_project {ε : ℝ} {v : List (Quotient (AddAction.orbitRel G E))}
    {n : ℕ} {c : OrderedChain E} (hc : c ∈ orbitCarrier G ε v n) :
    pushChain (Quotient.mk'' : E → Quotient (AddAction.orbitRel G E)) c ∈ vertexChains v n := by
  apply pushChain_mem_chainsWith (Quotient.mk'' : E → Quotient (AddAction.orbitRel G E))
    (c := c) (P := fun w => w.length = n ∧ (∀ x ∈ w, x ∈ tupleLifts G v) ∧
      ∀ x ∈ w, ∀ y ∈ w, SameCluster (tupleLifts G v) ε x y) _ hc
  intro w hw
  refine ⟨by simpa only [List.length_map] using hw.1, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact hw.2.1 x hx

theorem smallOrbitNeighborhood {ε : ℝ} (hε : 0 < ε)
    (y : Quotient (AddAction.orbitRel G E)) :
    ∃ V : Set (Quotient (AddAction.orbitRel G E)), IsOpen V ∧ y ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, orbitClose G ε a b := by
  have hq : IsOpenMap (Quotient.mk'' : E → Quotient (AddAction.orbitRel G E)) :=
    (AddAction.isOpenQuotientMap_quotientMk (Γ := G) (T := E)).isOpenMap
  refine ⟨Quotient.mk'' '' Metric.ball y.out (ε / 2), hq _ Metric.isOpen_ball, ?_, ?_⟩
  · exact ⟨y.out, by simpa only [Metric.mem_ball, dist_self] using half_pos hε,
      Quotient.out_eq y⟩
  · rintro a ⟨x, hx, rfl⟩ b ⟨w, hw, rfl⟩
    refine ⟨x, w, rfl, rfl, ?_⟩
    have hx' : dist x y.out < ε / 2 := hx
    have hw' : dist y.out w < ε / 2 := by rw [dist_comm]; exact hw
    exact (dist_triangle x y.out w).trans_lt (by linarith)

end Metric

end

end Submission.Obl.hs304_as_padic_orbit_injective
