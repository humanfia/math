-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPuncturedLink.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CompactEdgeCarriers
import Submission.DG.Topology.PiecewiseLinear.LinkGraphConnectivity
import Submission.DG.Topology.PiecewiseLinear.ManifoldConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34CompactIncidentEdges

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K K' : Geometry.SimplicialComplex ℝ E3}

theorem coarse_edge_subset_of_incident_compact_edge (e : Section34CompactEdgeIndex K K')
    {E F : Finset E3} (hE : E ∈ K.faces) (hF : F ∈ K.faces) (hEcard : E.card = 2)
    (heE : Section34Incident e.1 E) (heF : Section34Incident e.1 F) : E ⊆ F := by
  classical
  have hsub : (e.1 : Set E3) ⊆ affineSpan ℝ ((E ∩ F : Finset E3) : Set E3) := by
    intro x hx
    apply convexHull_subset_affineSpan _
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hE hF ⟨heE hx, heF hx⟩
  have hcard := (K'.indep e.2.1).card_le_card_of_subset_affineSpan hsub
  rw [e.2.2.1] at hcard
  have hleft : E ∩ F = E := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
    rw [hEcard]
    exact hcard)
  exact Finset.inter_eq_left.mp hleft

theorem coarse_edges_eq_of_compact_edge (e : Section34CompactEdgeIndex K K')
    {E F : Finset E3} (hE : E ∈ K.faces) (hF : F ∈ K.faces)
    (hEcard : E.card = 2) (hFcard : F.card = 2)
    (heE : Section34Incident e.1 E) (heF : Section34Incident e.1 F) : E = F :=
  Finset.eq_of_subset_of_card_le
    (coarse_edge_subset_of_incident_compact_edge e hE hF hEcard heE heF)
    (by rw [hEcard, hFcard])

theorem exists_coarse_edge_at_subdivision_vertex (hsub : IsSubdivision K' K)
    (w : Section34CompactVertexIndex K K') {v : E3} (hwv : w.1 = {v}) (hv : {v} ∉ K.faces)
    (e : Section34CompactEdgeIndex K K') (hwe : w.1 ⊆ e.1) :
    ∃ E ∈ K.faces, E.card = 2 ∧ v ∈ openSimplex E ∧
      ∀ d : Section34CompactEdgeIndex K K', w.1 ⊆ d.1 → Section34Incident d.1 E := by
  classical
  obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_compact_edge hsub e
  have hvw : v ∈ w.1 := hwv.symm ▸ Finset.mem_singleton_self v
  obtain ⟨σ, hσ, hvσ⟩ := exists_face_mem_openSimplex K
    (K.convexHull_subset_space hE (heE (hwe hvw)))
  have hσE := face_subset_of_mem_openSimplex_of_mem_convexHull K hσ hE hvσ (heE (hwe hvw))
  have hσcard : σ.card = 2 := by
    have hle : σ.card ≤ 2 := hEcard ▸ Finset.card_le_card hσE
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
    have hne : σ.card ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hva : v = a := by
        have hvc := openSimplex_subset_convexHull σ hvσ
        simpa only [ha, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hvc
      exact hv (by simpa only [ha, hva] using hσ)
    omega
  refine ⟨σ, hσ, hσcard, hvσ, fun d hwd => ?_⟩
  obtain ⟨D, hD, hDcard, hdD⟩ := exists_coarse_edge_of_compact_edge hsub d
  have hσD := face_subset_of_mem_openSimplex_of_mem_convexHull K hσ hD hvσ (hdD (hwd hvw))
  have heq : σ = D := Finset.eq_of_subset_of_card_le hσD (by rw [hσcard, hDcard])
  rwa [← heq] at hdD
theorem exists_compact_edge_parametrization_of_vertex_link [DecidableEq E3]
    (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite)
    (w : Section34CompactVertexIndex K K') {v : E3} (hwv : w.1 = {v})
    (hv : ({v} : Finset E3) ∈ K.faces) :
    ∃ f : (SimplicialComplex.geometricLink K {v}).vertices → Section34CompactEdgeIndex K K',
      (∀ x, w.1 ⊆ (f x).1) ∧
      (∀ x, Section34Incident (f x).1 {v, (x : E3)}) ∧ Function.Injective f ∧
      ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → ∃ x, f x = e := by
  classical
  let L := SimplicialComplex.geometricLink K {v}
  have hneighbor : ∀ x : L.vertices, (x : E3) ≠ v ∧ ({v, (x : E3)} : Finset E3) ∈ K.faces := by
    intro x
    obtain ⟨-, hvx, hpair⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton K v {(x : E3)}).mp x.2
    exact ⟨fun h => hvx (by simp [h]), by simpa using hpair⟩
  choose f hfw hfE hfuniq using fun x : L.vertices =>
    exists_unique_compact_edge_at_coarse_edge hsub hK' w hwv
      (hneighbor x).2 (Finset.card_pair (hneighbor x).1.symm) (by simp)
  refine ⟨f, hfw, hfE, ?_, ?_⟩
  · intro x y hxy
    have heq := coarse_edges_eq_of_compact_edge (f x) (hneighbor x).2 (hneighbor y).2
      (Finset.card_pair (hneighbor x).1.symm) (Finset.card_pair (hneighbor y).1.symm)
      (hfE x) (by rw [hxy]; exact hfE y)
    have hset : ({v, (x : E3)} : Set E3) = {v, (y : E3)} := by
      simpa only [Finset.coe_pair] using congrArg (fun z : Finset E3 => (z : Set E3)) heq
    rcases Set.pair_eq_pair_iff.mp hset with ⟨-, hxy⟩ | ⟨hvy, -⟩
    · exact Subtype.ext hxy
    · exact ((hneighbor y).1 hvy.symm).elim
  · intro e hwe
    obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_compact_edge hsub e
    have hvE : v ∈ E := mem_of_mem_convexHull_of_singleton_mem K hv hE
      (heE (hwe (hwv.symm ▸ Finset.mem_singleton_self v)))
    have hcard : (E.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvE, hEcard]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hAE : a ∈ E.erase v := ha.symm ▸ Finset.mem_singleton_self a
    have hEa : E = {v, a} := by rw [← Finset.insert_erase hvE, ha]
    have haL : ({a} : Finset E3) ∈ L.faces := by
      apply (SimplicialComplex.mem_geometricLink_singleton K v {a}).mpr
      refine ⟨by simp, ?_, ?_⟩
      · simpa only [Finset.mem_singleton] using (Finset.mem_erase.mp hAE).1.symm
      · simpa only [hEa] using hE
    exact ⟨⟨a, haL⟩, (hfuniq ⟨a, haL⟩ e hwe (by rwa [← hEa])).symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPuncturedLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {α : Type*}

theorem Section34CompactCutFrame.eq_on_other_edges_of_eq_on_faces_avoiding_edge
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (w : Section34CompactVertexIndex K K') (e₀ : Section34CompactEdgeIndex K K')
    (hwe₀ : w.1 ⊆ e₀.1) (c : Section34CompactEdgeIndex K K' → α)
    (hface : ∀ t : Section34CompactSimplexIndex K 3, ¬ Section34Incident e₀.1 t.1 →
      ∀ e d : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d) :
    ∀ e d : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
      e ≠ e₀ → d ≠ e₀ → c e = c d := by
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨-, hKfin, hK'fin, hKm, hsub, -⟩ := id hcut
  have : Finite K.faces := hKfin.to_subtype
  obtain ⟨v, hwv⟩ := Finset.card_eq_one.mp w.2.2.1
  by_cases hv : ({v} : Finset E3) ∈ K.faces
  swap
  · obtain ⟨E, hE, hEcard, -, hEd⟩ := exists_coarse_edge_at_subdivision_vertex hsub w hwv hv e₀ hwe₀
    obtain ⟨T, hT, hET, hTcard⟩ := hKm.exists_face_superset_card_eq hE
    have hnot : ¬ T ⊆ E := by
      intro h
      have := Finset.card_le_card h
      rw [hTcard, hEcard] at this
      omega
    obtain ⟨a, haT, haE⟩ := Finset.not_subset.mp hnot
    let t : Section34CompactSimplexIndex K 3 :=
      ⟨insert a E, K.down_closed hT (Finset.insert_subset_iff.mpr ⟨haT, hET⟩)
        (Finset.insert_nonempty a E), by rw [Finset.card_insert_of_notMem haE, hEcard]⟩
    have hall : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
        Section34Incident e.1 t.1 := fun e hwe => (hEd e hwe).trans
          (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert a E)))
    have hwt : Section34Incident w.1 t.1 := (Finset.coe_subset.mpr hwe₀).trans (hall e₀ hwe₀)
    obtain ⟨e₁, e₂, -, -, -, -, -, honly⟩ :=
      exists_section34CompactEdgeIndex_pair_of_incident hsub hK'fin t w hwt
    intro e d hwe hwd he₀ hd₀
    rcases honly e₀ (hall e₀ hwe₀) hwe₀ with h₀ | h₀
    · have he₂ : e = e₂ := (honly e (hall e hwe) hwe).resolve_left
        (fun he₁ => he₀ (he₁.trans h₀.symm))
      have hd₂ : d = e₂ := (honly d (hall d hwd) hwd).resolve_left
        (fun hd₁ => hd₀ (hd₁.trans h₀.symm))
      exact congrArg c (he₂.trans hd₂.symm)
    · have he₁ : e = e₁ := (honly e (hall e hwe) hwe).resolve_right
        (fun he₂ => he₀ (he₂.trans h₀.symm))
      have hd₁ : d = e₁ := (honly d (hall d hwd) hwd).resolve_right
        (fun hd₂ => hd₀ (hd₂.trans h₀.symm))
      exact congrArg c (he₁.trans hd₁.symm)
  let L := SimplicialComplex.geometricLink K {v}
  have : Finite L.faces := (hKfin.subset (geometricLink_faces_subset K {v})).to_subtype
  have hL : IsCombinatorialManifoldWithBoundary 2 L ∧ IsConnected L.space := by
    rcases hKm v hv with hS | hB
    · exact ⟨hS.isCombinatorialManifold.isCombinatorialManifoldWithBoundary, hS.isConnected⟩
    · exact ⟨hB.isCombinatorialManifoldWithBoundary, hB.isConnected⟩
  obtain ⟨f, hfw, hfE, -, hsurj⟩ :=
    exists_compact_edge_parametrization_of_vertex_link hsub hK'fin w hwv hv
  obtain ⟨z, hz⟩ := hsurj e₀ hwe₀
  have hneighbor : ∀ x : L.vertices, (x : E3) ≠ v ∧ ({v, (x : E3)} : Finset E3) ∈ K.faces := by
    intro x
    obtain ⟨-, hvx, hpair⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton K v {(x : E3)}).mp x.2
    exact ⟨fun h => hvx (by simp [h]), by simpa using hpair⟩
  let G := (SimplicialComplex.edgeGraph L).induce {x : L.vertices | x ≠ z}
  have hG : G.Connected :=
    edgeGraph_connected_delete_vertex_of_isCombinatorialManifoldWithBoundary L hL.1 hL.2
  have hstep : ∀ p q : {x : L.vertices // x ≠ z}, G.Adj p q → c (f p.1) = c (f q.1) := by
    intro p q hpq
    have hadj : (SimplicialComplex.edgeGraph L).Adj p.1 q.1 := hpq
    have hpq' : (p.1 : E3) ≠ (q.1 : E3) := fun h => hadj.1 (Subtype.ext h)
    obtain ⟨-, hvpq, htri⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton K v {(p.1 : E3), (q.1 : E3)}).mp hadj.2
    let t : Section34CompactSimplexIndex K 3 :=
      ⟨insert v {(p.1 : E3), (q.1 : E3)}, htri,
        by rw [Finset.card_insert_of_notMem hvpq, Finset.card_pair hpq']⟩
    have hnot : ¬ Section34Incident e₀.1 t.1 := by
      intro he₀t
      have hzt := coarse_edge_subset_of_incident_compact_edge e₀ (hneighbor z).2 htri
        (Finset.card_pair (hneighbor z).1.symm) (by rw [← hz]; exact hfE z) he₀t
      have hzmem := hzt (Finset.mem_insert_of_mem (Finset.mem_singleton_self (z : E3)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
      rcases hzmem with hzv | hzp | hzq
      · exact (hneighbor z).1 hzv
      · exact p.2 (Subtype.ext hzp.symm)
      · exact q.2 (Subtype.ext hzq.symm)
    apply hface t hnot (f p.1) (f q.1) (hfw p.1) (hfw q.1)
    · refine (hfE p.1).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
    · refine (hfE q.1).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
  have hpath : ∀ p q : {x : L.vertices // x ≠ z}, G.Reachable p q → c (f p.1) = c (f q.1) := by
    intro p q ⟨path⟩
    induction path with
    | nil => rfl
    | @cons p r q hpr path ih => exact (hstep p r hpr).trans ih
  intro e d hwe hwd he₀ hd₀
  obtain ⟨p, hp⟩ := hsurj e hwe
  obtain ⟨q, hq⟩ := hsurj d hwd
  have hpz : p ≠ z := fun h => he₀ (hp.symm.trans ((congrArg f h).trans hz))
  have hqz : q ≠ z := fun h => hd₀ (hq.symm.trans ((congrArg f h).trans hz))
  have h := hpath ⟨p, hpz⟩ ⟨q, hqz⟩ (hG.preconnected _ _)
  simpa only [hp, hq] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPuncturedLink.lean ======
