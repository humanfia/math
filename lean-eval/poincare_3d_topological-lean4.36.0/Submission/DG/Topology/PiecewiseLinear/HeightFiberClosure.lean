-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Combinatorics/HeightConnectivity.lean, DifferentialGeometry/Topology/Connected/CompactIntersection.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightRegularity.lean, DifferentialGeometry/Topology/PiecewiseLinear/LinkHeightConnected.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightSubcomplex.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightSublevelConnected.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightFiberClosure.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.PiecewiseLinear.HeightLevelLink
import Submission.DG.Topology.PiecewiseLinear.SingularLevelPolygons
import Submission.DG.Topology.PiecewiseLinear.CrossingFiber
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
import Submission.DG.Topology.SimplicialComplex.EdgeConnectivity
import Submission.DG.Topology.Connected.Dense

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Combinatorics/HeightConnectivity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.Combinatorics

variable {V α : Type*}

theorem preconnected_induce_of_preconnected_insert
    (G : SimpleGraph V) (s : Set V) (p : V)
    (hG : (G.induce (insert p s)).Preconnected)
    (hneighbors : ∀ u v : s, G.Adj p u → G.Adj p v → (G.induce s).Reachable u v) :
    (G.induce s).Preconnected := by
  classical
  let H := G.induce (insert p s)
  let D := G.induce s
  have hwalk {a b : (insert p s : Set V)} (w : H.Walk a b) :
      ∀ hb : (b : V) ∈ s,
        (∀ ha : (a : V) ∈ s, D.Reachable ⟨a, ha⟩ ⟨b, hb⟩) ∧
        ((a : V) = p → ∀ u : s, G.Adj p u → D.Reachable u ⟨b, hb⟩) := by
    induction w with
    | nil =>
      intro hb
      refine ⟨fun _ => .rfl, ?_⟩
      intro hap u hpu
      apply SimpleGraph.Adj.reachable
      change G.Adj (u : V) _
      simpa only [Function.Embedding.subtype_apply, hap] using hpu.symm
    | @cons a b c hab w ih =>
      intro hc
      obtain ⟨ihs, ihp⟩ := ih hc
      by_cases hb : (b : V) ∈ s
      · have hbc := ihs hb
        refine ⟨fun ha => (SimpleGraph.Adj.reachable
          (show D.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).trans hbc, ?_⟩
        intro hap u hpu
        exact (hneighbors u ⟨b, hb⟩ hpu (by simpa only [hap] using (show G.Adj (a : V) (b : V) from
            hab))).trans hbc
      · have hbp : (b : V) = p := b.2.resolve_right hb
        refine ⟨fun ha => ihp hbp ⟨a, ha⟩ (by simpa only [hbp] using (show G.Adj (b : V) (a : V)
            from hab.symm)), ?_⟩
        intro hap
        exact (hab.ne (Subtype.ext (hap.trans hbp.symm))).elim
  intro u v
  obtain ⟨w⟩ := hG ⟨u, Or.inr u.2⟩ ⟨v, Or.inr v.2⟩
  exact (hwalk w v.2).1 u.2

theorem preconnected_induce_lt_of_lower_neighbors_reachable
    [Finite V] [LinearOrder α] (G : SimpleGraph V) (hG : G.Preconnected)
    (f : V → α) (hf : Function.Injective f)
    (hlower : ∀ p (u v : {x : V | f x < f p}), G.Adj p u → G.Adj p v →
      (G.induce {x : V | f x < f p}).Reachable u v) (r : α) :
    (G.induce {x | f x < r}).Preconnected := by
  classical
  have hfinite (s : Finset V) :
      (∀ u ∈ s, ∀ v, f v ≤ f u → v ∈ s) → (G.induce (s : Set V)).Preconnected →
        ∀ r : α, (G.induce ((s : Set V) ∩ {x | f x < r})).Preconnected := by
    induction s using Finset.induction_on_max_value f with
    | empty =>
      intro _ _ r u
      exact (Finset.notMem_empty _ u.2.1).elim
    | insert p s hps hmax ih =>
      intro hdown hconn r
      have hlt (u : V) (hu : u ∈ s) : f u < f p :=
        lt_of_le_of_ne (hmax u hu) (fun heq => hps (hf heq ▸ hu))
      have hdown' : ∀ u ∈ s, ∀ v, f v ≤ f u → v ∈ s := by
        intro u hu v hv
        have hvin := hdown u (Finset.mem_insert_of_mem hu) v hv
        rcases Finset.mem_insert.mp hvin with rfl | hvs
        · exact (not_le_of_gt (hlt u hu) hv).elim
        · exact hvs
      have hlowerSub : {x : V | f x < f p} ⊆ (s : Set V) := by
        intro x hx
        have hx' : f x < f p := hx
        have hxin := hdown p (Finset.mem_insert_self p s) x hx'.le
        exact (Finset.mem_insert.mp hxin).resolve_left (fun heq => hx'.ne (congrArg f heq))
      have hconn' : (G.induce (s : Set V)).Preconnected := by
        apply preconnected_induce_of_preconnected_insert G (s : Set V) p
        · rw [← Finset.coe_insert]
          exact hconn
        · intro u v hpu hpv
          let φ : (G.induce {x : V | f x < f p}) →g G.induce (s : Set V) := {
            toFun x := ⟨x, hlowerSub x.2⟩
            map_rel' h := h
          }
          exact (hlower p ⟨u, hlt u u.2⟩ ⟨v, hlt v v.2⟩ hpu hpv).map φ
      by_cases hpr : f p < r
      · have heq : ((insert p s : Finset V) : Set V) ∩ {x | f x < r} =
            ((insert p s : Finset V) : Set V) := by
          apply inter_eq_left.mpr
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hpr
          · exact (hlt x hxs).trans hpr
        rw [heq]
        exact hconn
      · have heq : ((insert p s : Finset V) : Set V) ∩ {x | f x < r} =
            (s : Set V) ∩ {x | f x < r} := by
          ext x
          constructor
          · rintro ⟨hx, hxr⟩
            exact ⟨(Finset.mem_insert.mp hx).resolve_left (fun heq => hpr (heq ▸ hxr)), hxr⟩
          · exact fun hx => ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩
        rw [heq]
        exact ih hdown' hconn' r
  let _ : Fintype V := Fintype.ofFinite V
  have hconn : (G.induce ((Finset.univ : Finset V) : Set V)).Preconnected := by
    intro u v
    let φ : G →g G.induce ((Finset.univ : Finset V) : Set V) := {
      toFun x := ⟨x, Finset.mem_univ x⟩
      map_rel' h := h
    }
    exact (hG u v).map φ
  have hresult := hfinite Finset.univ (fun _ _ v _ => Finset.mem_univ v) hconn r
  rw [Finset.coe_univ, univ_inter] at hresult
  exact hresult

end DifferentialGeometry.Topology.Combinatorics
end
-- ====== end DifferentialGeometry/Topology/Combinatorics/HeightConnectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/CompactIntersection.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

theorem isPreconnected_iInter_of_directed_isCompact [Nonempty ι] (C : ι → Set X)
    (hdir : Directed (· ⊇ ·) C) (hcompact : ∀ i, IsCompact (C i))
    (hconn : ∀ i, IsPreconnected (C i)) : IsPreconnected (⋂ i, C i) := by
  classical
  have hclosed : IsClosed (⋂ i, C i) := isClosed_iInter fun i => (hcompact i).isClosed
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcap : IsCompact (⋂ i, C i) :=
    (hcompact i₀).of_isClosed_subset hclosed (iInter_subset C i₀)
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hclosed).mpr
  intro A B hA hB hcover hdis
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hcap.inter_right hA) (hcap.inter_right hB)
      (hdis.mono inter_subset_right inter_subset_right)
  have hcover' : (⋂ i, C i) ⊆ U ∪ V := by
    intro x hx
    exact (hcover hx).elim (fun h => Or.inl (hAU ⟨hx, h⟩))
      (fun h => Or.inr (hBV ⟨hx, h⟩))
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact' hdir hcompact
    (fun i => (hcompact i).isClosed)
    (mem_nhdsSet_iff_forall.mpr fun x hx => (hU.union hV).mem_nhds (hcover' hx))
  rcases (hconn i).subset_or_subset hU hV hUV hi with hCU | hCV
  · refine Or.inl fun x hx => (hcover hx).resolve_right ?_
    intro hxB
    exact hUV.le_bot ⟨hCU (iInter_subset C i hx), hBV ⟨hx, hxB⟩⟩
  · refine Or.inr fun x hx => (hcover hx).resolve_left ?_
    intro hxA
    exact hUV.le_bot ⟨hAU ⟨hx, hxA⟩, hCV (iInter_subset C i hx)⟩

theorem isPreconnected_inter_le_of_isCompact_of_forall_inter_lt
    {S : Set X} (hS : IsCompact S) {f : X → ℝ} (hf : ContinuousOn f S) (r : ℝ)
    (hconn : ∀ t, r < t → IsPreconnected (S ∩ {x | f x < t})) :
    IsPreconnected (S ∩ {x | f x ≤ r}) := by
  let C := fun t : Ioi r => closure (S ∩ {x | f x < t})
  have hnonempty : Nonempty (Ioi r) := ⟨⟨r + 1, by change r < r + 1; linarith⟩⟩
  let _ := hnonempty
  have hsub (t : Ioi r) : C t ⊆ S ∩ {x | f x ≤ t} :=
    closure_minimal (fun _ hx => ⟨hx.1, le_of_lt (show f _ < t from hx.2)⟩)
      (hf.preimage_isClosed_of_isClosed hS.isClosed isClosed_Iic)
  have heq : (⋂ t, C t) = S ∩ {x | f x ≤ r} := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨(hsub ⟨r + 1, by change r < r + 1; linarith⟩ (mem_iInter.mp hx _)).1, ?_⟩
      change f x ≤ r
      apply le_of_forall_gt_imp_ge_of_dense
      intro t ht
      exact (hsub ⟨t, ht⟩ (mem_iInter.mp hx _)).2
    · intro x hx
      exact mem_iInter.mpr fun t => subset_closure
        ⟨hx.1, lt_of_le_of_lt (show f x ≤ r from hx.2) t.2⟩
  rw [← heq]
  apply isPreconnected_iInter_of_directed_isCompact C
  · intro s t
    refine ⟨⟨min s t, (show r < min (s : ℝ) (t : ℝ) from lt_min (show r < s from s.2) (show r < t
        from t.2))⟩, ?_, ?_⟩
    · exact closure_mono (fun _ hx => ⟨hx.1, lt_of_lt_of_le (show f _ < min s t from hx.2)
        (min_le_left _ _)⟩)
    · exact closure_mono (fun _ hx => ⟨hx.1, lt_of_lt_of_le (show f _ < min s t from hx.2)
        (min_le_right _ _)⟩)
  · intro t
    exact hS.of_isClosed_subset isClosed_closure ((hsub t).trans inter_subset_left)
  · intro t
    exact (hconn t t.2).closure

theorem isPreconnected_inter_ge_of_isCompact_of_forall_inter_gt
    {S : Set X} (hS : IsCompact S) {f : X → ℝ} (hf : ContinuousOn f S) (r : ℝ)
    (hconn : ∀ t, t < r → IsPreconnected (S ∩ {x | t < f x})) :
    IsPreconnected (S ∩ {x | r ≤ f x}) := by
  have h := isPreconnected_inter_le_of_isCompact_of_forall_inter_lt hS hf.neg (-r) (by
    intro t ht
    have ht' : -t < r := by linarith
    change IsPreconnected (S ∩ {x | -f x < t})
    simpa only [neg_lt] using hconn (-t) ht')
  change IsPreconnected (S ∩ {x | -f x ≤ -r}) at h
  simpa only [neg_le_neg_iff] using h

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/CompactIntersection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightRegularity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem one_lt_encard_levelPolygons_of_mem_heightSingularPoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ heightSingularPoints K.space ℓ) :
    1 < (levelPolygons K.space ℓ (ℓ p)).encard := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hpv := heightSingularPoints_subset_vertices K
    hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hdimE ℓ.toLinearMap
    hlinear hinj hp
  have hmem : p ∈ ⋃₀ levelPolygons K.space ℓ (ℓ p) :=
    mem_sUnion_levelPolygons_of_mem_heightSingularPoints K hK.isCombinatorialManifold
      hdimE ℓ.toLinearMap hlinear hinj hp
  obtain ⟨J, hJ, hpJ⟩ := mem_sUnion.mp hmem
  by_contra hnot
  have hcount : (levelPolygons K.space ℓ (ℓ p)).encard ≤ 1 := le_of_not_gt hnot
  have hsubsingle := encard_le_one_iff_subsingleton.mp hcount
  have hfiber : K.space ∩ {x | ℓ x = ℓ p} = J := by
    have hcover : K.space ∩ {x | ℓ x = ℓ p} =
        {p} ∪ ⋃₀ levelPolygons K.space ℓ (ℓ p) :=
      fiber_eq_singleton_union_sUnion_levelPolygons K hK.isCombinatorialManifold
        hdimE ℓ.toLinearMap hlinear hinj hpv
    refine Subset.antisymm ?_ hJ.2
    intro x hx
    rcases hcover.subset hx with hxp | hx
    · exact hxp ▸ hpJ
    · obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      exact hsubsingle hC hJ ▸ hxC
  have hcircle : IsPLSphere 1 (K.space ∩ {x | ℓ x = ℓ p}) := hfiber.symm ▸ hJ.1
  exact notMem_heightSingularPoints_of_isPLSphere_one_fiber K hK hdimE ℓ hℓ hinj hpv hcircle hp

theorem heightSingularPoints_eq_empty_of_heightIndex_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) : heightSingularPoints K.space ℓ = ∅ := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  let _ : Fintype (heightSingularPoints K.space ℓ) :=
    (finite_heightSingularPoints K hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ.toLinearMap hlinear hinj).fintype
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hsum : ∑ q : heightSingularPoints K.space ℓ,
      ((levelPolygons K.space ℓ (ℓ q)).encard - 1) = 0 := by
    simpa only [heightIndex, tsum_fintype] using hzero
  have hterm : (levelPolygons K.space ℓ (ℓ p)).encard - 1 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp hsum
      ⟨p, hp⟩ (Finset.mem_univ _)
  exact (not_le_of_gt (one_lt_encard_levelPolygons_of_mem_heightSingularPoints K hK
    hdimE ℓ hℓ hinj hp)) (tsub_eq_zero_iff_le.mp hterm)

theorem heightIndex_eq_zero_iff_heightSingularPoints_eq_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) :
    heightIndex K.space ℓ = 0 ↔ heightSingularPoints K.space ℓ = ∅ :=
  ⟨heightSingularPoints_eq_empty_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj,
    heightIndex_eq_zero_of_no_singular_points⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightRegularity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LinkHeightConnected.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPreconnected_inter_lt_of_circle_height_section_encard_le_two
    (L : Geometry.SimplicialComplex ℝ E) (hL : IsPLSphere 1 L.space)
    (ℓ : E →L[ℝ] ℝ) (r : ℝ) (havoid : ∀ v ∈ L.vertices, ℓ v ≠ r)
    (hcard : (L.space ∩ {x | ℓ x = r}).encard ≤ 2) :
    IsPreconnected (L.space ∩ {x | ℓ x < r}) := by
  rcases height_section_eq_empty_or_pair_of_encard_le_two L hL ℓ r havoid hcard with
    hempty | ⟨a, b, hab, hpair⟩
  · have hcover : L.space ⊆ {x | ℓ x < r} ∪ {x | r < ℓ x} := by
      intro x hx
      have hne : ℓ x ≠ r := fun heq => by
        have hz : x ∈ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) := ⟨hx, heq⟩
        exact hempty.subset hz
      exact lt_or_gt_of_ne hne
    have hsplit := IsPreconnected.subset_or_subset
      (isOpen_lt ℓ.continuous continuous_const) (isOpen_lt continuous_const ℓ.continuous)
      (disjoint_left.mpr fun x hx hy => lt_asymm (show ℓ x < r from hx) (show r < ℓ x from hy))
          hcover hL.isConnected.isPreconnected
    rcases hsplit with hbelow | habove
    · rw [inter_eq_left.mpr hbelow]
      exact hL.isConnected.isPreconnected
    · have heq : L.space ∩ {x | ℓ x < r} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxr⟩
        exact lt_asymm (show ℓ x < r from hxr) (show r < ℓ x from habove hx)
      rw [heq]
      exact isPreconnected_empty
  · have hpair' : L.space ∩ {x | ℓ x = r} = {a, b} := hpair
    have ha : a ∈ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) :=
      hpair.symm.subset (Set.mem_insert a {b})
    obtain ⟨hneg, hpos⟩ := exists_lt_and_gt_of_mem_height_section_of_avoids_vertices L ℓ r havoid ha
    obtain ⟨γ, δ, -, hδ, -, -, hδ0, hδ1⟩ :=
      exists_isPLHomeomorphOn_Icc_inter_of_fiber_pair hL ℓ.continuous.continuousOn hpair' hab hpos
          hneg
    have hconn := hδ.isConnected_sdiff_endpoints (show (0 : ℝ) < 1 by norm_num)
    rw [hδ0, hδ1] at hconn
    have heq : (L.space ∩ {x | ℓ x ≤ r}) \ {a, b} = L.space ∩ {x | ℓ x < r} := by
      ext x
      constructor
      · rintro ⟨⟨hxL, hxle⟩, hxends⟩
        exact ⟨hxL, lt_of_le_of_ne hxle (fun heq => hxends (hpair'.subset ⟨hxL, heq⟩))⟩
      · rintro ⟨hxL, hxlt⟩
        have hxlt' : ℓ x < r := hxlt
        exact ⟨⟨hxL, hxlt'.le⟩, fun hxends => hxlt'.ne (hpair'.symm.subset hxends).2⟩
    rw [heq] at hconn
    exact hconn.isPreconnected

theorem isPreconnected_inter_gt_of_circle_height_section_encard_le_two
    (L : Geometry.SimplicialComplex ℝ E) (hL : IsPLSphere 1 L.space)
    (ℓ : E →L[ℝ] ℝ) (r : ℝ) (havoid : ∀ v ∈ L.vertices, ℓ v ≠ r)
    (hcard : (L.space ∩ {x | ℓ x = r}).encard ≤ 2) :
    IsPreconnected (L.space ∩ {x | r < ℓ x}) := by
  have havoid' : ∀ v ∈ L.vertices, (-ℓ) v ≠ -r := by
    intro v hv heq
    exact havoid v hv (neg_injective heq)
  have hcard' : (L.space ∩ {x | (-ℓ) x = -r}).encard ≤ 2 := by
    simpa only [neg_apply, neg_inj] using hcard
  simpa only [neg_apply, neg_lt_neg_iff] using
    isPreconnected_inter_lt_of_circle_height_section_encard_le_two L hL (-ℓ) (-r) havoid' hcard'

theorem isPreconnected_geometricLink_halfSpaces_of_notMem_heightSingularPoints
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : {p} ∈ K.faces) (hregular : p ∉ heightSingularPoints K.space ℓ) :
    IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x < ℓ p}) ∧
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ p < ℓ x}) := by
  have hlink : IsPLSphere 1 (SimplicialComplex.geometricLink K {p}).space :=
    isPLSphere_geometricLink_of_isPLSphere K hK hp
  have havoid : ∀ v ∈ (SimplicialComplex.geometricLink K {p}).vertices, ℓ v ≠ ℓ p := by
    intro v hv heq
    have hvK : v ∈ K.vertices := SimplicialComplex.geometricLink_le K {p} hv
    have hvp : v = p := hinj hvK hp heq
    exact notMem_geometricLink_space K
      (hvp ▸ (SimplicialComplex.geometricLink K {p}).vertices_subset_space hv)
  have hcard : ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤ 2 :=
    encard_geometricLink_fiber_le_two_of_notMem_heightSingularPoints K hp ℓ.toLinearMap hregular
  exact ⟨isPreconnected_inter_lt_of_circle_height_section_encard_le_two _ hlink ℓ (ℓ p) havoid
      hcard,
    isPreconnected_inter_gt_of_circle_height_section_encard_le_two _ hlink ℓ (ℓ p) havoid hcard⟩

theorem isPreconnected_geometricLink_halfSpaces_of_heightIndex_eq_zero
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) {p : E} (hp : {p} ∈ K.faces) :
    IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x < ℓ p}) ∧
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ p < ℓ x}) := by
  apply isPreconnected_geometricLink_halfSpaces_of_notMem_heightSingularPoints K hK ℓ hinj hp
  rw [heightSingularPoints_eq_empty_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero]
  exact notMem_empty p

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LinkHeightConnected.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightSubcomplex.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_restrict_affine_lt_vertices_iff
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {v : E} :
    v ∈ (restrict K {x | a x < r}).vertices ↔ v ∈ K.vertices ∧ a v < r := by
  change ({v} ∈ K.faces ∧ convexHull ℝ (({v} : Finset E) : Set E) ⊆ {x | a x < r}) ↔ _
  simp only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, mem_ofPred_eq]
  rfl

theorem mem_restrict_affine_lt_faces_iff
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {s : Finset E} :
    s ∈ (restrict K {x | a x < r}).faces ↔ s ∈ K.faces ∧ ∀ v ∈ s, a v < r := by
  constructor
  · rintro ⟨hs, hsub⟩
    exact ⟨hs, fun v hv => hsub (subset_convexHull ℝ _ hv)⟩
  · rintro ⟨hs, hverts⟩
    exact ⟨hs, convexHull_min hverts ((convex_Iio r).affine_preimage a)⟩

theorem subcomplexBarycentricMass_pos_on_affine_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {x : E} (hx : x ∈ K.space ∩ {x | a x < r}) :
    0 < subcomplexBarycentricMass K (restrict K {x | a x < r}) x := by
  classical
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hx.1
  have hxc := openSimplex_subset_convexHull s hxs
  obtain ⟨v, hvs, hvr⟩ : ∃ v ∈ s, a v < r := by
    by_contra h
    push Not at h
    have hsub : convexHull ℝ (s : Set E) ⊆ {y | r ≤ a y} :=
      convexHull_min h ((convex_Ici r).affine_preimage a)
    exact not_lt_of_ge (show r ≤ a x from hsub hxc) (show a x < r from hx.2)
  have hvL : v ∈ (restrict K {x | a x < r}).vertices := by
    refine ⟨K.down_closed hs (Finset.singleton_subset_iff.mpr hvs)
      (Finset.singleton_nonempty v), ?_⟩
    simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, mem_ofPred_eq]
        using hvr
  rw [subcomplexBarycentricMass_eq_sum_filter K _ hs hxc]
  exact Finset.sum_pos' (fun w hw => weights_nonneg hxc (Finset.mem_filter.mp hw).1)
    ⟨v, Finset.mem_filter.mpr ⟨hvs, hvL⟩, (mem_openSimplex_self_iff (K.indep hs) hxc).mp hxs v hvs⟩

theorem subcomplexBarycentricProjection_mem_restrict_affine_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {x : E} (hx : x ∈ K.space ∩ {x | a x < r}) :
    subcomplexBarycentricProjection K (restrict K {x | a x < r}) x ∈
      (restrict K {x | a x < r}).space := by
  classical
  let L := restrict K {x | a x < r}
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx.1
  have hp := subcomplexBarycentricProjection_mem_convexHull_filter K L hs hxs
    (subcomplexBarycentricMass_pos_on_affine_lt K a r hx)
  have hne : (s.filter fun v => v ∈ L.vertices).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hp⟩)
  refine L.convexHull_subset_space ⟨K.down_closed hs (Finset.filter_subset _ _) hne, ?_⟩ hp
  apply convexHull_min _ ((convex_Iio r).affine_preimage a)
  intro v hv
  exact restrict_space_subset K _ (L.vertices_subset_space (Finset.mem_filter.mp hv).2)

theorem continuousOn_subcomplexBarycentricProjection_affine_lt [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (a : E →ᵃ[ℝ] ℝ) (r : ℝ) :
    ContinuousOn (subcomplexBarycentricProjection K (restrict K {x | a x < r}))
      (K.space ∩ {x | a x < r}) := by
  exact (((continuousOn_subcomplexBarycentricMass K _).mono inter_subset_left).inv₀
    (fun x hx => (subcomplexBarycentricMass_pos_on_affine_lt K a r hx).ne')).smul
    ((continuousOn_subcomplexBarycentricMoment K _).mono inter_subset_left)

theorem subcomplexBarycentricProjection_image_affine_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (a : E →ᵃ[ℝ] ℝ) (r : ℝ) :
    subcomplexBarycentricProjection K (restrict K {x | a x < r}) ''
      (K.space ∩ {x | a x < r}) = (restrict K {x | a x < r}).space := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact subcomplexBarycentricProjection_mem_restrict_affine_lt K a r hx
  · intro x hx
    exact ⟨x, ⟨space_mono_of_faces_subset (restrict_faces_subset K _) hx,
      restrict_space_subset K _ hx⟩,
      subcomplexBarycentricProjection_eq_self (restrict_faces_subset K _) hx⟩

theorem isPreconnected_restrict_affine_lt_of_isPreconnected [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (a : E →ᵃ[ℝ] ℝ) (r : ℝ)
    (h : IsPreconnected (K.space ∩ {x | a x < r})) :
    IsPreconnected (restrict K {x | a x < r}).space := by
  rw [← subcomplexBarycentricProjection_image_affine_lt K a r]
  exact h.image _ (continuousOn_subcomplexBarycentricProjection_affine_lt K a r)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightSubcomplex.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightSublevelConnected.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isPreconnected_inter_affine_lt_of_edgeGraph_preconnected
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) (r : ℝ)
    (hG : ((SimplicialComplex.edgeGraph K).induce {v : K.vertices | a v < r}).Preconnected) :
    IsPreconnected (K.space ∩ {x | a x < r}) := by
  classical
  let V := {v : K.vertices | a v < r}
  let C := fun v : V => closedStar K (v : K.vertices) ∩ {x | a x < r}
  have hcover : K.space ∩ {x | a x < r} = ⋃ v : V, C v := by
    apply Subset.antisymm
    · rintro x ⟨hxK, hxr⟩
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
      obtain ⟨v, hv, hvr⟩ : ∃ v ∈ s, a v < r := by
        by_contra h
        push Not at h
        have hsub : convexHull ℝ (s : Set E) ⊆ {y | r ≤ a y} :=
          convexHull_min h ((convex_Ici r).affine_preimage a)
        exact not_lt_of_ge (show r ≤ a x from hsub hxs) (show a x < r from hxr)
      have hvK : v ∈ K.vertices :=
        K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      exact mem_iUnion.mpr ⟨⟨⟨v, hvK⟩, hvr⟩,
        mem_biUnion ⟨hs, subset_convexHull ℝ _ hv⟩ hxs, hxr⟩
    · intro x hx
      obtain ⟨v, hxv, hxr⟩ := mem_iUnion.mp hx
      exact ⟨closedStar_subset_space K _ hxv, hxr⟩
  rw [hcover]
  apply IsPreconnected.iUnion_of_reflTransGen
  · intro v
    exact (((starConvex_closedStar K).inter
      (((convex_Iio r).affine_preimage a).starConvex v.2)).isPathConnected
      ⟨mem_closedStar_of_singleton_mem K v.1.2, v.2⟩).isConnected.isPreconnected
  · intro u v
    have hadj {b c : V}
        (hbc : ((SimplicialComplex.edgeGraph K).induce V).Adj b c) : (C b ∩ C c).Nonempty := by
      refine ⟨b.1, ⟨mem_closedStar_of_singleton_mem K b.1.2, b.2⟩, ?_, b.2⟩
      exact mem_biUnion
        ⟨hbc.2, subset_convexHull ℝ (({(b.1 : E), (c.1 : E)} : Finset E) : Set E) (by simp)⟩
        (subset_convexHull ℝ (({(b.1 : E), (c.1 : E)} : Finset E) : Set E) (by simp))
    apply Relation.ReflTransGen.mono (fun _ _ h => hadj h)
    exact (((SimplicialComplex.edgeGraph K).induce V).reachable_iff_reflTransGen u v).mp (hG u v)

theorem isPreconnected_inter_affine_lt_of_preconnected_lower_links [FiniteDimensional ℝ E]
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPreconnected K.space) (a : E →ᵃ[ℝ] ℝ) (hinj : InjOn a K.vertices)
    (hlinks : ∀ p ∈ K.vertices,
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | a x < a p})) (r : ℝ) :
    IsPreconnected (K.space ∩ {x | a x < r}) := by
  classical
  let G := SimplicialComplex.edgeGraph K
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  have hG : G.Preconnected := edgeGraph_preconnected_of_isPreconnected_space K hK
  have hf : Function.Injective (fun v : K.vertices => a v) :=
    fun u v huv => Subtype.ext (hinj u.2 v.2 huv)
  apply isPreconnected_inter_affine_lt_of_edgeGraph_preconnected K a r
  apply Combinatorics.preconnected_induce_lt_of_lower_neighbors_reachable G hG _ hf
  intro p u v hpu hpv
  let L := restrict (SimplicialComplex.geometricLink K {p.val}) {x | a x < a p}
  let _ : Finite L.faces := (restrict_faces_finite _ _).to_subtype
  have hL : (SimplicialComplex.edgeGraph L).Preconnected :=
    edgeGraph_preconnected_of_isPreconnected_space L
      (isPreconnected_restrict_affine_lt_of_isPreconnected _ a (a p) (hlinks p p.2))
  have hmem (w : {x : K.vertices | a x < a p}) (hpw : G.Adj p w) : (w.1 : E) ∈ L.vertices := by
    apply (mem_restrict_affine_lt_vertices_iff _ a (a p)).mpr
    refine ⟨?_, w.2⟩
    apply (SimplicialComplex.mem_geometricLink_singleton K p {w.1.val}).mpr
    refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · simpa only [Finset.mem_singleton] using fun h => hpw.1 (Subtype.ext h)
    · convert hpw.2 using 1
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
  let φ : SimplicialComplex.edgeGraph L →g G.induce {x : K.vertices | a x < a p} := {
    toFun x :=
      let hx := (mem_restrict_affine_lt_vertices_iff _ a (a p)).mp x.2
      ⟨⟨x, SimplicialComplex.geometricLink_le K {p.val} hx.1⟩, hx.2⟩
    map_rel' := by
      intro x y hxy
      refine ⟨?_, SimplicialComplex.geometricLink_le K {p.val} hxy.2.1⟩
      intro heq
      apply hxy.1
      apply Subtype.ext
      exact congrArg (fun z : K.vertices => (z : E)) heq
  }
  exact (hL ⟨u.1, hmem u hpu⟩ ⟨v.1, hmem v hpv⟩).map φ

theorem isPreconnected_halfSpaces_of_heightIndex_eq_zero [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ) :
    IsPreconnected (K.space ∩ {x | ℓ x < r}) ∧
      IsPreconnected (K.space ∩ {x | r < ℓ x}) := by
  classical
  have hlinks (p : E) (hp : p ∈ K.vertices) :=
    isPreconnected_geometricLink_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero hp
  refine ⟨isPreconnected_inter_affine_lt_of_preconnected_lower_links K hK.isConnected.isPreconnected
    ℓ.toLinearMap.toAffineMap hinj (fun p hp => (hlinks p hp).1) r, ?_⟩
  have hinj' : InjOn (-ℓ) K.vertices := by
    intro x hx y hy hxy
    exact hinj hx hy (neg_injective hxy)
  have hlinks' : ∀ p ∈ K.vertices,
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | (-ℓ) x < (-ℓ) p}) := by
    intro p hp
    simpa only [neg_apply, neg_lt_neg_iff] using (hlinks p hp).2
  have h := isPreconnected_inter_affine_lt_of_preconnected_lower_links K
      hK.isConnected.isPreconnected
    (-ℓ).toLinearMap.toAffineMap hinj' hlinks' (-r)
  change IsPreconnected (K.space ∩ {x | -ℓ x < -r}) at h
  simpa only [neg_lt_neg_iff] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightSublevelConnected.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightFiberClosure.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_closure_inter_lt_of_notMem_vertices
    (K : Geometry.SimplicialComplex ℝ E) (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ K.vertices)
    {x : E} (hx : x ∈ K.space) (hxv : x ∉ K.vertices) :
    x ∈ closure (K.space ∩ {y | ℓ y < ℓ x}) := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hx
  have hverts (v : E) (hv : v ∈ s) : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hnotconst : ¬ ∀ v ∈ s, ℓ v = ℓ x := by
    intro hconst
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hsub : (s : Set E) ⊆ {v} := fun w hw =>
      hinj (hverts w hw) (hverts v hv) ((hconst w hw).trans (hconst v hv).symm)
    have hxv' : x = v := convexHull_min hsub (convex_singleton v)
      (openSimplex_subset_convexHull s hxs)
    exact hxv (hxv' ▸ hverts v hv)
  obtain ⟨v, hv, hvlt⟩ : ∃ v ∈ s, ℓ v < ℓ x := by
    by_contra h
    push Not at h
    exact hnotconst ((affineMap_eq_iff_of_mem_openSimplex_of_ge
      ℓ.toLinearMap.toAffineMap hxs h).mp rfl)
  have hsegment : openSegment ℝ x v ⊆ K.space ∩ {y | ℓ y < ℓ x} := by
    intro y hy
    refine ⟨K.convexHull_subset_space hs ((convex_convexHull ℝ (s : Set E)).segment_subset
      (openSimplex_subset_convexHull s hxs) (subset_convexHull ℝ _ hv)
      (openSegment_subset_segment ℝ x v hy)), ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
    change ℓ (a • x + b • v) < ℓ x
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * ℓ x + b * ℓ v < a * ℓ x + b * ℓ x := add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
          hvlt hb)
      _ = ℓ x := by rw [← add_mul, hab, one_mul]
  exact closure_mono hsegment (segment_subset_closure_openSegment (left_mem_segment ℝ x v))

theorem closure_inter_lt_eq_inter_le_of_preconnected
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hconn : IsPreconnected (K.space ∩ {x | ℓ x ≤ r}))
    (hne : (K.space ∩ {x | ℓ x ≤ r}).Nontrivial) :
    closure (K.space ∩ {x | ℓ x < r}) = K.space ∩ {x | ℓ x ≤ r} := by
  have hcompact : IsCompact K.space := by
    rw [Geometry.SimplicialComplex.space, biUnion_eq_iUnion]
    exact isCompact_iUnion fun s : K.faces => s.1.finite_toSet.isCompact_convexHull ℝ
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx => ⟨hx.1, le_of_lt (show ℓ _ < r from hx.2)⟩)
      (hcompact.isClosed.inter (isClosed_le ℓ.continuous continuous_const))
  · have hdense := Topology.IsPreconnected.subset_closure_sdiff_finite hconn hne
      (SimplicialComplex.finite_vertices K)
    apply hdense.trans
    apply closure_minimal _ isClosed_closure
    rintro x ⟨⟨hxK, hxr⟩, hxv⟩
    rcases lt_or_eq_of_le (show ℓ x ≤ r from hxr) with hxlt | hxeq
    · exact subset_closure ⟨hxK, hxlt⟩
    · have h := mem_closure_inter_lt_of_notMem_vertices K ℓ hinj hxK hxv
      rwa [hxeq] at h

theorem closure_halfSpaces_of_heightIndex_eq_zero [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z) :
    closure (K.space ∩ {x | ℓ x < r}) = K.space ∩ {x | ℓ x ≤ r} ∧
      closure (K.space ∩ {x | r < ℓ x}) = K.space ∩ {x | r ≤ ℓ x} := by
  have hstrict (t : ℝ) := isPreconnected_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj
      hzero t
  have hle := Topology.isPreconnected_inter_le_of_isCompact_of_forall_inter_lt
    hK.isPolyhedron.isCompact ℓ.continuous.continuousOn r (fun t _ => (hstrict t).1)
  have hge := Topology.isPreconnected_inter_ge_of_isCompact_of_forall_inter_gt
    hK.isPolyhedron.isCompact ℓ.continuous.continuousOn r (fun t _ => (hstrict t).2)
  obtain ⟨y, hy, hyr⟩ := hbelow
  obtain ⟨z, hz, hrz⟩ := habove
  obtain ⟨x, hx, hxr⟩ := hK.isConnected.isPreconnected.intermediate_value hy hz
    ℓ.continuous.continuousOn ⟨hyr.le, hrz.le⟩
  have hnele : (K.space ∩ {w | ℓ w ≤ r}).Nontrivial :=
    ⟨y, ⟨hy, hyr.le⟩, x, ⟨hx, hxr.le⟩, fun h => hyr.ne (h ▸ hxr)⟩
  refine ⟨closure_inter_lt_eq_inter_le_of_preconnected K ℓ hinj r hle hnele, ?_⟩
  have hinj' : InjOn (-ℓ) K.vertices := fun u hu v hv huv => hinj hu hv (neg_injective huv)
  have hge' : IsPreconnected (K.space ∩ {w | (-ℓ) w ≤ -r}) := by
    simpa only [neg_apply, neg_le_neg_iff] using hge
  have hnege' : (K.space ∩ {w | (-ℓ) w ≤ -r}).Nontrivial := by
    refine ⟨z, ⟨hz, neg_le_neg hrz.le⟩, x, ⟨hx, neg_le_neg hxr.ge⟩, ?_⟩
    intro h
    exact hrz.ne (h ▸ hxr.symm)
  have h := closure_inter_lt_eq_inter_le_of_preconnected K (-ℓ) hinj' (-r) hge' hnege'
  simpa only [neg_apply, neg_lt_neg_iff, neg_le_neg_iff] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightFiberClosure.lean ======
