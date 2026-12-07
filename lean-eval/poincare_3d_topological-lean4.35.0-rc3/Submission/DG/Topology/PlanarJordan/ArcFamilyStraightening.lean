-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PolygonalJordan.lean, DifferentialGeometry/Topology/PiecewiseLinear/FiniteIntersection.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskFrontierPerturbation.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarArcNeighborhood.lean, DifferentialGeometry/Topology/PlanarJordan/PolygonalCrosscut.lean, DifferentialGeometry/Topology/PlanarJordan/CrosscutFamily.lean, DifferentialGeometry/Topology/PlanarJordan/ArcStraightening.lean, DifferentialGeometry/Topology/PlanarJordan/ArcFamilyStraightening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PlanarSchoenflies
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology
import Submission.DG.Topology.PlanarJordan.ArcDiskNeighborhood
import Submission.DG.Topology.PlanarJordan.CrosscutExtension
import Submission.DG.Topology.Homeomorph.UniformGluing
import Submission.DG.Topology.PiecewiseLinear.InteriorAccess
import Submission.DG.Topology.PiecewiseLinear.PolygonalArcBall
import Submission.DG.Topology.PiecewiseLinear.BallComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonalJordan.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Schoenflies

open Classical in
theorem isPLSphere_one_of_isJordanCurve_of_isPolygonal {J : Set Plane}
    (hJ : IsJordanCurve J) (hpoly : IsPolygonal J) : IsPLSphere 1 J := by
  obtain ⟨m, P, hP⟩ := exists_closedPolygon hJ hpoly
  let Q : LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle := {
    n := m + 3
    three_le := by omega
    vertex := P.vertex
    adjacent_ne := P.vertex_ne
    consecutive_inter := by
      intro i
      have hc := P.corner (i + 1)
      simp only [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at hc
      have hdet : Plane.det (P.vertex (i + 1) - P.vertex i)
          (P.vertex (i + 2) - P.vertex (i + 1)) ≠ 0 := by
        intro hzero
        apply hc
        calc
          Plane.det (P.vertex i - P.vertex (i + 1)) (P.vertex (i + 2) - P.vertex (i + 1)) =
              -Plane.det (P.vertex (i + 1) - P.vertex i) (P.vertex (i + 2) - P.vertex (i + 1)) := by
            simp only [Plane.det, Plane.sub_apply]
            ring
          _ = 0 := by rw [hzero, neg_zero]
      exact Subset.antisymm (segment_inter_shared hdet)
        (singleton_subset_iff.mpr ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    nonadjacent_disjoint := by
      intro i j hij hprev hnext
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hi := P.edges_meet i j hij hx
      have hj := P.edges_meet j i hij.symm ⟨hx.2, hx.1⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact hij (P.vertex_inj (hi.symm.trans hj))
      · exact hprev (P.vertex_inj (hi.symm.trans hj))
      · exact hnext (P.vertex_inj (hi.symm.trans hj)).symm
      · exact hij (add_right_cancel (P.vertex_inj (hi.symm.trans hj))) }
  have hcarrier : Q.carrier = J := hP
  exact hcarrier ▸ isPLSphere_one_carrier Q

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonalJordan.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FiniteIntersection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_small_homeomorph_finite_inter
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces] {m n : ℕ}
    (hK : ∀ s ∈ K.faces, s.card ≤ m + 1) (hL : ∀ t ∈ L.faces, t.card ≤ n + 1)
    (hdim : m + n ≤ Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → E, IsPLHomeomorphOn h univ univ ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧ (h '' K.space ∩ L.space).Finite := by
  obtain ⟨h, G, hh, hsmall, hfix, hGfin, hGspace, hcard⟩ :=
    exists_small_homeomorph_inter_dimension_le K L hK hL hU hKU hε
  have hGfinite : G.space.Finite := by
    apply hGfin.biUnion
    intro s hs
    have hc := hcard s hs
    have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hs)
    have hone : s.card = 1 := by omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hone
    simpa only [Finset.coe_singleton, convexHull_singleton] using finite_singleton x
  exact ⟨h, hh, hsmall, hfix, hGspace ▸ hGfinite⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FiniteIntersection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskFrontierPerturbation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLBall.exists_isPLBall_finite_frontier_inter
    {D C Z T U : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsPLBall 2 D)
    (hC : IsClosed C) (hCD : C ⊆ interior D) (hZ : IsClosed Z) (hDZ : Disjoint D Z)
    (hT : IsPolyhedron T) (hTI : interior T = ∅) (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ D', IsPLBall 2 D' ∧ C ⊆ interior D' ∧ D' ⊆ U ∧ Disjoint D' Z ∧
      (frontier D' ∩ T).Finite := by
  obtain ⟨K, hKfin, hKspace⟩ := hD.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLspace⟩ := hT.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hK : ∀ s ∈ K.faces, s.card ≤ 1 + 1 := fun s hs =>
    card_le_of_isPLSphere K (hKspace.symm ▸ hD.isPLSphere_frontier) hs
  have hL : ∀ s ∈ L.faces, s.card ≤ 1 + 1 := by
    intro s hs
    have hbound := card_le_finrank_succ_of_mem_faces L hs
    have hbound' : s.card ≤ 3 := by simpa using hbound
    by_contra hnot
    have hcard : s.card = 3 := by omega
    obtain ⟨x, hx⟩ := (isPLBall_convexHull_of_affineIndependent s (L.indep hs)
        hcard).interior_nonempty
    have hxT : x ∈ interior T := interior_mono
      ((L.convexHull_subset_space hs).trans hLspace.subset) hx
    rw [hTI] at hxT
    exact hxT
  let V := U \ (C ∪ Z)
  have hV : IsOpen V := hU.sdiff (hC.union hZ)
  have hKV : K.space ⊆ V := by
    intro x hx
    have hxF : x ∈ frontier D := hKspace ▸ hx
    have hxD : x ∈ D := hD.isPolyhedron.isClosed.frontier_subset hxF
    exact ⟨hDU hxD, fun hxCZ => hxCZ.elim (fun hxC => hxF.2 (hCD hxC))
      (fun hxZ => disjoint_left.mp hDZ hxD hxZ)⟩
  obtain ⟨f, hf, _, hfix, hfinite⟩ :=
    exists_small_homeomorph_finite_inter K L hK hL (by simp) hV hKV
      (by norm_num : (0 : ℝ) < 1)
  have hinj : Function.Injective f := by simpa only [injOn_univ] using hf.bijOn.injOn
  have hfixC : EqOn f id C := hfix.mono fun _ hx => fun h => h.2 (Or.inl hx)
  have hfixZ : EqOn f id Z := hfix.mono fun _ hx => fun h => h.2 (Or.inr hx)
  have hfixU : EqOn f id Uᶜ := hfix.mono fun _ hx => fun h => hx h.1
  have hfD := hf.restrict hD.isPolyhedron (subset_univ D)
  have hD' := hD.of_isPLHomeomorphOn hfD
  refine ⟨f '' D, hD', ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hfD.image_interior rfl]
    exact ⟨x, hCD hx, hfixC hx⟩
  · rintro x ⟨y, hy, rfl⟩
    by_contra hnot
    have heq : f y = y := hinj (hfixU hnot)
    exact hnot (heq.symm ▸ hDU hy)
  · refine disjoint_left.mpr ?_
    rintro x ⟨y, hy, rfl⟩ hxZ
    have heq : f y = y := hinj (hfixZ hxZ)
    exact disjoint_left.mp hDZ hy (heq ▸ hxZ)
  · rw [← hfD.image_frontier rfl hD.isPolyhedron.isClosed hD'.isPolyhedron.isClosed]
    simpa only [hKspace, hLspace] using hfinite

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskFrontierPerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarArcNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLBall_neighborhood_of_isArc {A U : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Schoenflies.IsArc A) (hU : U ∈ 𝓝ˢ A) :
    ∃ D : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 D ∧ A ⊆ interior D ∧ D ⊆ U := by
  obtain ⟨J, hJ, hpoly, hAJ, hJU⟩ :=
    PlanarJordan.exists_polygonal_jordan_neighborhood_of_isArc hA hU
  refine ⟨closure (Schoenflies.inside J),
    isPLBall_closure_inside_of_isPLSphere_one
      (isPLSphere_one_of_isJordanCurve_of_isPolygonal hJ hpoly), ?_, hJU⟩
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((Schoenflies.jordan_curve_theorem hJ).isOpen_inside.mem_nhds (hAJ hx)) subset_closure)

open Classical in
theorem exists_pairwise_disjoint_isPLBall_neighborhoods_of_isArc
    {ι : Type*} [Finite ι] (A U : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ i, Schoenflies.IsArc (A i)) (hU : ∀ i, U i ∈ 𝓝ˢ (A i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ D : ι → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsPLBall 2 (D i) ∧ A i ⊆ interior (D i) ∧ D i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (D i) (D j) := by
  have hfilters : Pairwise fun i j => Disjoint (𝓝ˢ (A i)) (𝓝ˢ (A j)) := by
    intro i j hij
    exact separatedNhds_iff_disjoint.mp (SeparatedNhds.of_isCompact_isCompact_isClosed
      (hA i).isCompact (hA j).isCompact (hA j).isClosed (hdis hij))
  obtain ⟨V, hV, hVdis⟩ := hfilters.exists_mem_filter_of_disjoint
  have hlocal (i : ι) := exists_isPLBall_neighborhood_of_isArc (hA i)
    (Filter.inter_mem (hU i) (hV i))
  choose D hD hAD hDU using hlocal
  exact ⟨D, fun i => ⟨hD i, hAD i, (hDU i).trans inter_subset_left⟩,
    fun i j hij => (hVdis hij).mono ((hDU i).trans inter_subset_right)
      ((hDU j).trans inter_subset_right)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarArcNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PolygonalCrosscut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies PiecewiseLinear

theorem exists_homeomorph_polygonal_crosscut
    {D P : Set Plane} {p q : Plane} (hD : IsPLBall 2 D)
    (hP : IsArcBetween P p q) (hp : p ∈ frontier D) (hq : q ∈ frontier D)
    (hPI : P \ {p, q} ⊆ interior D) :
    ∃ e : Plane ≃ₜ Plane, IsPolygonal (e '' P) ∧ EqOn e id (interior D)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam D := by
  have hpq : p ≠ q := by
    obtain ⟨f, _, hi, _, hf0, hf1⟩ := hP
    intro hpq
    exact zero_ne_one (hi zero_mem_I one_mem_I (hf0.trans (hpq.trans hf1.symm)))
  obtain ⟨Q, hQ⟩ := hD.exists_isCrosscut hp hq hpq
  obtain ⟨f⟩ := exists_arcHomeo hP hQ.arc
  have hinside : inside (frontier D) = interior D := hD.interior_eq_inside_frontier.symm
  obtain ⟨e, heP, hefix, hedist⟩ := exists_homeomorph_extending_crosscut
    (isJordanCurve_of_isPLSphere_one hD.isPLSphere_frontier) hP hQ.arc hp hq
    (hinside.symm ▸ hPI) hQ.sdiff_subset f
  have hclosed : frontier D ∪ inside (frontier D) = D := by
    rw [hinside, union_comm, ← closure_eq_interior_union_frontier,
        hD.isPolyhedron.isClosed.closure_eq]
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [heP.image_eq, f.image_eq]
    exact hQ.polygonal
  · simpa only [hinside] using hefix
  · simpa only [hclosed] using hedist

theorem exists_homeomorph_polygonal_crosscuts_of_tendsto_diam {ι : Type*}
    {D P : ι → Set Plane} {p q : ι → Plane} (hD : ∀ i, IsPLBall 2 (D i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hcontract : Filter.Tendsto (fun i => Metric.diam (D i)) Filter.cofinite (𝓝 0))
    (hP : ∀ i, IsArcBetween (P i) (p i) (q i))
    (hp : ∀ i, p i ∈ frontier (D i)) (hq : ∀ i, q i ∈ frontier (D i))
    (hPI : ∀ i, P i \ {p i, q i} ⊆ interior (D i))
    {ε : Plane → ℝ} (hε : ∀ x, 0 < ε x)
    (hdiam : ∀ i, ∀ x ∈ D i, Metric.diam (D i) < ε x) :
    ∃ e : Plane ≃ₜ Plane, (∀ i, IsPolygonal (e '' P i)) ∧
      EqOn e id (⋃ i, interior (D i))ᶜ ∧ ∀ x, dist (e x) x < ε x := by
  classical
  choose f hfpoly hffix hfdist using fun i =>
    exists_homeomorph_polygonal_crosscut (hD i) (hP i) (hp i) (hq i) (hPI i)
  have hfix (i : ι) : EqOn (f i) id (D i)ᶜ :=
    (hffix i).mono (compl_subset_compl.mpr interior_subset)
  obtain ⟨e, he, hefix, hedist⟩ :=
    Homeomorph.exists_gluing_dist_lt_of_tendstoUniformly f D hfix hdis
      (Homeomorph.tendstoUniformly_id_of_tendsto_diam f D hfix
        (fun i => (hD i).isPolyhedron.isCompact.isBounded) hcontract) hε
    (fun i x hx => (hfdist i x).trans_lt (hdiam i x hx))
  have hPD (i : ι) : P i ⊆ D i := by
    intro x hx
    by_cases hends : x ∈ ({p i, q i} : Set Plane)
    · rcases hends with rfl | rfl
      · exact (hD i).isPolyhedron.isClosed.frontier_subset (hp i)
      · exact (hD i).isPolyhedron.isClosed.frontier_subset (hq i)
    · exact interior_subset (hPI i ⟨hx, hends⟩)
  refine ⟨e, fun i => ?_, ?_, hedist⟩
  · rw [((he i).mono (hPD i)).image_eq]
    exact hfpoly i
  · intro x hx
    by_cases hxD : x ∈ ⋃ i, D i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
      rw [he i hxi]
      exact hffix i (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
    · exact hefix hxD

theorem exists_homeomorph_polygonal_crosscuts {ι : Type*} [Finite ι]
    {D P : ι → Set Plane} {p q : ι → Plane} (hD : ∀ i, IsPLBall 2 (D i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hP : ∀ i, IsArcBetween (P i) (p i) (q i))
    (hp : ∀ i, p i ∈ frontier (D i)) (hq : ∀ i, q i ∈ frontier (D i))
    (hPI : ∀ i, P i \ {p i, q i} ⊆ interior (D i))
    {ε : Plane → ℝ} (hε : ∀ x, 0 < ε x)
    (hdiam : ∀ i, ∀ x ∈ D i, Metric.diam (D i) < ε x) :
    ∃ e : Plane ≃ₜ Plane, (∀ i, IsPolygonal (e '' P i)) ∧
      EqOn e id (⋃ i, interior (D i))ᶜ ∧ ∀ x, dist (e x) x < ε x := by
  apply exists_homeomorph_polygonal_crosscuts_of_tendsto_diam hD hdis _ hP hp hq hPI hε hdiam
  simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PolygonalCrosscut.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/CrosscutFamily.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies PiecewiseLinear

private theorem mapsTo_of_eqOn_compl (e : Plane ≃ₜ Plane) {U : Set Plane}
    (he : EqOn e id Uᶜ) : MapsTo e U U := by
  intro x hx
  by_contra hnot
  have heq : e x = x := e.injective (he hnot)
  exact hnot (heq.symm ▸ hx)

private theorem arc_subset_of_diff_subset {R U : Set Plane} {p q : Plane}
    (hR : IsArcBetween R p q) (hU : IsClosed U) (hsub : R \ {p, q} ⊆ U) : R ⊆ U := by
  have hclose := closure_minimal hsub hU
  intro x hx
  by_cases he : x ∈ ({p, q} : Set Plane)
  · rcases he with rfl | rfl
    · exact hclose hR.left_mem_closure_diff
    · exact hclose hR.right_mem_closure_diff
  · exact hsub ⟨hx, he⟩

private theorem crosscut_subset_or_subset {D U V Q R : Set Plane} {p q : Plane}
    (hU : IsPLBall 2 U) (hV : IsPLBall 2 V) (hunion : U ∪ V = D) (hinter : U ∩ V = Q)
    (hUF : frontier U ⊆ frontier D ∪ Q) (hVF : frontier V ⊆ frontier D ∪ Q)
    (hQU : Q ⊆ frontier U) (hR : IsArcBetween R p q)
    (hRI : R \ {p, q} ⊆ interior D) (hRQ : Disjoint (R \ {p, q}) Q) : R ⊆ U ∨ R ⊆ V := by
  have hdis : Disjoint (interior U) (interior V) := by
    refine disjoint_left.mpr fun x hxU hxV => ?_
    exact (hQU (hinter ▸ ⟨interior_subset hxU, interior_subset hxV⟩)).2 hxU
  have hcover : R \ {p, q} ⊆ interior U ∪ interior V := by
    intro x hx
    have hxQ : x ∉ Q := fun hxQ => disjoint_left.mp hRQ hx hxQ
    have hxD := hRI hx
    rcases hunion.symm ▸ interior_subset hxD with hxU | hxV
    · refine Or.inl ((mem_interior_iff_notMem_frontier hxU).mpr fun hxF => ?_)
      exact (hUF hxF).elim (fun h => h.2 hxD) hxQ
    · refine Or.inr ((mem_interior_iff_notMem_frontier hxV).mpr fun hxF => ?_)
      exact (hVF hxF).elim (fun h => h.2 hxD) hxQ
  exact (hR.isPreconnected_diff.subset_or_subset isOpen_interior isOpen_interior hdis hcover).imp
    (fun h => arc_subset_of_diff_subset hR hU.isPolyhedron.isClosed (h.trans interior_subset))
    (fun h => arc_subset_of_diff_subset hR hV.isPolyhedron.isClosed (h.trans interior_subset))

private theorem exists_polygonal_crosscut_family {ι : Type*} (s : Finset ι)
    {D : Set Plane} {P : ι → Set Plane} {p q : ι → Plane}
    (hD : IsPLBall 2 D) (hP : ∀ i ∈ s, IsArcBetween (P i) (p i) (q i))
    (hp : ∀ i ∈ s, p i ∈ frontier D) (hq : ∀ i ∈ s, q i ∈ frontier D)
    (hPI : ∀ i ∈ s, P i \ {p i, q i} ⊆ interior D)
    (hdis : (s : Set ι).Pairwise fun i j => P i ∩ P j ⊆ frontier D) :
    ∃ e : Plane ≃ₜ Plane, (∀ i ∈ s, IsPolygonal (e '' P i)) ∧ EqOn e id (interior D)ᶜ := by
  classical
  induction s using Finset.strongInductionOn generalizing D P p q with
  | _ s ih =>
    by_cases hs : s = ∅
    · subst s
      exact ⟨Homeomorph.refl Plane, by simp, fun _ _ => rfl⟩
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    obtain ⟨e, hepoly, hefix, _⟩ := exists_homeomorph_polygonal_crosscut
      hD (hP a ha) (hp a ha) (hq a ha) (hPI a ha)
    let R (i : ι) := e '' P i
    have hep (i : ι) (hi : i ∈ s) : e (p i) = p i := hefix (hp i hi).2
    have heq (i : ι) (hi : i ∈ s) : e (q i) = q i := hefix (hq i hi).2
    have hR (i : ι) (hi : i ∈ s) : IsArcBetween (R i) (p i) (q i) := by
      simpa only [hep i hi, heq i hi] using isArcBetween_image e (hP i hi)
    have hRI (i : ι) (hi : i ∈ s) : R i \ {p i, q i} ⊆ interior D := by
      rintro y ⟨⟨x, hx, rfl⟩, hends⟩
      apply mapsTo_of_eqOn_compl e hefix
      apply hPI i hi
      refine ⟨hx, ?_⟩
      rintro (rfl | rfl)
      · exact hends (Or.inl (hep i hi))
      · exact hends (Or.inr (heq i hi))
    have hRdis : (s : Set ι).Pairwise fun i j => R i ∩ R j ⊆ frontier D := by
      intro i hi j hj hij y hy
      obtain ⟨x, hx, rfl⟩ := hy.1
      obtain ⟨z, hz, hzx⟩ := hy.2
      have hxF := hdis hi hj hij ⟨hx, e.injective hzx ▸ hz⟩
      rw [hefix hxF.2]
      exact hxF
    have hcross : IsCrosscut (frontier D) (R a) (p a) (q a) :=
      ⟨isJordanCurve_of_isPLSphere_one hD.isPLSphere_frontier, hR a ha, hepoly,
        hp a ha, hq a ha, by rw [← hD.interior_eq_inside_frontier]; exact hRI a ha⟩
    obtain ⟨U, V, hU, hV, hunion, hinter, hUF, hVF, hQU, hQV, _⟩ :=
      exists_isPLBall_pair_of_isCrosscut hD
        (isPLBall_one_of_isArcBetween_of_isPolygonal (hR a ha) hepoly) hcross
    have hUD : U ⊆ D := subset_union_left.trans hunion.subset
    have hVD : V ⊆ D := subset_union_right.trans hunion.subset
    have hside (i : ι) (hi : i ∈ s.erase a) : R i ⊆ U ∨ R i ⊆ V :=
      crosscut_subset_or_subset hU hV hunion hinter hUF hVF hQU
        (hR i (Finset.mem_erase.mp hi).2) (hRI i (Finset.mem_erase.mp hi).2)
        (disjoint_left.mpr fun x hx hxQ =>
          (hRdis (Finset.mem_erase.mp hi).2 ha (Finset.mem_erase.mp hi).1 ⟨hx.1, hxQ⟩).2
            (hRI i (Finset.mem_erase.mp hi).2 hx))
    let t := (s.erase a).filter fun i => R i ⊆ U
    let u := (s.erase a).filter fun i => ¬R i ⊆ U
    have ht : t ⊂ s := (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset ha)
    have hu : u ⊂ s := (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset ha)
    have htU (i : ι) (hi : i ∈ t) : R i ⊆ U := (Finset.mem_filter.mp hi).2
    have huV (i : ι) (hi : i ∈ u) : R i ⊆ V :=
      (hside i (Finset.mem_filter.mp hi).1).resolve_left (Finset.mem_filter.mp hi).2
    have htrace {W : Set Plane} (hW : W ⊆ D) {i : ι} (hi : i ∈ s) (hRW : R i ⊆ W) :
        p i ∈ frontier W ∧ q i ∈ frontier W := by
      exact ⟨⟨subset_closure (hRW (hR i hi).left_mem),
          fun hx => (hp i hi).2 (interior_mono hW hx)⟩,
        ⟨subset_closure (hRW (hR i hi).right_mem),
          fun hx => (hq i hi).2 (interior_mono hW hx)⟩⟩
    have hopen {W : Set Plane} (hWF : frontier W ⊆ frontier D ∪ R a)
        {i : ι} (hi : i ∈ s.erase a) (hRW : R i ⊆ W) :
        R i \ {p i, q i} ⊆ interior W := by
      intro x hx
      apply (mem_interior_iff_notMem_frontier (hRW hx.1)).mpr
      intro hxF
      rcases hWF hxF with hxD | hxQ
      · exact hxD.2 (hRI i (Finset.mem_erase.mp hi).2 hx)
      · exact (hRdis (Finset.mem_erase.mp hi).2 ha (Finset.mem_erase.mp hi).1
          ⟨hx.1, hxQ⟩).2 (hRI i (Finset.mem_erase.mp hi).2 hx)
    obtain ⟨f, hfpoly, hffix⟩ := ih t ht hU (fun i hi => hR i (ht.subset hi))
      (fun i hi => (htrace hUD (ht.subset hi) (htU i hi)).1)
      (fun i hi => (htrace hUD (ht.subset hi) (htU i hi)).2)
      (fun i hi => hopen hUF (Finset.mem_filter.mp hi).1 (htU i hi))
      (fun i hi j hj hij x hx =>
        ⟨subset_closure (htU i hi hx.1), fun hxU =>
          (hRdis (ht.subset hi) (ht.subset hj) hij hx).2 (interior_mono hUD hxU)⟩)
    obtain ⟨g, hgpoly, hgfix⟩ := ih u hu hV (fun i hi => hR i (hu.subset hi))
      (fun i hi => (htrace hVD (hu.subset hi) (huV i hi)).1)
      (fun i hi => (htrace hVD (hu.subset hi) (huV i hi)).2)
      (fun i hi => hopen hVF (Finset.mem_filter.mp hi).1 (huV i hi))
      (fun i hi j hj hij x hx =>
        ⟨subset_closure (huV i hi hx.1), fun hxV =>
          (hRdis (hu.subset hi) (hu.subset hj) hij hx).2 (interior_mono hVD hxV)⟩)
    have hfV : EqOn f id V := by
      intro x hxV
      apply hffix
      intro hxU
      exact (hQU (hinter ▸ ⟨interior_subset hxU, hxV⟩)).2 hxU
    have hgU : EqOn g id U := by
      intro x hxU
      apply hgfix
      intro hxV
      exact (hQV (hinter ▸ ⟨hxU, interior_subset hxV⟩)).2 hxV
    have hfU : MapsTo f U U := mapsTo_of_eqOn_compl f
      (hffix.mono (compl_subset_compl.mpr interior_subset))
    refine ⟨(e.trans f).trans g, ?_, ?_⟩
    · intro i hi
      change IsPolygonal ((g ∘ f ∘ e) '' P i)
      rw [image_comp, image_comp]
      change IsPolygonal (g '' (f '' R i))
      by_cases hia : i = a
      · subst i
        rw [((hfV.mono (hQV.trans hV.isPolyhedron.isClosed.frontier_subset)).image_eq),
          image_id, ((hgU.mono (hQU.trans hU.isPolyhedron.isClosed.frontier_subset)).image_eq),
          image_id]
        exact hepoly
      · have hierase : i ∈ s.erase a := Finset.mem_erase.mpr ⟨hia, hi⟩
        by_cases hiU : R i ⊆ U
        · have hit : i ∈ t := Finset.mem_filter.mpr ⟨hierase, hiU⟩
          rw [(hgU.mono (hfU.image_subset.trans' (image_mono hiU))).image_eq, image_id]
          exact hfpoly i hit
        · have hiu : i ∈ u := Finset.mem_filter.mpr ⟨hierase, hiU⟩
          rw [(hfV.mono (huV i hiu)).image_eq, image_id]
          exact hgpoly i hiu
    · intro x hx
      change g (f (e x)) = x
      rw [hefix hx, id_eq, hffix (fun hxU => hx (interior_mono hUD hxU)), id_eq,
        hgfix (fun hxV => hx (interior_mono hVD hxV))]
      rfl

theorem exists_homeomorph_polygonal_crosscuts_in_disk {ι : Type*} (s : Finset ι)
    {D : Set Plane} {P : ι → Set Plane} {p q : ι → Plane}
    (hD : IsPLBall 2 D) (hP : ∀ i ∈ s, IsArcBetween (P i) (p i) (q i))
    (hp : ∀ i ∈ s, p i ∈ frontier D) (hq : ∀ i ∈ s, q i ∈ frontier D)
    (hPI : ∀ i ∈ s, P i \ {p i, q i} ⊆ interior D)
    (hdis : (s : Set ι).Pairwise fun i j => P i ∩ P j ⊆ frontier D) :
    ∃ e : Plane ≃ₜ Plane, (∀ i ∈ s, IsPolygonal (e '' P i)) ∧
      EqOn e id (interior D)ᶜ ∧ ∀ x, dist (e x) x ≤ Metric.diam D := by
  obtain ⟨e, he, hefix⟩ := exists_polygonal_crosscut_family s hD hP hp hq hPI hdis
  refine ⟨e, he, hefix, fun x => ?_⟩
  by_cases hx : x ∈ D
  · exact Metric.dist_le_diam_of_mem hD.isPolyhedron.isCompact.isBounded
      (mapsTo_of_eqOn_compl e (hefix.mono (compl_subset_compl.mpr interior_subset)) hx) hx
  · rw [hefix (fun h => hx (interior_subset h)), id_eq, dist_self]
    exact Metric.diam_nonneg

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/CrosscutFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcStraightening.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies PiecewiseLinear

private theorem exists_interval_subarc_in_interior {f : ℝ → Plane} {D : Set Plane}
    (hf : ContinuousOn f unitInterval) (h0 : f 0 ∉ interior D) (h1 : f 1 ∉ interior D)
    {t : ℝ} (ht : t ∈ unitInterval) (htD : f t ∈ interior D) :
    ∃ a ∈ unitInterval, ∃ b ∈ unitInterval, a < t ∧ t < b ∧
      f a ∈ frontier D ∧ f b ∈ frontier D ∧ f '' Ioo a b ⊆ interior D := by
  have hleft : IsCompact (Icc 0 t ∩ f ⁻¹' (interior D)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isOpen_interior.isClosed_compl) inter_subset_left
  have hright : IsCompact (Icc t 1 ∩ f ⁻¹' (interior D)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.mono (Icc_subset_Icc_left ht.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isOpen_interior.isClosed_compl) inter_subset_left
  obtain ⟨a, ha, hmax⟩ := hleft.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  obtain ⟨b, hb, hmin⟩ := hright.exists_isLeast ⟨1, ⟨ht.2, le_rfl⟩, h1⟩
  have hat : a < t := lt_of_le_of_ne ha.1.2 (fun heq => ha.2 (heq.symm ▸ htD))
  have htb : t < b := lt_of_le_of_ne hb.1.1 (fun heq => hb.2 (heq ▸ htD))
  have hab := hat.trans htb
  have haI : a ∈ unitInterval := ⟨ha.1.1, ha.1.2.trans ht.2⟩
  have hbI : b ∈ unitInterval := ⟨ht.1.trans hb.1.1, hb.1.2⟩
  have hsub : Ioo a b ⊆ unitInterval := fun u hu => ⟨haI.1.trans hu.1.le, hu.2.le.trans hbI.2⟩
  have hint : ∀ u ∈ Ioo a b, f u ∈ interior D := by
    intro u hu
    by_contra hnot
    rcases le_total u t with hut | htu
    · exact (not_le_of_gt hu.1) (hmax ⟨⟨haI.1.trans hu.1.le, hut⟩, hnot⟩)
    · exact (not_le_of_gt hu.2) (hmin ⟨⟨htu, hu.2.le.trans hbI.2⟩, hnot⟩)
  have hfa : f a ∈ closure (interior D) := ((hf a haI).mono hsub).mem_closure
    (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩) hint
  have hfb : f b ∈ closure (interior D) := ((hf b hbI).mono hsub).mem_closure
    (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩) hint
  exact ⟨a, haI, b, hbI, hat, htb, ⟨closure_mono interior_subset hfa, ha.2⟩,
    ⟨closure_mono interior_subset hfb, hb.2⟩, image_subset_iff.mpr hint⟩

theorem exists_homeomorph_polygonal_arc_of_finite_frontier_inter
    {A D : Set Plane} {p q : Plane} (hA : IsArcBetween A p q) (hD : IsPLBall 2 D)
    (hp : p ∉ interior D) (hq : q ∉ interior D)
    (hfin : (A ∩ frontier D).Finite) (hout : IsPolyhedron (A \ interior D)) :
    ∃ e : Plane ≃ₜ Plane, IsPolygonal (e '' A) ∧ EqOn e id (interior D)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam D := by
  classical
  obtain ⟨f, hf, hi, himage, hf0, hf1⟩ := hA
  let F := unitInterval ∩ f ⁻¹' frontier D
  have hF : F.Finite := (hfin.subset (show f '' F ⊆ A ∩ frontier D from by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨himage ▸ mem_image_of_mem f ht.1, ht.2⟩)).of_finite_image (hi.mono inter_subset_left)
  let _ : Finite F := hF.to_subtype
  let I := {ab : F × F // ab.1.1 < ab.2.1 ∧ f '' Ioo ab.1.1 ab.2.1 ⊆ interior D}
  let _ : Fintype I := Fintype.ofFinite I
  let B (i : I) := f '' Icc i.1.1.1 i.1.2.1
  let a (i : I) := f i.1.1.1
  let b (i : I) := f i.1.2.1
  have hBI (i : I) : Icc i.1.1.1 i.1.2.1 ⊆ unitInterval :=
    Icc_subset_Icc i.1.1.2.1.1 i.1.2.2.1.2
  have hB (i : I) : IsArcBetween (B i) (a i) (b i) := by
    simpa only [uIcc_of_le i.2.1.le] using
      isArcBetween_subarc_of_injOn_I hf hi i.1.1.2.1 i.1.2.2.1 i.2.1.ne
  have hBp (i : I) : a i ∈ frontier D := i.1.1.2.2
  have hBq (i : I) : b i ∈ frontier D := i.1.2.2.2
  have hBinside (i : I) : B i \ {a i, b i} ⊆ interior D := by
    rintro x ⟨⟨u, hu, rfl⟩, hends⟩
    apply i.2.2
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩
    · rintro rfl
      exact hends (Or.inl rfl)
    · rintro rfl
      exact hends (Or.inr rfl)
  have hBdis : Pairwise fun i j : I => B i ∩ B j ⊆ frontier D := by
    intro i j hij x hx
    obtain ⟨u, hu, rfl⟩ := hx.1
    obtain ⟨v, hv, hvu⟩ := hx.2
    have huv := hi (hBI j hv) (hBI i hu) hvu
    subst v
    by_contra hxF
    have hia : i.1.1.1 < u := lt_of_le_of_ne hu.1 (fun h => hxF (h ▸ hBp i))
    have hib : u < i.1.2.1 := lt_of_le_of_ne hu.2 (fun h => hxF (h.symm ▸ hBq i))
    have hja : j.1.1.1 < u := lt_of_le_of_ne hv.1 (fun h => hxF (h ▸ hBp j))
    have hjb : u < j.1.2.1 := lt_of_le_of_ne hv.2 (fun h => hxF (h.symm ▸ hBq j))
    have hleft : i.1.1.1 = j.1.1.1 := by
      rcases lt_trichotomy i.1.1.1 j.1.1.1 with h | h | h
      · exact ((hBp j).2 (i.2.2 ⟨j.1.1.1, ⟨h, hja.trans hib⟩, rfl⟩)).elim
      · exact h
      · exact ((hBp i).2 (j.2.2 ⟨i.1.1.1, ⟨h, hia.trans hjb⟩, rfl⟩)).elim
    have hright : i.1.2.1 = j.1.2.1 := by
      rcases lt_trichotomy i.1.2.1 j.1.2.1 with h | h | h
      · exact ((hBq i).2 (j.2.2 ⟨i.1.2.1, ⟨hja.trans hib, h⟩, rfl⟩)).elim
      · exact h
      · exact ((hBq j).2 (i.2.2 ⟨j.1.2.1, ⟨hia.trans hjb, h⟩, rfl⟩)).elim
    exact hij (Subtype.ext (Prod.ext (Subtype.ext hleft) (Subtype.ext hright)))
  have hcover : A = (A \ interior D) ∪ ⋃ i : I, B i := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxI : x ∈ interior D
      · obtain ⟨t, ht, rfl⟩ := himage.symm ▸ hx
        obtain ⟨l, hl, u, hu, hlt, htu, hlf, huf, hint⟩ :=
          exists_interval_subarc_in_interior hf (hf0.symm ▸ hp) (hf1.symm ▸ hq) ht hxI
        let i : I := ⟨(⟨l, hl, hlf⟩, ⟨u, hu, huf⟩), hlt.trans htu, hint⟩
        exact Or.inr (mem_iUnion.mpr ⟨i, t, ⟨hlt.le, htu.le⟩, rfl⟩)
      · exact Or.inl ⟨hx, hxI⟩
    · refine union_subset sdiff_subset (iUnion_subset fun i => ?_)
      exact (image_mono (hBI i)).trans himage.subset
  obtain ⟨e, heB, hefix, hedist⟩ := exists_homeomorph_polygonal_crosscuts_in_disk
    (Finset.univ : Finset I) hD (fun i _ => hB i) (fun i _ => hBp i) (fun i _ => hBq i)
    (fun i _ => hBinside i) (fun i _ j _ hij => hBdis hij)
  have himagepoly : IsPolyhedron (e '' A) := by
    rw [hcover]
    rw [image_union, image_iUnion, (hefix.mono (show A \ interior D ⊆ (interior D)ᶜ from
      fun _ hx => hx.2)).image_eq, image_id]
    exact hout.union (IsPolyhedron.iUnion fun i =>
      (isPLBall_one_of_isArcBetween_of_isPolygonal (isArcBetween_image e (hB i))
        (heB i (Finset.mem_univ i))).isPolyhedron)
  have hA : IsArcBetween A p q := ⟨f, hf, hi, himage, hf0, hf1⟩
  exact ⟨e, himagepoly.isPolygonal_of_isArcBetween (isArcBetween_image e hA), hefix, hedist⟩

theorem exists_homeomorph_polygonal_arc_of_polygonal_ends
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hl : IsPolygonal (f '' Icc 0 a)) (hr : IsPolygonal (f '' Icc b 1))
    {U : Set Plane} (hU : U ∈ 𝓝ˢ (f '' Icc a b)) :
    ∃ D, IsPLBall 2 D ∧ f '' Icc a b ⊆ interior D ∧ D ⊆ U ∧
      Disjoint D {f 0, f 1} ∧ ∃ e : Plane ≃ₜ Plane,
        IsPolygonal (e '' (f '' unitInterval)) ∧ EqOn e id (interior D)ᶜ ∧
        ∀ x, dist (e x) x ≤ Metric.diam D := by
  have haI : a ∈ unitInterval := ⟨ha.le, hab.le.trans hb.le⟩
  have hbI : b ∈ unitInterval := ⟨ha.le.trans hab.le, hb.le⟩
  have hCI : Icc a b ⊆ unitInterval := Icc_subset_Icc ha.le hb.le
  have hCA : IsArcBetween (f '' Icc a b) (f a) (f b) := by
    simpa only [uIcc_of_le hab.le] using
      isArcBetween_subarc_of_injOn_I hf hi haI hbI hab.ne
  have hlA : IsArcBetween (f '' Icc 0 a) (f 0) (f a) := by
    simpa only [uIcc_of_le ha.le] using
      isArcBetween_subarc_of_injOn_I hf hi zero_mem_I haI ha.ne
  have hrA : IsArcBetween (f '' Icc b 1) (f b) (f 1) := by
    simpa only [uIcc_of_le hb.le] using
      isArcBetween_subarc_of_injOn_I hf hi hbI one_mem_I hb.ne
  let T := (f '' Icc 0 a) ∪ (f '' Icc b 1)
  have hlB := isPLBall_one_of_isArcBetween_of_isPolygonal hlA hl
  have hrB := isPLBall_one_of_isArcBetween_of_isPolygonal hrA hr
  have hT : IsPolyhedron T := hlB.isPolyhedron.union hrB.isPolyhedron
  have hTI : interior T = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hlB.isPolyhedron.isClosed
      (hrB.interior_eq_empty_of_lt_finrank (by simp))]
    exact hlB.interior_eq_empty_of_lt_finrank (by simp)
  have hTA : T ⊆ f '' unitInterval := union_subset
    (image_mono (Icc_subset_Icc_right haI.2)) (image_mono (Icc_subset_Icc_left hbI.1))
  have hcover : f '' unitInterval ⊆ T ∪ (f '' Icc a b) := by
    rintro x ⟨t, ht, rfl⟩
    by_cases hta : t ≤ a
    · exact Or.inl (Or.inl ⟨t, ⟨ht.1, hta⟩, rfl⟩)
    by_cases hbt : b ≤ t
    · exact Or.inl (Or.inr ⟨t, ⟨hbt, ht.2⟩, rfl⟩)
    exact Or.inr ⟨t, ⟨(lt_of_not_ge hta).le, (lt_of_not_ge hbt).le⟩, rfl⟩
  have hCZ : f '' Icc a b ⊆ ({f 0, f 1} : Set Plane)ᶜ := by
    rintro x ⟨t, ht, rfl⟩ (h0 | h1)
    · have heq := hi (hCI ht) zero_mem_I h0
      linarith [ht.1]
    · have heq := hi (hCI ht) one_mem_I h1
      linarith [ht.2]
  have hZclosed : IsClosed ({f 0, f 1} : Set Plane) := ((finite_singleton (f 1)).insert (f
      0)).isClosed
  obtain ⟨V, hV, hCV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU
  obtain ⟨D, hD, hCD, hDV⟩ := exists_isPLBall_neighborhood_of_isArc hCA.isArc
    ((hV.sdiff hZclosed).mem_nhdsSet.mpr (subset_inter hCV hCZ))
  obtain ⟨D', hD', hCD', hD'V, hD'Z, hfinite⟩ :=
    hD.exists_isPLBall_finite_frontier_inter hCA.isArc.isClosed hCD hZclosed
      (disjoint_left.mpr fun x hx => (hDV hx).2) hT hTI hV
      (hDV.trans inter_subset_left)
  have hfin : ((f '' unitInterval) ∩ frontier D').Finite := hfinite.subset fun x hx =>
    ⟨hx.2, (hcover hx.1).resolve_right fun h => hx.2.2 (hCD' h)⟩
  have hout : IsPolyhedron ((f '' unitInterval) \ interior D') := by
    have heq : (f '' unitInterval) \ interior D' = T \ interior D' :=
      Subset.antisymm (fun _ hx => ⟨(hcover hx.1).resolve_right fun h => hx.2 (hCD' h), hx.2⟩)
        (fun _ hx => ⟨hTA hx.1, hx.2⟩)
    rw [heq]
    exact hT.sdiff_interior_of_isPLBall hD'
  obtain ⟨e, he, hfix, hdist⟩ := exists_homeomorph_polygonal_arc_of_finite_frontier_inter
    ⟨f, hf, hi, rfl, rfl, rfl⟩ hD'
    (fun hx => disjoint_left.mp hD'Z (interior_subset hx) (Or.inl rfl))
    (fun hx => disjoint_left.mp hD'Z (interior_subset hx) (Or.inr rfl)) hfin hout
  exact ⟨D', hD', hCD', hD'V.trans hVU, hD'Z, e, he, hfix, hdist⟩
end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcFamilyStraightening.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies PiecewiseLinear

private theorem exists_homeomorph_polygonal_images_of_disjoint_supports
    {ι : Type*} (g : ι → Plane ≃ₜ Plane) (A D : ι → Set Plane)
    (hpoly : ∀ i, IsPolygonal (g i '' A i))
    (hfix : ∀ i, EqOn (g i) id (interior (D i))ᶜ)
    (hdist : ∀ i x, dist (g i x) x ≤ Metric.diam (D i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (havoid : ∀ i j, i ≠ j → Disjoint (D i) (A j))
    (hbounded : ∀ i, Bornology.IsBounded (D i))
    (hcontract : Filter.Tendsto (fun i => Metric.diam (D i)) Filter.cofinite (𝓝 0)) :
    ∃ e : Plane ≃ₜ Plane, (∀ i, IsPolygonal (e '' A i)) ∧
      EqOn e id (⋃ i, interior (D i))ᶜ ∧
      ∀ i x, x ∈ D i → dist (e x) x ≤ Metric.diam (D i) := by
  have hgfix (i : ι) : EqOn (g i) id (D i)ᶜ :=
    (hfix i).mono (compl_subset_compl.mpr interior_subset)
  obtain ⟨e, he, hefix⟩ := Homeomorph.exists_gluing_of_pairwise_disjoint_of_tendsto_diam
    g D hgfix hdis hbounded hcontract
  have heA (i : ι) : EqOn e (g i) (A i) := by
    intro x hx
    by_cases hxD : x ∈ D i
    · exact he i hxD
    have hxall : x ∉ ⋃ j, D j := by
      intro hxall
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxall
      by_cases hji : j = i
      · exact hxD (hji ▸ hj)
      exact disjoint_left.mp (havoid j i hji) hj hx
    rw [hefix hxall, hgfix i hxD]
  refine ⟨e, fun i => (heA i).image_eq ▸ hpoly i, ?_, ?_⟩
  · intro x hx
    by_cases hxD : x ∈ ⋃ i, D i
    · obtain ⟨i, hiD⟩ := mem_iUnion.mp hxD
      rw [he i hiD]
      exact hfix i (fun h => hx (mem_iUnion.mpr ⟨i, h⟩))
    · exact hefix hxD
  · intro i x hx
    rw [he i hx]
    exact hdist i x

theorem exists_homeomorph_polygonal_arc_family_of_disjoint_neighborhoods
    {ι : Type*} {f : ι → ℝ → Plane}
    (hf : ∀ i, ContinuousOn (f i) unitInterval) (hi : ∀ i, InjOn (f i) unitInterval)
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 1)
    (hl : ∀ i, IsPolygonal (f i '' Icc 0 (a i)))
    (hr : ∀ i, IsPolygonal (f i '' Icc (b i) 1))
    {U : ι → Set Plane} (hU : ∀ i, U i ∈ 𝓝ˢ (f i '' Icc (a i) (b i)))
    (hdis : Pairwise fun i j => Disjoint (U i) (U j))
    (havoid : ∀ i j, i ≠ j → Disjoint (U i) (f j '' unitInterval))
    (hbounded : ∀ i, Bornology.IsBounded (U i))
    (hcontract : Filter.Tendsto (fun i => Metric.diam (U i)) Filter.cofinite (𝓝 0)) :
    ∃ (D : ι → Set Plane) (e : Plane ≃ₜ Plane),
      (∀ i, IsPLBall 2 (D i) ∧ f i '' Icc (a i) (b i) ⊆ interior (D i) ∧
        D i ⊆ U i ∧ Disjoint (D i) {f i 0, f i 1}) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      Filter.Tendsto (fun i => Metric.diam (D i)) Filter.cofinite (𝓝 0) ∧
      (∀ i, IsPolygonal (e '' (f i '' unitInterval))) ∧
      EqOn e id (⋃ i, interior (D i))ᶜ ∧
      ∀ i x, x ∈ D i → dist (e x) x ≤ Metric.diam (D i) := by
  choose D hD hCD hDU hDends g hg hfix hdist using fun i =>
    exists_homeomorph_polygonal_arc_of_polygonal_ends (hf i) (hi i)
      (ha i) (hab i) (hb i) (hl i) (hr i) (hU i)
  have hDdis : Pairwise fun i j => Disjoint (D i) (D j) :=
    fun i j hij => (hdis hij).mono (hDU i) (hDU j)
  have hDavoid (i j : ι) (hij : i ≠ j) : Disjoint (D i) (f j '' unitInterval) :=
    (havoid i j hij).mono_left (hDU i)
  have hDcontract : Filter.Tendsto (fun i => Metric.diam (D i)) Filter.cofinite (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcontract
      (fun _ => Metric.diam_nonneg) (fun i => Metric.diam_mono (hDU i) (hbounded i))
  obtain ⟨e, hepoly, hefix, hesmall⟩ := exists_homeomorph_polygonal_images_of_disjoint_supports
    g (fun i => f i '' unitInterval) D hg hfix hdist hDdis hDavoid
      (fun i => (hD i).isPolyhedron.isCompact.isBounded) hDcontract
  exact ⟨D, e, fun i => ⟨hD i, hCD i, hDU i, hDends i⟩, hDdis, hDcontract, hepoly, hefix, hesmall⟩

open Classical in
theorem exists_homeomorph_polygonal_arc_family_of_polygonal_ends
    {ι : Type*} [Finite ι] {f : ι → ℝ → Plane}
    (hf : ∀ i, ContinuousOn (f i) unitInterval) (hi : ∀ i, InjOn (f i) unitInterval)
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 1)
    (hl : ∀ i, IsPolygonal (f i '' Icc 0 (a i)))
    (hr : ∀ i, IsPolygonal (f i '' Icc (b i) 1))
    (hmeet : ∀ i j, i ≠ j → (f i '' unitInterval) ∩ (f j '' unitInterval) ⊆ {f i 0, f i 1})
    {U : ι → Set Plane} (hU : ∀ i, U i ∈ 𝓝ˢ (f i '' Icc (a i) (b i))) :
    ∃ (D : ι → Set Plane) (e : Plane ≃ₜ Plane),
      (∀ i, IsPLBall 2 (D i) ∧ f i '' Icc (a i) (b i) ⊆ interior (D i) ∧
        D i ⊆ U i ∧ Disjoint (D i) {f i 0, f i 1}) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (f j '' unitInterval)) ∧
      (∀ i, IsPolygonal (e '' (f i '' unitInterval))) ∧
      EqOn e id (⋃ i, interior (D i))ᶜ ∧
      ∀ i x, x ∈ D i → dist (e x) x ≤ Metric.diam (D i) := by
  let A (i : ι) := f i '' unitInterval
  let C (i : ι) := f i '' Icc (a i) (b i)
  have hCA (i : ι) : C i ⊆ A i := image_mono (Icc_subset_Icc (ha i).le (hb i).le)
  have hA (i : ι) : IsArc (A i) := ⟨f i, hf i, hi i, rfl⟩
  have hC (i : ι) : IsCompact (C i) := isCompact_Icc.image_of_continuousOn
    ((hf i).mono (Icc_subset_Icc (ha i).le (hb i).le))
  have hCends (i : ι) : Disjoint (C i) ({f i 0, f i 1} : Set Plane) := by
    refine disjoint_left.mpr ?_
    rintro x ⟨t, ht, rfl⟩ (h0 | h1)
    · have heq := hi i ⟨(ha i).le.trans ht.1, ht.2.trans (hb i).le⟩ zero_mem_I h0
      linarith [ht.1, ha i]
    · have heq := hi i ⟨(ha i).le.trans ht.1, ht.2.trans (hb i).le⟩ one_mem_I h1
      linarith [ht.2, hb i]
  have hCA_dis (i j : ι) (hij : i ≠ j) : Disjoint (C i) (A j) := disjoint_left.mpr fun x hx hy =>
    disjoint_left.mp (hCends i) hx (hmeet i j hij ⟨hCA i hx, hy⟩)
  have hfilters : Pairwise fun i j => Disjoint (𝓝ˢ (C i)) (𝓝ˢ (C j)) := by
    intro i j hij
    exact separatedNhds_iff_disjoint.mp (SeparatedNhds.of_isCompact_isCompact_isClosed
      (hC i) (hC j) (hC j).isClosed ((hCA_dis i j hij).mono_right (hCA j)))
  obtain ⟨V, hV, hVdis⟩ := hfilters.exists_mem_filter_of_disjoint
  let K (i : ι) := ⋃ j : {j // j ≠ i}, A j.1
  have hK (i : ι) : IsClosed (K i) := isClosed_iUnion_of_finite fun j => (hA j.1).isClosed
  have hCK (i : ι) : C i ⊆ (K i)ᶜ := by
    intro x hx hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact disjoint_left.mp (hCA_dis i j.1 j.2.symm) hx hj
  have hN (i : ι) : U i ∩ V i ∩ (K i)ᶜ ∈ 𝓝ˢ (C i) :=
    Filter.inter_mem (Filter.inter_mem (hU i) (hV i))
      ((hK i).isOpen_compl.mem_nhdsSet.mpr (hCK i))
  choose D hD hCD hDN hDends g hg hfix hdist using fun i =>
    exists_homeomorph_polygonal_arc_of_polygonal_ends (hf i) (hi i)
      (ha i) (hab i) (hb i) (hl i) (hr i) (hN i)
  have hDU (i : ι) : D i ⊆ U i := fun _ hx => (hDN i hx).1.1
  have hDV (i : ι) : D i ⊆ V i := fun _ hx => (hDN i hx).1.2
  have hdis : Pairwise fun i j => Disjoint (D i) (D j) :=
    fun i j hij => (hVdis hij).mono (hDV i) (hDV j)
  have havoid (i j : ι) (hij : i ≠ j) : Disjoint (D i) (A j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (hDN i hx).2 (mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hy⟩)
  obtain ⟨e, hepoly, hefix, hesmall⟩ := exists_homeomorph_polygonal_images_of_disjoint_supports
    g A D hg hfix hdist hdis havoid (fun i => (hD i).isPolyhedron.isCompact.isBounded)
      (by simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot])
  exact ⟨D, e, fun i => ⟨hD i, hCD i, hDU i, hDends i⟩, hdis, havoid, hepoly, hefix, hesmall⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcFamilyStraightening.lean ======
