-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BoundaryLinkGerm.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryLinkDirections.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryFacetDirections.lean, DifferentialGeometry/Topology/PiecewiseLinear/LinkUnionSection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.RetainedDiskLink

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryLinkGerm.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem mem_faces_of_mem_openSimplex_mem_space_of_faces_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hxs : x ∈ openSimplex s)
    (hxL : x ∈ L.space) : s ∈ L.faces := by
  classical
  obtain ⟨t, ht, hxt⟩ := L.mem_space_iff.mp hxL
  exact L.down_closed ht
    (face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hLK ht) hxs hxt)
    (K.nonempty_of_mem_faces hs)

theorem map_le_of_mem_geometricLink_space_of_eventually
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [dE : DecidableEq E]
    (M : Geometry.SimplicialComplex ℝ E) (ℓ : E →L[ℝ] ℝ) {q v : E}
    (hlocal : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hv : v ∈ (SimplicialComplex.geometricLink M {q}).space) : ℓ v ≤ ℓ q := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let r : ℝ → E := fun t => q + t • (v - q)
  have hr : Filter.Tendsto r (𝓝 0) (𝓝 q) := by
    have hc : Continuous r := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [r, zero_smul, add_zero] using hc.tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] 0, r t ∈ M.space → ℓ (r t) ≤ ℓ q :=
    (hr.mono_left nhdsWithin_le_nhds).eventually hlocal
  obtain ⟨t, ht, ht01⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have htM : r t ∈ M.space := by
    exact mem_convexHull_insert_of_mem_geometricLink_space M hv ht01.1.le ht01.2.le
  have hle := ht htM
  have hmap : ℓ (r t) = ℓ q + t * (ℓ v - ℓ q) := by
    simp only [r, map_add, map_smul, map_sub, smul_eq_mul]
  rw [hmap] at hle
  nlinarith

theorem geometricLink_boundaryComplex_space_eq_pair_of_isPLBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLBall 2 M.space) {q a b : E}
    (hqB : {q} ∈ (boundaryComplex 2 M).faces)
    (ha : {a} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hb : {b} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hab : a ≠ b) :
    (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space = {a, b} := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hman : IsCombinatorialManifoldWithBoundary 2 M :=
    hM.isCombinatorialManifoldWithBoundary
  have hlinkBall : IsPLBall 1 (SimplicialComplex.geometricLink M {q}).space := by
    have h := ((hman.mem_boundaryComplex_faces_iff M).mp hqB).2.2
    simpa only [Finset.card_singleton, Nat.reduceSub] using h
  have hsphere : IsPLSphere 0
      (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space := by
    rw [geometricLink_boundaryComplex (n := 1) M q]
    exact isPLSphere_boundaryComplex_space_of_isPLBall
      (SimplicialComplex.geometricLink M {q}) hlinkBall
  obtain ⟨c, d, hcd, hspace⟩ := isPLSphere_zero_iff.mp hsphere
  have haS : a ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space :=
    (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).convexHull_subset_space
      ha (subset_convexHull ℝ _ (by simp))
  have hbS : b ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space :=
    (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).convexHull_subset_space
      hb (subset_convexHull ℝ _ (by simp))
  have hsub : ({a, b} : Set E) ⊆
      (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space := by
    intro x hx
    rcases hx with hx | hx
    · exact hx ▸ haS
    · exact hx ▸ hbS
  have hcard :
      (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space.encard = 2 := by
    rw [hspace, encard_pair hcd]
  exact (((Set.finite_singleton b).insert a).eq_of_subset_of_encard_le hsub (by
    rw [hcard, encard_pair hab])).symm

theorem mem_geometricLink_boundaryComplex_of_height_eq_of_eventually
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [dE : DecidableEq E]
    (M : Geometry.SimplicialComplex ℝ E) (ℓ : E →L[ℝ] ℝ) {q v : E}
    (hlocal : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q)
    (hv : v ∈ (SimplicialComplex.geometricLink M {q}).vertices)
    (hvq : ℓ v = ℓ q) :
    {v} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  obtain ⟨hne, hqv, hface⟩ :=
    (SimplicialComplex.mem_geometricLink_singleton M q {v}).mp hv
  let r : ℝ → E := fun t => q + t • (v - q)
  have hr : Filter.Tendsto r (𝓝 0) (𝓝 q) := by
    have hc : Continuous r := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [r, zero_smul, add_zero] using hc.tendsto 0
  have hev : ∀ᶠ t in 𝓝[>] 0,
      r t ∈ (boundaryComplex 2 M).space ↔ r t ∈ M.space ∧ ℓ (r t) = ℓ q :=
    (hr.mono_left nhdsWithin_le_nhds).eventually hlocal
  obtain ⟨t, ht, ht01⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hqne : q ≠ v := by simpa only [Finset.mem_singleton] using hqv
  have herase : (insert q ({v} : Finset E)).erase v = {q} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxv, hxq | hxv'⟩
      · exact hxq
      · exact (hxv hxv').elim
    · intro hxq
      exact ⟨fun hxv => hqne (hxq.symm.trans hxv), Or.inl hxq⟩
  have hqopen : q ∈ openSimplex ((insert q ({v} : Finset E)).erase v) := by
    rw [herase]
    exact mem_openSimplex_singleton q
  have hropen : r t ∈ openSimplex (insert q {v}) := by
    apply openSegment_subset_openSimplex_of_mem_openSimplex_erase
      (M.indep hface) (by simp) hqopen
    simpa only [r, AffineMap.lineMap_apply_module', add_comm] using
      lineMap_mem_openSegment ℝ q v ht01
  have hrM : r t ∈ M.space :=
    M.convexHull_subset_space hface (openSimplex_subset_convexHull _ hropen)
  have hrlevel : ℓ (r t) = ℓ q := by
    simp only [r, map_add, map_smul, map_sub, hvq, sub_self, smul_eq_mul, mul_zero,
      add_zero]
  have hrB : r t ∈ (boundaryComplex 2 M).space := ht.mpr ⟨hrM, hrlevel⟩
  have hBface : insert q {v} ∈ (boundaryComplex 2 M).faces :=
    mem_faces_of_mem_openSimplex_mem_space_of_faces_subset M (boundaryComplex 2 M)
      (boundaryComplex_faces_subset 2 M) hface hropen hrB
  exact (SimplicialComplex.mem_geometricLink_singleton (boundaryComplex 2 M) q {v}).mpr
    ⟨hne, hqv, hBface⟩

theorem geometricLink_vertices_lt_of_halfSpace_boundary_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLBall 2 M.space) (ℓ : E →L[ℝ] ℝ) {q a b : E}
    (hqB : {q} ∈ (boundaryComplex 2 M).faces)
    (ha : {a} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hb : {b} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hab : a ≠ b)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ v ∈ (SimplicialComplex.geometricLink M {q}).vertices,
      v ≠ a → v ≠ b → ℓ v < ℓ q := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hpair := geometricLink_boundaryComplex_space_eq_pair_of_isPLBall
    M hM hqB ha hb hab
  intro v hv hva hvb
  have hvspace : v ∈ (SimplicialComplex.geometricLink M {q}).space :=
    (SimplicialComplex.geometricLink M {q}).convexHull_subset_space hv
      (subset_convexHull ℝ _ (by simp))
  have hle := map_le_of_mem_geometricLink_space_of_eventually M ℓ hhalf hvspace
  apply lt_of_le_of_ne hle
  intro heq
  have hvB := mem_geometricLink_boundaryComplex_of_height_eq_of_eventually
    M ℓ hboundary hv heq
  have hvBspace : v ∈
      (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).space :=
    (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).convexHull_subset_space
      hvB (subset_convexHull ℝ _ (by simp))
  rw [hpair] at hvBspace
  rcases hvBspace with h | h
  · exact hva h
  · exact hvb h

theorem eventually_geometricLink_section_subsingleton_of_halfSpace_boundary_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLBall 2 M.space) (ℓ : E →L[ℝ] ℝ) {q a b : E}
    (hqB : {q} ∈ (boundaryComplex 2 M).faces)
    (ha : {a} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hb : {b} ∈ (SimplicialComplex.geometricLink (boundaryComplex 2 M) {q}).faces)
    (hab : a ≠ b) (hq : q ∈ openSegment ℝ a b)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q (SimplicialComplex.geometricLink M {q}).vertices) →
        ((SimplicialComplex.geometricLink M {q}).space ∩
          {x | f x = f q}).Subsingleton := by
  apply eventually_geometricLink_section_subsingleton_of_boundary_segment
    M hM ℓ hqB ha hb hab hq
  exact geometricLink_vertices_lt_of_halfSpace_boundary_germ
    M hM ℓ hqB ha hb hab hhalf hboundary

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryLinkGerm.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryLinkDirections.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_geometricLink_pair_openSegment_of_eventually_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifold 1 G) {q d : E} (hq : {q} ∈ G.faces) (hd : d ≠ 0)
    (hlocal : ∀ᶠ x in 𝓝 q,
      x ∈ G.space ↔ x - q ∈ Submodule.span ℝ ({d} : Set E)) :
    ∃ a b : E, a ≠ b ∧
      {a} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      {b} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      q ∈ openSegment ℝ a b := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let P := Submodule.span ℝ ({d} : Set E)
  have hdP : d ∈ P := Submodule.subset_span (by simp)
  have hray (e : E) (he : e ∈ P) :
      ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • e ∈ G.space := by
    have hc : Continuous (fun t : ℝ => q + t • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ => q + t • e) (𝓝 0) (𝓝 q) := by
      simpa only [zero_smul, add_zero] using hc.tendsto 0
    filter_upwards [htend.eventually hlocal] with t ht
    intro _
    apply ht.mpr
    simpa only [add_sub_cancel_left] using P.smul_mem t he
  obtain ⟨c, hc, haL⟩ :=
    exists_ray_mem_geometricLink_space_of_eventually G hq hd (hray d hdP)
  obtain ⟨e, he, hbL⟩ := exists_ray_mem_geometricLink_space_of_eventually G hq
    (neg_ne_zero.mpr hd) (hray (-d) (P.neg_mem hdP))
  let a := q + c • d
  let b := q + e • (-d)
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro s hs
    simpa only [Nat.reduceAdd] using hG.card_le G hs
  have haN : a ≠ q ∧ {q, a} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at haL
    exact haL
  have hbN : b ≠ q ∧ {q, b} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at hbL
    exact hbL
  have haF : {a} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {a}).mpr
    exact ⟨Finset.singleton_nonempty a, by simpa using haN.1.symm, haN.2⟩
  have hbF : {b} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {b}).mpr
    exact ⟨Finset.singleton_nonempty b, by simpa using hbN.1.symm, hbN.2⟩
  have hab : a ≠ b := by
    intro hab'
    have hvec : c • d = e • (-d) := by
      change q + c • d = q + e • (-d) at hab'
      exact add_left_cancel hab'
    have hzero : (c + e) • d = 0 := by
      rw [add_smul, hvec, smul_neg, neg_add_cancel]
    exact (ne_of_gt (add_pos hc he)) ((smul_eq_zero.mp hzero).resolve_right hd)
  let t := c / (c + e)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos hc (add_pos hc he)
    · rw [div_lt_one (add_pos hc he)]
      linarith
  have hcoeff : c - t * (e + c) = 0 := by
    dsimp only [t]
    rw [add_comm e c, div_mul_cancel₀ c (ne_of_gt (add_pos hc he)), sub_self]
  have hline : AffineMap.lineMap a b t = q := by
    rw [AffineMap.lineMap_apply_module']
    calc
      t • (b - a) + a = q + (c - t * (e + c)) • d := by
        dsimp only [a, b]
        module
      _ = q := by rw [hcoeff, zero_smul, add_zero]
  refine ⟨a, b, hab, haF, hbF, ?_⟩
  rw [← hline]
  exact lineMap_mem_openSegment ℝ a b ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryLinkDirections.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryFacetDirections.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_geometricLink_pair_openSegment_of_opposite_rays
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifold 1 G) {q d : E} (hq : {q} ∈ G.faces) (hd : d ≠ 0)
    (hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • d ∈ G.space)
    (hneg : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • (-d) ∈ G.space) :
    ∃ a b : E, a ≠ b ∧
      {a} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      {b} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      q ∈ openSegment ℝ a b := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  obtain ⟨c, hc, haL⟩ :=
    exists_ray_mem_geometricLink_space_of_eventually G hq hd hpos
  obtain ⟨e, he, hbL⟩ := exists_ray_mem_geometricLink_space_of_eventually G hq
    (neg_ne_zero.mpr hd) hneg
  let a := q + c • d
  let b := q + e • (-d)
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro s hs
    simpa only [Nat.reduceAdd] using hG.card_le G hs
  have haN : a ≠ q ∧ {q, a} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at haL
    exact haL
  have hbN : b ≠ q ∧ {q, b} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at hbL
    exact hbL
  have haF : {a} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {a}).mpr
    exact ⟨Finset.singleton_nonempty a, by simpa using haN.1.symm, haN.2⟩
  have hbF : {b} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {b}).mpr
    exact ⟨Finset.singleton_nonempty b, by simpa using hbN.1.symm, hbN.2⟩
  have hab : a ≠ b := by
    intro hab'
    have hvec : c • d = e • (-d) := by
      change q + c • d = q + e • (-d) at hab'
      exact add_left_cancel hab'
    have hzero : (c + e) • d = 0 := by
      rw [add_smul, hvec, smul_neg, neg_add_cancel]
    exact (ne_of_gt (add_pos hc he)) ((smul_eq_zero.mp hzero).resolve_right hd)
  let t := c / (c + e)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos hc (add_pos hc he)
    · rw [div_lt_one (add_pos hc he)]
      linarith
  have hcoeff : c - t * (e + c) = 0 := by
    dsimp only [t]
    rw [add_comm e c, div_mul_cancel₀ c (ne_of_gt (add_pos hc he)), sub_self]
  have hline : AffineMap.lineMap a b t = q := by
    rw [AffineMap.lineMap_apply_module']
    calc
      t • (b - a) + a = q + (c - t * (e + c)) • d := by
        dsimp only [a, b]
        module
      _ = q := by rw [hcoeff, zero_smul, add_zero]
  refine ⟨a, b, hab, haF, hbF, ?_⟩
  rw [← hline]
  exact lineMap_mem_openSegment ℝ a b ht

theorem exists_geometricLink_pair_openSegment_of_openSimplex_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifold 1 G) {q : E} (hq : {q} ∈ G.faces)
    {s : Finset E} (hscard : s.card = 2) (hqs : q ∈ openSimplex s)
    (hsG : convexHull ℝ (s : Set E) ⊆ G.space) :
    ∃ a b : E, a ≠ b ∧
      {a} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      {b} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      q ∈ openSegment ℝ a b := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hscard
  let d := u - v
  have hd : d ≠ 0 := sub_ne_zero.mpr huv
  have hdspan : d ∈ vectorSpan ℝ (({u, v} : Finset E) : Set E) := by
    exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • d ∈ G.space := by
    filter_upwards [eventually_mem_openSimplex_of_mem_vectorSpan hqs hdspan] with t ht
    intro _
    exact hsG (openSimplex_subset_convexHull _ ht)
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • (-d) ∈ G.space := by
    filter_upwards [eventually_mem_openSimplex_of_mem_vectorSpan hqs
      (Submodule.neg_mem _ hdspan)] with t ht
    intro _
    exact hsG (openSimplex_subset_convexHull _ ht)
  exact exists_geometricLink_pair_openSegment_of_opposite_rays G hG hq hd hpos hneg

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryFacetDirections.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LinkUnionSection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem geometricLink_space_subset_union_of_faces_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (R M N : Geometry.SimplicialComplex ℝ E) {q : E}
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces) :
    (SimplicialComplex.geometricLink R {q}).space ⊆
      (SimplicialComplex.geometricLink M {q}).space ∪
        (SimplicialComplex.geometricLink N {q}).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ :=
    (SimplicialComplex.geometricLink R {q}).mem_space_iff.mp hx
  obtain ⟨hsne, hqs, hqsu⟩ :=
    (mem_geometricLink_faces_iff R).mp hs
  rcases hcover (insert q s) hqsu with hM | hN
  · exact Or.inl ((SimplicialComplex.geometricLink M {q}).convexHull_subset_space
      ((mem_geometricLink_faces_iff M).mpr ⟨hsne, hqs, hM⟩) hxs)
  · exact Or.inr ((SimplicialComplex.geometricLink N {q}).convexHull_subset_space
      ((mem_geometricLink_faces_iff N).mpr ⟨hsne, hqs, hN⟩) hxs)

theorem geometricLink_section_encard_le_two_of_faces_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (R M N : Geometry.SimplicialComplex ℝ E) {q : E}
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (f : E → ℝ)
    (hM : ((SimplicialComplex.geometricLink M {q}).space ∩
      {x | f x = f q}).Subsingleton)
    (hN : ((SimplicialComplex.geometricLink N {q}).space ∩
      {x | f x = f q}).Subsingleton) :
    ((SimplicialComplex.geometricLink R {q}).space ∩
      {x | f x = f q}).encard ≤ 2 := by
  let A := (SimplicialComplex.geometricLink M {q}).space ∩ {x | f x = f q}
  let B := (SimplicialComplex.geometricLink N {q}).space ∩ {x | f x = f q}
  have hsub : (SimplicialComplex.geometricLink R {q}).space ∩
      {x | f x = f q} ⊆ A ∪ B := by
    rintro x ⟨hx, hfx⟩
    rcases geometricLink_space_subset_union_of_faces_cover R M N hcover hx with hxM | hxN
    · exact Or.inl ⟨hxM, hfx⟩
    · exact Or.inr ⟨hxN, hfx⟩
  calc
    ((SimplicialComplex.geometricLink R {q}).space ∩
        {x | f x = f q}).encard ≤ (A ∪ B).encard := encard_mono hsub
    _ ≤ A.encard + B.encard := encard_union_le A B
    _ ≤ 1 + 1 := add_le_add
      (encard_le_one_iff_subsingleton.mpr hM)
      (encard_le_one_iff_subsingleton.mpr hN)
    _ = 2 := by norm_num

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LinkUnionSection.lean ======
