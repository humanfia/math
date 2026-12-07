-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/VertexIsolation.lean, DifferentialGeometry/Topology/PiecewiseLinear/StarPair.lean, DifferentialGeometry/Topology/PiecewiseLinear/LinkSection.lean, DifferentialGeometry/Topology/PiecewiseLinear/LinkPair.lean, DifferentialGeometry/Topology/PiecewiseLinear/VertexCrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/VertexCrossingLevel.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleHeightSection.lean, DifferentialGeometry/Topology/PiecewiseLinear/VertexSectionRegularity.lean, DifferentialGeometry/Topology/PiecewiseLinear/LinkHeightSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/VertexSectionSubdivision.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.HeightIndex
import Submission.DG.Topology.PiecewiseLinear.LinkSubspace
import Submission.DG.Topology.PiecewiseLinear.ConeExtension
import Submission.DG.Topology.PiecewiseLinear.ConeIntersection
import Submission.DG.Topology.PiecewiseLinear.ConeBoundary
import Submission.DG.Topology.PiecewiseLinear.HeightFiber
import Submission.DG.Topology.PiecewiseLinear.SimplexAvoiding
import Submission.DG.Topology.PiecewiseLinear.Subcomplex
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundaryImage
import Submission.DG.Topology.PiecewiseLinear.CirclePair
import Submission.DG.Topology.PiecewiseLinear.CrossingNeighborhood
import Submission.DG.Topology.PiecewiseLinear.HeightSubdivision
import Submission.DG.Topology.PiecewiseLinear.BallSphereLink
import Submission.DG.Topology.PiecewiseLinear.TransverseHeight
import Submission.DG.Topology.PiecewiseLinear.HeightChange
import Submission.DG.Topology.PiecewiseLinear.StarComplex
import Submission.DG.Topology.PiecewiseLinear.CircleArcs
import Submission.DG.Topology.PiecewiseLinear.CircleIntersection
import Submission.DG.Topology.PiecewiseLinear.SingularGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.LinkSubdivision

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/VertexIsolation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem singleton_mem_nhdsWithin_fiber_of_geometricLink_section_eq_empty
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hzero : (SimplicialComplex.geometricLink K {p}).space ∩
      {x | ℓ x = ℓ p} = ∅) :
    {p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p := by
  have hstar : ∀ᶠ x in 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p,
      x ∈ closedStar K p ↔ x ∈ K.space :=
    (eventually_mem_closedStar_iff K p).filter_mono nhdsWithin_le_nhds
  filter_upwards [hstar, self_mem_nhdsWithin]
    with x hxstar hx
  have hxclosed : x ∈ closedStar K p := hxstar.mpr hx.1
  rw [closedStar_eq_coneComplex_space K hp] at hxclosed
  rcases (mem_coneComplex_space_iff _).mp hxclosed with hxp | ⟨z, hz, s, hs, hs1, hzx⟩
  · exact hxp ▸ mem_singleton p
  · have hzlevel : ℓ z = ℓ p := by
      have hlevel := hx.2
      change ℓ x = ℓ p at hlevel
      rw [hzx, map_add, map_smul, map_sub, smul_eq_mul] at hlevel
      have hmul : s * (ℓ z - ℓ p) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs.ne')
    have hzmem : z ∈ (SimplicialComplex.geometricLink K {p}).space ∩
        {y | ℓ y = ℓ p} := ⟨hz, hzlevel⟩
    rw [hzero] at hzmem
    exact hzmem.elim

theorem notMem_heightSingularPoints_of_geometricLink_section_eq_empty
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hzero : (SimplicialComplex.geometricLink K {p}).space ∩
      {x | ℓ x = ℓ p} = ∅) :
    p ∉ heightSingularPoints K.space ℓ :=
  notMem_heightSingularPoints_of_isolated
    (singleton_mem_nhdsWithin_fiber_of_geometricLink_section_eq_empty K hp ℓ hzero)

theorem notMem_heightSingularPoints_of_geometricLink_strictly_above
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (habove : ∀ x ∈ (SimplicialComplex.geometricLink K {p}).space, ℓ p < ℓ x) :
    p ∉ heightSingularPoints K.space ℓ := by
  apply notMem_heightSingularPoints_of_geometricLink_section_eq_empty K hp ℓ
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hx, hxeq⟩
  exact (habove x hx).ne' hxeq

theorem notMem_heightSingularPoints_of_geometricLink_strictly_below
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hbelow : ∀ x ∈ (SimplicialComplex.geometricLink K {p}).space, ℓ x < ℓ p) :
    p ∉ heightSingularPoints K.space ℓ := by
  apply notMem_heightSingularPoints_of_geometricLink_section_eq_empty K hp ℓ
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hx, hxeq⟩
  exact (hbelow x hx).ne hxeq

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/VertexIsolation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StarPair.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

theorem image_coneComplex_of_radial_eq
    {L M : Geometry.SimplicialComplex ℝ E} {L' M' : Geometry.SimplicialComplex ℝ F}
    {p : E} {q : F} (hp : IsConeBase p L) (hq : IsConeBase q L')
    (hM : M.faces ⊆ L.faces) (hM' : M'.faces ⊆ L'.faces)
    {f g : E → F} (hgp : g p = q)
    (hgrad : ∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      g (p + s • (z - p)) = q + s • (f z - q))
    (hf : f '' M.space = M'.space) :
    g '' (coneComplex (hp.of_faces_subset hM)).space =
      (coneComplex (hq.of_faces_subset hM')).space := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rcases (mem_coneComplex_space_iff _).mp hx with rfl | ⟨z, hz, s, hs, hs1, rfl⟩
    · rw [hgp]
      exact apex_mem_coneComplex_space _
    · rw [hgrad z (space_mono_of_faces_subset hM hz) s hs.le hs1]
      exact (mem_coneComplex_space_iff _).mpr
        (Or.inr ⟨f z, hf ▸ mem_image_of_mem f hz, s, hs, hs1, rfl⟩)
  · intro y hy
    rcases (mem_coneComplex_space_iff _).mp hy with rfl | ⟨w, hw, s, hs, hs1, rfl⟩
    · exact ⟨p, apex_mem_coneComplex_space _, hgp⟩
    · obtain ⟨z, hz, rfl⟩ := hf.symm ▸ hw
      exact ⟨p + s • (z - p),
        (mem_coneComplex_space_iff _).mpr (Or.inr ⟨z, hz, s, hs, hs1, rfl⟩),
        hgrad z (space_mono_of_faces_subset hM hz) s hs.le hs1⟩

private theorem linearMap_combo_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : V →ₗ[ℝ] ℝ) {v : V} (hv : a v = 0) (z : V) (s : ℝ) (hs : 0 < s) :
    a (v + s • (z - v)) = 0 ↔ a z = 0 := by
  simp only [map_add, map_smul, map_sub, hv, zero_add, sub_zero, smul_eq_mul,
    mul_eq_zero, hs.ne', false_or]
theorem image_coneComplex_inter_fiber_of_radial_eq
    {L : Geometry.SimplicialComplex ℝ E} {L' : Geometry.SimplicialComplex ℝ F}
    {p : E} {q : F} (hp : IsConeBase p L) (hq : IsConeBase q L')
    (ℓ : E →ₗ[ℝ] ℝ) (ℓ' : F →ₗ[ℝ] ℝ) (hpℓ : ℓ p = 0) (hqℓ : ℓ' q = 0)
    {f g : E → F} (hgp : g p = q)
    (hgrad : ∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      g (p + s • (z - p)) = q + s • (f z - q))
    (hf : f '' (L.space ∩ {x | ℓ x = 0}) = L'.space ∩ {x | ℓ' x = 0}) :
    g '' ((coneComplex hp).space ∩ {x | ℓ x = 0}) =
      (coneComplex hq).space ∩ {x | ℓ' x = 0} := by
  apply Subset.antisymm
  · rintro y ⟨x, ⟨hx, hxℓ⟩, rfl⟩
    rcases (mem_coneComplex_space_iff hp).mp hx with rfl | ⟨z, hz, s, hs, hs1, rfl⟩
    · rw [hgp]
      exact ⟨apex_mem_coneComplex_space hq, hqℓ⟩
    · have hzℓ := (linearMap_combo_eq_zero_iff ℓ hpℓ z s hs).mp hxℓ
      have hzf := hf.subset (mem_image_of_mem f ⟨hz, hzℓ⟩)
      rw [hgrad z hz s hs.le hs1]
      exact ⟨(mem_coneComplex_space_iff hq).mpr (Or.inr ⟨f z, hzf.1, s, hs, hs1, rfl⟩),
        (linearMap_combo_eq_zero_iff ℓ' hqℓ (f z) s hs).mpr hzf.2⟩
  · rintro y ⟨hy, hyℓ⟩
    rcases (mem_coneComplex_space_iff hq).mp hy with rfl | ⟨w, hw, s, hs, hs1, rfl⟩
    · exact ⟨p, ⟨apex_mem_coneComplex_space hp, hpℓ⟩, hgp⟩
    · have hwℓ := (linearMap_combo_eq_zero_iff ℓ' hqℓ w s hs).mp hyℓ
      obtain ⟨z, ⟨hz, hzℓ⟩, rfl⟩ := hf.symm.subset ⟨hw, hwℓ⟩
      exact ⟨p + s • (z - p),
        ⟨(mem_coneComplex_space_iff hp).mpr (Or.inr ⟨z, hz, s, hs, hs1, rfl⟩),
          (linearMap_combo_eq_zero_iff ℓ hpℓ z s hs).mpr hzℓ⟩, hgrad z hz s hs.le hs1⟩

private theorem geometricLink_faces_subset_of_faces_subset
    {K M : Geometry.SimplicialComplex ℝ E} (hM : M.faces ⊆ K.faces) (p : E) :
    (SimplicialComplex.geometricLink M {p}).faces ⊆ (SimplicialComplex.geometricLink K {p}).faces :=
        by
  intro s hs
  obtain ⟨hne, hp, hs⟩ := (SimplicialComplex.mem_geometricLink_singleton M p s).mp hs
  exact (SimplicialComplex.mem_geometricLink_singleton K p s).mpr ⟨hne, hp, hM hs⟩

theorem exists_isPLHomeomorphOn_closedStar_pair
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (K' : Geometry.SimplicialComplex ℝ F) [Finite K'.faces]
    (M : Geometry.SimplicialComplex ℝ E) (M' : Geometry.SimplicialComplex ℝ F)
    (hM : M.faces ⊆ K.faces) (hM' : M'.faces ⊆ K'.faces)
    {p : E} {q : F} (hp : {p} ∈ M.faces) (hq : {q} ∈ M'.faces)
    {f : E → F} (hf : IsPLHomeomorphOn f (SimplicialComplex.geometricLink K {p}).space
      (SimplicialComplex.geometricLink K' {q}).space)
    (hfM : f '' (SimplicialComplex.geometricLink M {p}).space =
      (SimplicialComplex.geometricLink M' {q}).space)
    (ℓ : E →ₗ[ℝ] ℝ) (ℓ' : F →ₗ[ℝ] ℝ) (hpℓ : ℓ p = 0) (hqℓ : ℓ' q = 0)
    (hfzero : f '' ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0}) =
      (SimplicialComplex.geometricLink K' {q}).space ∩ {x | ℓ' x = 0}) :
    ∃ g : E → F, IsPLHomeomorphOn g (closedStar K p) (closedStar K' q) ∧
      g p = q ∧ g '' closedStar M p = closedStar M' q ∧
      g '' (closedStar K p ∩ {x | ℓ x = 0}) = closedStar K' q ∩ {x | ℓ' x = 0} := by
  let hcone := isConeBase_geometricLink K (p := p)
  let hcone' := isConeBase_geometricLink K' (p := q)
  obtain ⟨g, hg, -, hgp, hgrad⟩ := exists_isPLHomeomorphOn_coneComplex hcone hcone' hf
  have hstar := image_coneComplex_of_radial_eq hcone hcone'
    (geometricLink_faces_subset_of_faces_subset hM p)
    (geometricLink_faces_subset_of_faces_subset hM' q) hgp hgrad hfM
  have hzero := image_coneComplex_inter_fiber_of_radial_eq hcone hcone' ℓ ℓ' hpℓ hqℓ hgp hgrad
      hfzero
  have hstarM : g '' closedStar M p = closedStar M' q := by
    rw [closedStar_eq_coneComplex_space M hp, closedStar_eq_coneComplex_space M' hq]
    exact hstar
  rw [← closedStar_eq_coneComplex_space K (hM hp),
    ← closedStar_eq_coneComplex_space K' (hM' hq)] at hg hzero
  exact ⟨g, hg, hgp, hstarM, hzero⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StarPair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LinkSection.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem restrict_space_affine_ge_of_halfSpace_faces (K : Geometry.SimplicialComplex ℝ E)
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | a x ≤ r} ∨
      convexHull ℝ (s : Set E) ⊆ {x | r ≤ a x}) :
    (restrict K {x | r ≤ a x}).space = K.space ∩ {x | r ≤ a x} := by
  apply Subset.antisymm
  · exact subset_inter (space_mono_of_faces_subset (restrict_faces_subset K _))
      (restrict_space_subset K _)
  · rintro x ⟨hxK, hxa⟩
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hxK
    have hxc : x ∈ convexHull ℝ (s : Set E) := openSimplex_subset_convexHull s hxs
    refine (restrict K _).convexHull_subset_space ⟨hs, ?_⟩ hxc
    rcases hside s hs with hle | hge
    · have heq : a x = r := le_antisymm (hle hxc) hxa
      have hverts := (affineMap_eq_iff_of_mem_openSimplex_of_le a hxs
        (fun v hv => hle (subset_convexHull ℝ _ hv))).mp heq
      exact convexHull_min (fun v hv => (hverts v hv).ge) ((convex_Ici r).affine_preimage a)
    · exact hge

theorem geometricLink_restrict_convex [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E)
    {Q : Set E} (hQ : Convex ℝ Q) {p : E} (hpQ : p ∈ Q) :
    SimplicialComplex.geometricLink (restrict K Q) {p} =
      restrict (SimplicialComplex.geometricLink K {p}) Q := by
  ext s
  rw [SimplicialComplex.mem_geometricLink_singleton, mem_restrict_faces_iff,
    mem_restrict_faces_iff, SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨hne, hp, hs, hsQ⟩
    exact ⟨⟨hne, hp, hs⟩,
      (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p s))).trans hsQ⟩
  · rintro ⟨⟨hne, hp, hs⟩, hsQ⟩
    refine ⟨hne, hp, hs, convexHull_min ?_ hQ⟩
    rintro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hpQ
    · exact hsQ (subset_convexHull ℝ _ hv)

theorem IsConeBase.mem_frontier_combo_iff [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 2) {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    {p : E} (hp : IsConeBase p L) (hL : IsPLBall (n + 1) L.space)
    {z : E} (hz : z ∈ L.space) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    p + s • (z - p) ∈ frontier (coneComplex hp).space ↔
      z ∈ (boundaryComplex (n + 1) L).space := by
  have hzp : z ≠ p := fun h => hp.notMem_space (h ▸ hz)
  have hxne : p + s • (z - p) ≠ p := by
    intro h
    have hz0 : s • (z - p) = 0 := by simpa only [add_eq_left] using h
    rcases smul_eq_zero.mp hz0 with h | h
    · exact hs.ne' h
    · exact hzp (sub_eq_zero.mp h)
  have hxL : p + s • (z - p) ∉ L.space := by
    intro hx
    have heq := hp.radial z hz _ hx s hs rfl
    have hvec : s • (z - p) = z - p := by
      calc
        s • (z - p) = (p + s • (z - p)) - p := by abel
        _ = z - p := congrArg (fun x => x - p) heq
    have hzero : (s - 1) • (z - p) = 0 := by rw [sub_smul, one_smul, hvec, sub_self]
    rcases smul_eq_zero.mp hzero with h | h
    · exact hs1.ne (sub_eq_zero.mp h)
    · exact hzp (sub_eq_zero.mp h)
  rw [frontier_coneComplex hn hp hL, mem_union, or_iff_right hxL]
  constructor
  · intro hx
    rcases (mem_coneComplex_space_iff _).mp hx with h | ⟨w, hw, t, ht, -, hwt⟩
    · exact (hxne h).elim
    · have hzw := hp.radial.eq_of_add_smul_eq hz (boundaryComplex_space_subset (n + 1) L hw)
        hs ht hwt
      exact hzw.symm ▸ hw
  · intro hzB
    exact (mem_coneComplex_space_iff _).mpr (Or.inr ⟨z, hzB, s, hs, hs1.le, rfl⟩)

theorem IsConeBase.boundaryComplex_space_of_halfSpace_germ
    [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ} (hn : Module.finrank ℝ E = n + 2)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] {p : E} (hp : IsConeBase p L)
    (hL : IsPLBall (n + 1) L.space) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hpℓ : ℓ p = 0)
    (hgerm : (coneComplex hp).space =ᶠ[𝓝 p] {x | 0 ≤ ℓ x}) :
    (boundaryComplex (n + 1) L).space = L.space ∩ {x | ℓ x = 0} := by
  have hsurj : Function.Surjective ℓ := ℓ.toLinearMap.surjective (by
    intro h
    apply hℓ
    ext x
    exact LinearMap.congr_fun h x)
  have hfront : frontier {x | 0 ≤ ℓ x} = {x | ℓ x = 0} := by
    change frontier (ℓ ⁻¹' Ici 0) = _
    rw [ℓ.frontier_preimage hsurj, frontier_Ici]
    rfl
  have hmem : ∀ z ∈ L.space,
      z ∈ (boundaryComplex (n + 1) L).space ↔ ℓ z = 0 := by
    intro z hz
    have htend : Filter.Tendsto (fun s : ℝ => p + s • (z - p)) (𝓝[>] 0) (𝓝 p) := by
      have hcont : Continuous (fun s : ℝ => p + s • (z - p)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul, add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hevent := (htend.eventually hgerm.eventuallyEq_nhds).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
    obtain ⟨s, hsEq, hs, hs1⟩ := hevent.exists
    have hxC : p + s • (z - p) ∈ (coneComplex hp).space :=
      (mem_coneComplex_space_iff hp).mpr (Or.inr ⟨z, hz, s, hs, hs1.le, rfl⟩)
    have hxH : p + s • (z - p) ∈ {x | 0 ≤ ℓ x} := (iff_of_eq hsEq.eq_of_nhds).mp hxC
    have hfrontiff : p + s • (z - p) ∈ frontier (coneComplex hp).space ↔
        p + s • (z - p) ∈ frontier {x | 0 ≤ ℓ x} := by
      rw [mem_frontier_iff_notMem_interior hxC, mem_frontier_iff_notMem_interior hxH,
        Filter.EventuallyEqSet.mem_interior_iff (Filter.eventuallyEqSet_iff.mpr
          (hsEq.mono fun _ h => iff_of_eq h))]
    rw [← hp.mem_frontier_combo_iff hn hL hz hs hs1, hfrontiff, hfront]
    change ℓ (p + s • (z - p)) = 0 ↔ ℓ z = 0
    simp only [map_add, map_smul, map_sub, hpℓ, zero_add, sub_zero, smul_eq_mul,
      mul_eq_zero, hs.ne', false_or]
  ext z
  exact ⟨fun hz => ⟨boundaryComplex_space_subset (n + 1) L hz,
      (hmem z (boundaryComplex_space_subset (n + 1) L hz)).mp hz⟩,
    fun hz => (hmem z hz.1).mpr hz.2⟩

theorem exists_isPLHomeomorphOn_geometricLink_halfSpace
    [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ} (hn : Module.finrank ℝ E = n + 2)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p : E} (hp : {p} ∈ K.faces)
    (hK : K.space ∈ 𝓝 p) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hpℓ : ℓ p = 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ ℓ x}) :
    ∃ f : (Fin (n + 2) → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))
        ((SimplicialComplex.geometricLink K {p}).space ∩ {x | 0 ≤ ℓ x}) ∧
      f '' stdSimplexBoundary (n + 1) =
        (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0} := by
  let H : Set E := {x | 0 ≤ ℓ x}
  let R := restrict K H
  let L := SimplicialComplex.geometricLink R {p}
  let _ : Finite R.faces := (restrict_faces_finite K H).to_subtype
  have hH : Convex ℝ H := (convex_Ici (0 : ℝ)).affine_preimage ℓ.toLinearMap.toAffineMap
  have hpH : p ∈ H := hpℓ.ge
  have hpR : {p} ∈ R.faces := ⟨hp, by simpa only [Finset.coe_singleton, convexHull_singleton,
    singleton_subset_iff] using hpH⟩
  have hRspace : R.space = K.space ∩ H :=
    restrict_space_affine_ge_of_halfSpace_faces K ℓ.toLinearMap.toAffineMap 0 hside
  have hRgerm : R.space =ᶠ[𝓝 p] H := by
    filter_upwards [hK] with x hx
    apply propext
    rw [hRspace]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have hL : IsPLBall (n + 1) L.space := isPLBall_geometricLink_of_halfSpace hn R hpR
    ℓ.toLinearMap (by intro h; apply hℓ; ext x; exact LinearMap.congr_fun h x) hpℓ
    ⟨K.space, hK, by rw [hRspace]; ext x; simp only [mem_inter_iff]; tauto⟩
  have hLspace : L.space = (SimplicialComplex.geometricLink K {p}).space ∩ H := by
    change (SimplicialComplex.geometricLink (restrict K H) {p}).space = _
    rw [geometricLink_restrict_convex K hH hpH]
    exact restrict_space_affine_ge_of_halfSpace_faces _ ℓ.toLinearMap.toAffineMap 0
      (fun s hs => hside s (SimplicialComplex.geometricLink_le K {p} hs))
  have hcone := isConeBase_geometricLink R (p := p)
  have hCgerm : (coneComplex hcone).space =ᶠ[𝓝 p] H := by
    apply Filter.EventuallyEq.trans (g := R.space) ?_ hRgerm
    rw [← closedStar_eq_coneComplex_space R hpR]
    obtain ⟨V, hV, hVstar⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (closedStar_mem_nhdsWithin R p)
    filter_upwards [hV] with x hx
    apply propext
    exact ⟨fun h => closedStar_subset_space R p h, fun h => hVstar ⟨hx, h⟩⟩
  have hboundary := hcone.boundaryComplex_space_of_halfSpace_germ hn hL ℓ hℓ hpℓ hCgerm
  obtain ⟨f, hf⟩ := hL
  refine ⟨f, hLspace ▸ hf, ?_⟩
  have hfB := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hf
  rw [simplexBoundary_stdVertices_space] at hfB
  rw [← hfB, hboundary, hLspace]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.2⟩⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LinkSection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LinkPair.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem union_halfSpace_inter {X : Type*} (S : Set X) (ℓ : X → ℝ) :
    (S ∩ {x | 0 ≤ ℓ x}) ∪ (S ∩ {x | ℓ x ≤ 0}) = S := by
  ext x
  constructor
  · exact fun h => h.elim And.left And.left
  · intro hx
    exact (le_total 0 (ℓ x)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)

private theorem inter_halfSpace_inter {X : Type*} (S : Set X) (ℓ : X → ℝ) :
    (S ∩ {x | 0 ≤ ℓ x}) ∩ (S ∩ {x | ℓ x ≤ 0}) = S ∩ {x | ℓ x = 0} := by
  ext x
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.ge⟩, ⟨h.1, h.2.le⟩⟩⟩

private theorem halfSpace_inter_fiber {X : Type*} {S J : Set X} (hJS : J ⊆ S) (ℓ : X → ℝ) :
    (J ∩ {x | 0 ≤ ℓ x}) ∩ (S ∩ {x | ℓ x = 0}) = J ∩ {x | ℓ x = 0} ∧
      (J ∩ {x | ℓ x ≤ 0}) ∩ (S ∩ {x | ℓ x = 0}) = J ∩ {x | ℓ x = 0} := by
  constructor
  · ext x
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, ⟨hJS h.1, h.2⟩⟩⟩
  · ext x
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, ⟨hJS h.1, h.2⟩⟩⟩

private theorem exists_geometricLink_disk_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (hn : Module.finrank ℝ E = 3) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (hK : K.space ∈ 𝓝 p)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hpℓ : ℓ p = 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ ℓ x}) :
    ∃ u v : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        ((SimplicialComplex.geometricLink K {p}).space ∩ {x | 0 ≤ ℓ x}) ∧
      IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x ≤ 0}) ∧
      u '' stdSimplexBoundary 2 = (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0} ∧
      v '' stdSimplexBoundary 2 = (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0} :=
          by
  obtain ⟨u, hu, huB⟩ := exists_isPLHomeomorphOn_geometricLink_halfSpace hn K hp hK ℓ hℓ hpℓ hside
  obtain ⟨v, hv, hvB⟩ := exists_isPLHomeomorphOn_geometricLink_halfSpace hn K hp hK (-ℓ)
    (neg_ne_zero.mpr hℓ) (by simp [hpℓ]) (by
      intro s hs
      simpa only [neg_apply, neg_nonpos, neg_nonneg] using (hside s hs).symm)
  simp only [neg_apply, neg_nonneg, neg_eq_zero] at hv hvB
  exact ⟨u, v, hu, hv, huB, hvB⟩

theorem exists_isPLHomeomorphOn_geometricLink_pair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
    (hn : Module.finrank ℝ E = 3) (hn' : Module.finrank ℝ F = 3)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (K' : Geometry.SimplicialComplex ℝ F) [Finite K'.faces]
    {p : E} {p' : F} (hp : {p} ∈ K.faces) (hp' : {p'} ∈ K'.faces)
    (hK : K.space ∈ 𝓝 p) (hK' : K'.space ∈ 𝓝 p')
    (ℓ : E →L[ℝ] ℝ) (ℓ' : F →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    (hpℓ : ℓ p = 0) (hpℓ' : ℓ' p' = 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ ℓ x})
    (hside' : ∀ s ∈ K'.faces, convexHull ℝ (s : Set F) ⊆ {x | ℓ' x ≤ 0} ∨
      convexHull ℝ (s : Set F) ⊆ {x | 0 ≤ ℓ' x})
    {J : Set E} {J' : Set F} (hJ : IsPLSphere 1 J) (hJ' : IsPLSphere 1 J')
    (hJK : J ⊆ (SimplicialComplex.geometricLink K {p}).space)
    (hJK' : J' ⊆ (SimplicialComplex.geometricLink K' {p'}).space)
    {a b : E} {a' b' : F} (hab : a ≠ b) (hab' : a' ≠ b')
    (hzero : J ∩ {x | ℓ x = 0} = {a, b}) (hzero' : J' ∩ {x | ℓ' x = 0} = {a', b'})
    (hpos : ∃ x ∈ J, 0 < ℓ x) (hneg : ∃ x ∈ J, ℓ x < 0)
    (hpos' : ∃ x ∈ J', 0 < ℓ' x) (hneg' : ∃ x ∈ J', ℓ' x < 0) :
    ∃ f : E → F, IsPLHomeomorphOn f (SimplicialComplex.geometricLink K {p}).space
        (SimplicialComplex.geometricLink K' {p'}).space ∧
      f '' J = J' ∧
      f '' ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = 0}) =
        (SimplicialComplex.geometricLink K' {p'}).space ∩ {x | ℓ' x = 0} ∧
      f '' ((SimplicialComplex.geometricLink K {p}).space ∩ {x | 0 ≤ ℓ x}) =
        (SimplicialComplex.geometricLink K' {p'}).space ∩ {x | 0 ≤ ℓ' x} ∧
      f '' ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x ≤ 0}) =
        (SimplicialComplex.geometricLink K' {p'}).space ∩ {x | ℓ' x ≤ 0} ∧
      f a = a' ∧ f b = b' := by
  obtain ⟨u, v, hu, hv, huB, hvB⟩ := exists_geometricLink_disk_pair hn K hp hK ℓ hℓ hpℓ hside
  obtain ⟨u', v', hu', hv', huB', hvB'⟩ :=
    exists_geometricLink_disk_pair hn' K' hp' hK' ℓ' hℓ' hpℓ' hside'
  obtain ⟨γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1⟩ :=
    exists_isPLHomeomorphOn_Icc_inter_of_fiber_pair hJ ℓ.continuous.continuousOn hzero hab hpos hneg
  obtain ⟨γ', δ', hγ', hδ', hγ'0, hγ'1, hδ'0, hδ'1⟩ :=
    exists_isPLHomeomorphOn_Icc_inter_of_fiber_pair hJ' ℓ'.continuous.continuousOn hzero' hab' hpos'
        hneg'
  have hPJ := (halfSpace_inter_fiber hJK ℓ).1.trans hzero
  have hQJ := (halfSpace_inter_fiber hJK ℓ).2.trans hzero
  have hPJ' := (halfSpace_inter_fiber hJK' ℓ').1.trans hzero'
  have hQJ' := (halfSpace_inter_fiber hJK' ℓ').2.trans hzero'
  obtain ⟨G, hG, hGJ, hGA, hGB, hGP, hGQ, hG0, hG1⟩ :=
    exists_isPLHomeomorphOn_disk_pair_map_crosscuts hu hv huB hvB (inter_halfSpace_inter _ ℓ)
      hu' hv' huB' hvB' (inter_halfSpace_inter _ ℓ') hγ hδ
      (inter_subset_inter_left _ hJK) (inter_subset_inter_left _ hJK)
      (by rwa [hγ0, hγ1]) (by rwa [hδ0, hδ1]) (hδ0.trans hγ0.symm) (hδ1.trans hγ1.symm)
      hγ' hδ' (inter_subset_inter_left _ hJK') (inter_subset_inter_left _ hJK')
      (by rwa [hγ'0, hγ'1]) (by rwa [hδ'0, hδ'1]) (hδ'0.trans hγ'0.symm) (hδ'1.trans hγ'1.symm)
  rw [union_halfSpace_inter, union_halfSpace_inter] at hG
  rw [hγ0, hγ'0] at hG0
  rw [hγ1, hγ'1] at hG1
  refine ⟨G, hG, ?_, hGJ, hGA, hGB, hG0, hG1⟩
  calc
    G '' J = G '' ((J ∩ {x | 0 ≤ ℓ x}) ∪ (J ∩ {x | ℓ x ≤ 0})) := by rw [union_halfSpace_inter]
    _ = (J' ∩ {x | 0 ≤ ℓ' x}) ∪ (J' ∩ {x | ℓ' x ≤ 0}) := by rw [image_union, hGP, hGQ]
    _ = J' := union_halfSpace_inter J' ℓ'

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LinkPair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/VertexCrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem hasPLCrossingAt_fiber_of_geometricLink_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (K M : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces) (hK : K.space ∈ 𝓝 p)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hpℓ : ℓ p = 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ ℓ x})
    (hlink : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space)
    {a b : E} (hab : a ≠ b)
    (hzero : (SimplicialComplex.geometricLink M {p}).space ∩ {x | ℓ x = 0} = {a, b})
    (hpos : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, 0 < ℓ x)
    (hneg : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ x < 0) :
    HasPLCrossingAt M.space {x | ℓ x = 0} p := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdimE]; norm_num)
  obtain ⟨q, -, hq, -⟩ := exists_continuousLinearMap_ne_zero_injOn
    (A := (∅ : Set E)) Set.finite_empty (0 : E →L[ℝ] ℝ) (by norm_num : (0 : ℝ) < 1)
  have hq' : q.toLinearMap ≠ 0 := by
    intro h
    apply hq
    ext x
    exact LinearMap.congr_fun h x
  obtain ⟨T, hT, hTcard, h0T, -, hspan⟩ :=
    exists_affineIndependent_openSimplex_superset_of_subset_fiber
      (n := 2) hdimE q.toLinearMap hq' (r := 0) (C := ({0} : Set E))
      isCompact_singleton.isBounded (by
        intro x hx
        rw [mem_singleton_iff] at hx
        subst x
        exact map_zero q.toLinearMap)
  have h0T' : (0 : E) ∈ openSimplex T := h0T rfl
  let P := LinearMap.ker q.toLinearMap
  have hP : Module.finrank ℝ P = 2 := by
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hq'
    dsimp only [P]
    omega
  let _ : Nontrivial P := Module.nontrivial_of_finrank_pos (by rw [hP]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : P)
  have hvE : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨m₀, hm₀⟩ := Module.Projective.exists_dual_ne_zero ℝ hvE
  let m : E →L[ℝ] ℝ := m₀.toContinuousLinearMap
  have hmv : m v ≠ 0 := by simpa only [m, LinearMap.coe_toContinuousLinearMap'] using hm₀
  have hm : m ≠ 0 := by
    intro h
    apply hmv
    simp only [h, zero_apply]
  let M₀ := simplexComplex T hT
  let _ : Finite M₀.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hM₀space : M₀.space = convexHull ℝ (T : Set E) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  obtain ⟨M₁, hM₁, hM₁finite, h0M₁⟩ := exists_isSubdivision_singleton_mem M₀ (by
    rw [hM₀space]
    exact openSimplex_subset_convexHull T h0T')
  let _ : Finite M₁.faces := hM₁finite.to_subtype
  obtain ⟨C, hC, -, -, -, hCnhds⟩ :=
    exists_affineIndependent_openSimplex_subset (n := 2) hdimE (0 : E) Filter.univ_mem
  let D := convexHull ℝ (C : Set E)
  have hD : IsPolyhedron D := isPolyhedron_convexHull_of_affineIndependent C hC
  obtain ⟨R, hRfinite, hRspace, hRM₁, -, hRside⟩ :=
    exists_triangulation_union_with_halfSpace_faces M₁ hD m.toLinearMap.toAffineMap 0
  let _ : Finite R.faces := hRfinite.to_subtype
  let N := restrict R M₁.space
  let _ : Finite N.faces := (restrict_faces_finite R M₁.space).to_subtype
  have hNR : N.faces ⊆ R.faces := restrict_faces_subset R M₁.space
  change IsSubdivision N M₁ at hRM₁
  have h0N : ({0} : Finset E) ∈ N.faces := hRM₁.singleton_mem h0M₁
  have hRnhds : R.space ∈ 𝓝 (0 : E) := by
    rw [hRspace]
    exact Filter.mem_of_superset hCnhds subset_union_right
  have hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ N.space ↔ x - 0 ∈ P := by
    filter_upwards [eventually_mem_convexHull_iff_sub_mem_vectorSpan hT h0T'] with x hx
    rw [hRM₁.space_eq, hM₁.space_eq, hM₀space]
    simpa only [P, hspan] using hx
  have hNlink : IsPLSphere 1 (SimplicialComplex.geometricLink N {0}).space :=
    isPLSphere_geometricLink_of_isSubdivision_simplexComplex_of_mem_openSimplex hT
      (by omega) (hRM₁.trans hM₁) h0N h0T'
  obtain ⟨⟨a', b', hab', hzero'⟩, hpos', hneg'⟩ :=
    exists_pair_geometricLink_fiber_of_eventually_plane R N hNR h0N hRnhds P hP hlocal
      m.toLinearMap (map_zero m.toLinearMap) v.property hmv
  have hRside' : ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | m x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ m x} := by
    intro s hs
    simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using hRside s hs
  have hmodel : HasPLCrossingAt N.space {x | m x = 0} 0 := by
    have hc := hasPLCrossingAt_affineSubspace_fiber P hP hdimE m.toLinearMap v.property hmv (0 : E)
    exact hc.congr (hlocal.mono fun _ hx => hx.symm)
      (Filter.Eventually.of_forall fun x => by
        change (m x = m 0) ↔ m x = 0
        rw [map_zero])
  have hlinkMK : (SimplicialComplex.geometricLink M {p}).space ⊆
      (SimplicialComplex.geometricLink K {p}).space := by
    apply space_mono_of_faces_subset
    intro s hs
    obtain ⟨hne, hp', hs'⟩ := (SimplicialComplex.mem_geometricLink_singleton M p s).mp hs
    exact (SimplicialComplex.mem_geometricLink_singleton K p s).mpr ⟨hne, hp', hM hs'⟩
  have hlinkNR : (SimplicialComplex.geometricLink N {0}).space ⊆
      (SimplicialComplex.geometricLink R {0}).space := by
    apply space_mono_of_faces_subset
    intro s hs
    obtain ⟨hne, hp', hs'⟩ := (SimplicialComplex.mem_geometricLink_singleton N 0 s).mp hs
    exact (SimplicialComplex.mem_geometricLink_singleton R 0 s).mpr ⟨hne, hp', hNR hs'⟩
  obtain ⟨f, hf, hfM, hfzero, -, -, -, -⟩ :=
    exists_isPLHomeomorphOn_geometricLink_pair hdimE hdimE K R (hM hp) (hNR h0N) hK hRnhds
      ℓ m hℓ hm hpℓ (map_zero m) hside hRside' hlink hNlink hlinkMK hlinkNR
      hab hab' hzero hzero' hpos hneg hpos' hneg'
  obtain ⟨g, hg, hgp, hgM, hgzero⟩ := exists_isPLHomeomorphOn_closedStar_pair K R M N
    hM hNR hp h0N hf hfM ℓ.toLinearMap m.toLinearMap hpℓ (map_zero m.toLinearMap) hfzero
  exact HasPLCrossingAt.of_closedStar_pair K R M N hM hNR hK hg hgp hgM hgzero hmodel

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/VertexCrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/VertexCrossingLevel.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem isGlueIso_affineImage
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) (A : E ≃ᵃ[ℝ] F) :
    IsGlueIso K (affineImage K A) A A.symm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (mem_affineImage_faces_iff K A).mpr ⟨s, hs, rfl⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := (mem_affineImage_faces_iff K A).mp ht
    have heq : (s.image A).image A.symm = s := by
      ext x
      simp
    rw [heq]
    exact hs
  · intro s hs v hv
    exact A.symm_apply_apply v
  · intro t ht v hv
    exact A.apply_symm_apply v

open Classical in
theorem affineImage_faces_subset
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K M : Geometry.SimplicialComplex ℝ E} (hM : M.faces ⊆ K.faces)
    (A : E ≃ᵃ[ℝ] F) : (affineImage M A).faces ⊆ (affineImage K A).faces := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := (mem_affineImage_faces_iff M A).mp ht
  exact (mem_affineImage_faces_iff K A).mpr ⟨s, hM hs, rfl⟩

open Classical in
theorem geometricLink_affineImage_space
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (A : E ≃ᵃ[ℝ] F)
    {p : E} (hp : {p} ∈ K.faces) :
    (SimplicialComplex.geometricLink (affineImage K A) {A p}).space =
      A '' (SimplicialComplex.geometricLink K {p}).space := by
  let _ : Finite (affineImage K A).faces := (affineImage_faces_finite K A).to_subtype
  have h := ((isGlueIso_affineImage K A).geometricLink hp).isPLHomeomorphOn
  rw [← h.image_eq]
  apply image_congr
  intro x hx
  exact simplicialMap_eqOn_affine
    (SimplicialComplex.geometricLink K {p}) A.toAffineMap hx

theorem hasPLCrossingAt_fiber_of_geometricLink_section_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (K M : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite M.faces]
    (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces) (hK : K.space ∈ 𝓝 p)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x})
    (hlink : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space)
    {a b : E} (hab : a ≠ b)
    (hlevel : (SimplicialComplex.geometricLink M {p}).space ∩ {x | ℓ x = ℓ p} = {a, b})
    (hpos : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ p < ℓ x)
    (hneg : ∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ x < ℓ p) :
    HasPLCrossingAt M.space {x | ℓ x = ℓ p} p := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let A : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-p)
  let K' := affineImage K A
  let M' := affineImage M A
  let _ : Finite K'.faces := (affineImage_faces_finite K A).to_subtype
  let _ : Finite M'.faces := (affineImage_faces_finite M A).to_subtype
  have hAp : A p = 0 := by
    change -p + p = 0
    exact neg_add_cancel p
  have hM' : M'.faces ⊆ K'.faces := affineImage_faces_subset hM A
  have hp' : {A p} ∈ M'.faces := (isGlueIso_affineImage M A).singleton_mem hp
  have hKspace : K'.space = A '' K.space := affineImage_space K A
  have hMspace : M'.space = A '' M.space := affineImage_space M A
  have hAfun : (A : E → E) = fun x => x - p := by
    funext x
    change -p + x = x - p
    rw [sub_eq_add_neg, add_comm]
  have hK' : K'.space ∈ 𝓝 (A p) := by
    rw [hKspace, hAfun]
    simpa only [Homeomorph.coe_subRight] using
      (Homeomorph.subRight p).isOpenMap.image_mem_nhds hK
  have hlinkspace : (SimplicialComplex.geometricLink M' {A p}).space =
      A '' (SimplicialComplex.geometricLink M {p}).space :=
    geometricLink_affineImage_space M A hp
  have hlink' : IsPLSphere 1 (SimplicialComplex.geometricLink M' {A p}).space := by
    exact hlink.of_isPLHomeomorphOn
      (((isGlueIso_affineImage M A).geometricLink hp).isPLHomeomorphOn.congr
        (simplicialMap_eqOn_affine
          (SimplicialComplex.geometricLink M {p}) A.toAffineMap).symm)
  have hside' : ∀ s ∈ K'.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ 0} ∨
      convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ ℓ x} := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := (mem_affineImage_faces_iff K A).mp hs
    obtain hlow | hhigh := hside t ht
    · left
      rw [Finset.coe_image]
      change convexHull ℝ (A.toAffineMap '' (t : Set E)) ⊆ {x | ℓ x ≤ 0}
      rw [← A.toAffineMap.image_convexHull]
      rintro _ ⟨x, hx, rfl⟩
      change ℓ (A.toAffineMap x) ≤ 0
      rw [show A.toAffineMap x = x - p by exact congrFun hAfun x]
      rw [map_sub, sub_nonpos]
      exact hlow hx
    · right
      rw [Finset.coe_image]
      change convexHull ℝ (A.toAffineMap '' (t : Set E)) ⊆ {x | 0 ≤ ℓ x}
      rw [← A.toAffineMap.image_convexHull]
      rintro _ ⟨x, hx, rfl⟩
      change 0 ≤ ℓ (A.toAffineMap x)
      rw [show A.toAffineMap x = x - p by exact congrFun hAfun x]
      rw [map_sub, sub_nonneg]
      exact hhigh hx
  have hlevel' : (SimplicialComplex.geometricLink M' {A p}).space ∩ {x | ℓ x = 0} =
      {A a, A b} := by
    have hfiber : {x | ℓ x = 0} = A '' {x | ℓ x = ℓ p} := by
      ext y
      constructor
      · intro hy
        refine ⟨y + p, ?_, ?_⟩
        · change ℓ (y + p) = ℓ p
          rw [map_add, hy, zero_add]
        · rw [hAfun]
          exact add_sub_cancel_right y p
      · rintro ⟨x, hx, rfl⟩
        change ℓ (A x) = 0
        rw [hAfun, map_sub, sub_eq_zero]
        exact hx
    rw [hlinkspace, hfiber, ← image_inter A.injective, hlevel, image_pair]
  have hpos' : ∃ x ∈ (SimplicialComplex.geometricLink M' {A p}).space, 0 < ℓ x := by
    obtain ⟨x, hx, hlt⟩ := hpos
    refine ⟨A x, hlinkspace.symm ▸ mem_image_of_mem A hx, ?_⟩
    rw [hAfun, map_sub, sub_pos]
    exact hlt
  have hneg' : ∃ x ∈ (SimplicialComplex.geometricLink M' {A p}).space, ℓ x < 0 := by
    obtain ⟨x, hx, hlt⟩ := hneg
    refine ⟨A x, hlinkspace.symm ▸ mem_image_of_mem A hx, ?_⟩
    rw [hAfun, map_sub, sub_neg]
    exact hlt
  have hcross' : HasPLCrossingAt M'.space {x | ℓ x = 0} (A p) :=
    hasPLCrossingAt_fiber_of_geometricLink_section hdimE K' M' hM' hp' hK' ℓ hℓ
      (by simpa only [hAp] using map_zero ℓ) hside' hlink' (A.injective.ne hab) hlevel'
      hpos' hneg'
  have hPL : IsPLHomeomorphOn (Homeomorph.subRight p) univ univ := by
    simpa only [Homeomorph.coe_subRight, sub_eq_add_neg] using isPLHomeomorphOn_add_const (-p)
  have hfiber : (Homeomorph.subRight p) '' {x | ℓ x = ℓ p} = {x | ℓ x = 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ℓ (x - p) = 0
      rw [map_sub, sub_eq_zero]
      exact hx
    · intro hy
      refine ⟨y + p, ?_, ?_⟩
      · change ℓ (y + p) = ℓ p
        rw [map_add, hy, zero_add]
      · exact add_sub_cancel_right y p
  apply (hasPLCrossingAt_image_homeomorph_iff (Homeomorph.subRight p) hPL).mp
  have hMimage : (Homeomorph.subRight p) '' M.space = M'.space := by
    rw [hMspace, hAfun]
    rfl
  have hpoint : (Homeomorph.subRight p) p = A p := by
    rw [hAp]
    exact sub_self p
  rw [hfiber, hMimage, hpoint]
  exact hcross'

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/VertexCrossingLevel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleHeightSection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_lt_and_gt_of_mem_height_section_of_avoids_vertices
    (L : Geometry.SimplicialComplex ℝ E) (ℓ : E →L[ℝ] ℝ) (r : ℝ)
    (havoid : ∀ v ∈ L.vertices, ℓ v ≠ r) {z : E}
    (hz : z ∈ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ)) :
    (∃ x ∈ L.space, ℓ x < r) ∧ ∃ x ∈ L.space, r < ℓ x := by
  classical
  have hzlevel : ℓ z = r := hz.2
  obtain ⟨s, hs, hzs⟩ := exists_face_mem_openSimplex L hz.1
  have hvertices : ∀ v ∈ s, v ∈ L.vertices := fun v hv =>
    L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hbelow : ∃ v ∈ s, ℓ v < r := by
    by_contra h
    push Not at h
    have hall := (affineMap_eq_iff_of_mem_openSimplex_of_ge ℓ.toLinearMap.toAffineMap hzs
      (fun v hv => h v hv)).mp hzlevel
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    exact havoid v (hvertices v hv) (hall v hv)
  have habove : ∃ v ∈ s, r < ℓ v := by
    by_contra h
    push Not at h
    have hall := (affineMap_eq_iff_of_mem_openSimplex_of_le ℓ.toLinearMap.toAffineMap hzs
      (fun v hv => h v hv)).mp hzlevel
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    exact havoid v (hvertices v hv) (hall v hv)
  obtain ⟨a, ha, halt⟩ := hbelow
  obtain ⟨b, hb, hblt⟩ := habove
  exact ⟨⟨a, L.vertices_subset_space (hvertices a ha), halt⟩,
    ⟨b, L.vertices_subset_space (hvertices b hb), hblt⟩⟩

theorem isPLSphere_one_height_section_ne_singleton
    (L : Geometry.SimplicialComplex ℝ E) (hL : IsPLSphere 1 L.space)
    (ℓ : E →L[ℝ] ℝ) (r : ℝ) (havoid : ∀ v ∈ L.vertices, ℓ v ≠ r) (z : E) :
    L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) ≠ {z} := by
  intro hsingle
  have hz : z ∈ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) := hsingle.symm.subset (mem_singleton z)
  obtain ⟨⟨a, haL, ha⟩, b, hbL, hb⟩ :=
    exists_lt_and_gt_of_mem_height_section_of_avoids_vertices L ℓ r havoid hz
  have haz : a ≠ z := fun h => ha.ne (h ▸ hz.2)
  have hbz : b ≠ z := fun h => hb.ne' (h ▸ hz.2)
  obtain ⟨y, hy, hylevel⟩ := (hL.isConnected_sdiff_singleton_one
      z).isPreconnected.intermediate_value
    ⟨haL, haz⟩ ⟨hbL, hbz⟩ ℓ.continuous.continuousOn ⟨ha.le, hb.le⟩
  have hysection : y ∈ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) := ⟨hy.1, hylevel⟩
  have hyz : y = z := by simpa only [mem_singleton_iff] using hsingle.subset hysection
  exact hy.2 hyz

theorem height_section_eq_empty_or_pair_of_encard_le_two
    (L : Geometry.SimplicialComplex ℝ E) (hL : IsPLSphere 1 L.space)
    (ℓ : E →L[ℝ] ℝ) (r : ℝ) (havoid : ∀ v ∈ L.vertices, ℓ v ≠ r)
    (hcard : (L.space ∩ ℓ ⁻¹' ({r} : Set ℝ)).encard ≤ 2) :
    L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) = ∅ ∨
      ∃ a b : E, a ≠ b ∧ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) = {a, b} := by
  classical
  let Z := L.space ∩ ℓ ⁻¹' ({r} : Set ℝ)
  by_cases hZ : Z = ∅
  · exact Or.inl hZ
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hZ
  by_cases hZa : Z ⊆ {a}
  · have hsingle : Z = {a} := Subset.antisymm hZa (singleton_subset_iff.mpr ha)
    exact (isPLSphere_one_height_section_ne_singleton L hL ℓ r havoid a hsingle).elim
  obtain ⟨b, hb, hba⟩ := Set.not_subset.mp hZa
  have hab : a ≠ b := fun h => hba (h ▸ mem_singleton a)
  refine Or.inr ⟨a, b, hab, ?_⟩
  exact fiber_eq_pair_of_encard_le_two ℓ L.space ha.1 hb.1 hab ha.2 hb.2 hcard

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleHeightSection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/VertexSectionRegularity.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem notMem_heightSingularPoints_of_geometricLink_section_encard_le_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (K M : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite M.faces]
    (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces) (hK : K.space ∈ 𝓝 p)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hside : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x})
    (hlink : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space)
    (havoid : ∀ v ∈ (SimplicialComplex.geometricLink M {p}).vertices, ℓ v ≠ ℓ p)
    (hcard : ((SimplicialComplex.geometricLink M {p}).space ∩
      {x | ℓ x = ℓ p}).encard ≤ 2) :
    p ∉ heightSingularPoints M.space ℓ := by
  have hfiber : ℓ ⁻¹' ({ℓ p} : Set ℝ) = {x | ℓ x = ℓ p} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  have hsection := height_section_eq_empty_or_pair_of_encard_le_two
    (SimplicialComplex.geometricLink M {p}) hlink ℓ (ℓ p) havoid (by rwa [hfiber])
  rcases hsection with hzero | ⟨a, b, hab, hpair⟩
  · apply notMem_heightSingularPoints_of_geometricLink_section_eq_empty M hp ℓ.toLinearMap
    rwa [hfiber] at hzero
  · have ha : a ∈ (SimplicialComplex.geometricLink M {p}).space ∩
        ℓ ⁻¹' ({ℓ p} : Set ℝ) := by
      rw [hpair]
      exact Set.mem_insert a {b}
    obtain ⟨hneg, hpos⟩ :=
      exists_lt_and_gt_of_mem_height_section_of_avoids_vertices
        (SimplicialComplex.geometricLink M {p}) ℓ (ℓ p) havoid ha
    apply notMem_heightSingularPoints_of_hasPLCrossingAt
    exact hasPLCrossingAt_fiber_of_geometricLink_section_at hdimE K M hM hp hK ℓ hℓ
      hside hlink hab (by rwa [hfiber] at hpair) hpos hneg

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/VertexSectionRegularity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LinkHeightSubdivision.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lt_height_iff_of_affine_on_faces
    (R : Geometry.SimplicialComplex ℝ E) (a b : E →ᵃ[ℝ] ℝ) (r t : ℝ) {h : E → E}
    (hfaces : ∀ s ∈ R.faces, ∃ c : E →ᵃ[ℝ] E, EqOn h c (convexHull ℝ (s : Set E)))
    (hside : ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | a x ≤ r} ∨
      convexHull ℝ (s : Set E) ⊆ {x | r ≤ a x})
    (hverts : ∀ v ∈ R.vertices, (a v ≤ r → b (h v) ≤ t) ∧
      (r ≤ a v → t ≤ b (h v)) ∧ (a v = r ↔ b (h v) = t))
    {x : E} (hx : x ∈ R.space) : a x < r ↔ b (h x) < t := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex R hx
  obtain ⟨c, hc⟩ := hfaces s hs
  have hvs : ∀ v ∈ s, v ∈ R.vertices := fun v hv =>
    R.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hcvert : ∀ v ∈ s, c v = h v := fun v hv =>
    (hc (subset_convexHull ℝ _ hv)).symm
  have heq := eq_height_iff_of_affine_on_faces R a b r t hfaces hside hverts hx
  rcases hside s hs with hle | hge
  · have hax : a x ≤ r := hle (openSimplex_subset_convexHull s hxs)
    have hbx : b (h x) ≤ t := by
      rw [hc (openSimplex_subset_convexHull s hxs)]
      change (b.comp c) x ≤ t
      exact convexHull_min (fun v hv => by
          change b (c v) ≤ t
          rw [hcvert v hv]
          exact (hverts v (hvs v hv)).1 (hle (subset_convexHull ℝ _ hv)))
        ((convex_Iic t).affine_preimage (b.comp c))
        (openSimplex_subset_convexHull s hxs)
    constructor
    · intro hlt
      exact lt_of_le_of_ne hbx fun hbt => hlt.ne (heq.mpr hbt)
    · intro hlt
      exact lt_of_le_of_ne hax fun har => hlt.ne (heq.mp har)
  · have hax : r ≤ a x := hge (openSimplex_subset_convexHull s hxs)
    have hbx : t ≤ b (h x) := by
      rw [hc (openSimplex_subset_convexHull s hxs)]
      change t ≤ (b.comp c) x
      exact convexHull_min (fun v hv => by
          change t ≤ b (c v)
          rw [hcvert v hv]
          exact (hverts v (hvs v hv)).2.1 (hge (subset_convexHull ℝ _ hv)))
        ((convex_Ici t).affine_preimage (b.comp c))
        (openSimplex_subset_convexHull s hxs)
    exact iff_of_false (not_lt_of_ge hax) (not_lt_of_ge hbx)

theorem height_lt_iff_of_affine_on_faces
    (R : Geometry.SimplicialComplex ℝ E) (a b : E →ᵃ[ℝ] ℝ) (r t : ℝ) {h : E → E}
    (hfaces : ∀ s ∈ R.faces, ∃ c : E →ᵃ[ℝ] E, EqOn h c (convexHull ℝ (s : Set E)))
    (hside : ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | a x ≤ r} ∨
      convexHull ℝ (s : Set E) ⊆ {x | r ≤ a x})
    (hverts : ∀ v ∈ R.vertices, (a v ≤ r → b (h v) ≤ t) ∧
      (r ≤ a v → t ≤ b (h v)) ∧ (a v = r ↔ b (h v) = t))
    {x : E} (hx : x ∈ R.space) : r < a x ↔ t < b (h x) := by
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using
    lt_height_iff_of_affine_on_faces R (-a) (-b) (-r) (-t) hfaces (by
      intro s hs
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff] using (hside s hs).symm) (by
      intro v hv
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff, neg_inj] using
        ⟨(hverts v hv).2.1, (hverts v hv).1, (hverts v hv).2.2⟩) hx

theorem isPLHomeomorphOn_simplicialMap_radialProj_of_radial [FiniteDimensional ℝ E]
    (p : E) (L L' : Geometry.SimplicialComplex ℝ E) [Finite L'.faces]
    (hrayL : IsRadiallyInjective p L.space) (hL' : IsConeBase p L')
    (hadapt : ∀ σ ∈ L'.faces, ∃ τ ∈ L.faces, ∀ w ∈ σ,
      ∃ s : ℝ, 0 < s ∧ p + s • (w - p) ∈ convexHull ℝ (τ : Set E))
    (hsurj : ∀ x ∈ L.space, ∃ s : ℝ, 0 < s ∧ p + s • (x - p) ∈ L'.space) :
    IsPLHomeomorphOn (simplicialMap L' (radialProj p L.space)) L'.space L.space := by
  classical
  have h := isPLHomeomorphOn_simplicialImage L' (radialProj p L.space)
    (fun σ hσ => affineIndependent_image_radialProj p L' hL' L.space hσ)
    (injOn_simplicialMap_radialProj p L' hL' L.space)
  rwa [simplicialImage_space,
    image_simplicialMap_radialProj_eq p L L' hrayL hL' hadapt hsurj] at h

theorem isPLHomeomorphOn_simplicialMap_radialProj_geometricLink_of_isSubdivision
    [FiniteDimensional ℝ E] [DecidableEq E]
    {K' K : Geometry.SimplicialComplex ℝ E} [Finite K'.faces]
    (h : IsSubdivision K' K) {p : E} (hp : {p} ∈ K.faces) :
    IsPLHomeomorphOn
      (simplicialMap (SimplicialComplex.geometricLink K' {p})
        (radialProj p (SimplicialComplex.geometricLink K {p}).space))
      (SimplicialComplex.geometricLink K' {p}).space
      (SimplicialComplex.geometricLink K {p}).space := by
  have hp' : {p} ∈ K'.faces := h.singleton_mem hp
  apply isPLHomeomorphOn_simplicialMap_radialProj_of_radial p
    (SimplicialComplex.geometricLink K {p})
    (SimplicialComplex.geometricLink K' {p})
    (isRadiallyInjective_geometricLink K) (isConeBase_geometricLink K')
  · intro σ hσ
    obtain ⟨hσne, hpσ, hins⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton K' p σ).mp hσ
    obtain ⟨t, ht, hsub⟩ := h.exists_face_subset hins
    have hpt : p ∈ t := mem_of_mem_convexHull_of_singleton_mem K hp ht
      (hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))))
    refine ⟨t.erase p, ?_, fun w hw => ?_⟩
    · refine (SimplicialComplex.mem_geometricLink_singleton K p _).mpr
        ⟨?_, Finset.notMem_erase p t, by rwa [Finset.insert_erase hpt]⟩
      obtain ⟨w, hw⟩ := hσne
      have hwt : w ∈ convexHull ℝ (t : Set E) :=
        hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne
      rcases hne with h0 | h0
      · exact (K.nonempty_of_mem_faces ht).ne_empty h0
      · rw [h0, Finset.coe_singleton, convexHull_singleton] at hwt
        exact hpσ (hwt ▸ hw)
    · have hwt : w ∈ convexHull ℝ ((insert p (t.erase p) : Finset E) : Set E) := by
        rw [Finset.insert_erase hpt]
        exact hsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
      exact exists_ray_mem_convexHull_of_mem_convexHull_insert hwt
        (ne_of_mem_of_not_mem hw hpσ)
  · intro x hx
    have hxp : x ≠ p := ne_of_mem_of_not_mem hx (notMem_geometricLink_space K)
    refine exists_ray_mem_geometricLink_space K' hp' (fun t ht0 ht1 => ?_) hxp
    rw [h.space_eq]
    exact mem_convexHull_insert_of_mem_geometricLink_space K hx ht0.le ht1

theorem exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_preserving_height_sign
    [FiniteDimensional ℝ E] [DecidableEq E]
    {K' K : Geometry.SimplicialComplex ℝ E} [Finite K'.faces]
    (h : IsSubdivision K' K) {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hside : ∀ s ∈ K'.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x}) :
    ∃ f : E → E,
      IsPLHomeomorphOn f (SimplicialComplex.geometricLink K' {p}).space
        (SimplicialComplex.geometricLink K {p}).space ∧
      f '' ((SimplicialComplex.geometricLink K' {p}).space ∩ {x | ℓ x = ℓ p}) =
        (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p} ∧
      f '' ((SimplicialComplex.geometricLink K' {p}).space ∩ {x | ℓ x < ℓ p}) =
        (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x < ℓ p} ∧
      f '' ((SimplicialComplex.geometricLink K' {p}).space ∩ {x | ℓ p < ℓ x}) =
        (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ p < ℓ x} := by
  let L' := SimplicialComplex.geometricLink K' {p}
  let L := SimplicialComplex.geometricLink K {p}
  let f : E → E := simplicialMap L' (radialProj p L.space)
  have hf : IsPLHomeomorphOn f L'.space L.space :=
    isPLHomeomorphOn_simplicialMap_radialProj_geometricLink_of_isSubdivision h hp
  have hfaces : ∀ s ∈ L'.faces, ∃ c : E →ᵃ[ℝ] E,
      EqOn f c (convexHull ℝ (s : Set E)) :=
    fun s hs => exists_affineMap_eqOn_simplicialMap L' (radialProj p L.space) hs
  have hside' : ∀ s ∈ L'.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x} :=
    fun s hs => hside s (geometricLink_faces_subset K' {p} hs)
  have hverts : ∀ v ∈ L'.vertices, (ℓ v ≤ ℓ p → ℓ (f v) ≤ ℓ p) ∧
      (ℓ p ≤ ℓ v → ℓ p ≤ ℓ (f v)) ∧ (ℓ v = ℓ p ↔ ℓ (f v) = ℓ p) := by
    intro v hv
    have hfv : f v = radialProj p L.space v := simplicialMap_vertex L' _ hv
    have hdiff : ℓ (f v) - ℓ p = radialRatio p L.space v * (ℓ v - ℓ p) := by
      rw [hfv, ← map_sub, radialProj_sub, map_smul, smul_eq_mul, map_sub]
    have hratio := radialRatio_pos p L.space v
    refine ⟨fun hle => ?_, fun hge => ?_, ?_⟩
    · rw [← sub_nonpos]
      rw [hdiff]
      exact mul_nonpos_of_nonneg_of_nonpos hratio.le (sub_nonpos.mpr hle)
    · rw [← sub_nonneg]
      rw [hdiff]
      exact mul_nonneg hratio.le (sub_nonneg.mpr hge)
    · constructor
      · intro heq
        apply sub_eq_zero.mp
        rw [hdiff, heq, sub_self, mul_zero]
      · intro heq
        have hzero : radialRatio p L.space v * (ℓ v - ℓ p) = 0 := by
          rw [← hdiff, heq, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hratio.ne')
  have heq : ∀ x ∈ L'.space, ℓ x = ℓ p ↔ ℓ (f x) = ℓ p := fun x hx =>
    eq_height_iff_of_affine_on_faces L' ℓ.toAffineMap ℓ.toAffineMap (ℓ p) (ℓ p)
      hfaces hside' hverts hx
  have hlt : ∀ x ∈ L'.space, ℓ x < ℓ p ↔ ℓ (f x) < ℓ p := fun x hx =>
    lt_height_iff_of_affine_on_faces L' ℓ.toAffineMap ℓ.toAffineMap (ℓ p) (ℓ p)
      hfaces hside' hverts hx
  have hgt : ∀ x ∈ L'.space, ℓ p < ℓ x ↔ ℓ p < ℓ (f x) := fun x hx =>
    height_lt_iff_of_affine_on_faces L' ℓ.toAffineMap ℓ.toAffineMap (ℓ p) (ℓ p)
      hfaces hside' hverts hx
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨x, ⟨hx, hxeq⟩, rfl⟩
      exact ⟨hf.bijOn.mapsTo hx, (heq x hx).mp hxeq⟩
    · rintro y ⟨hy, hyeq⟩
      obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn hy
      exact ⟨x, ⟨hx, (heq x hx).mpr hyeq⟩, rfl⟩
  · apply Subset.antisymm
    · rintro y ⟨x, ⟨hx, hxlt⟩, rfl⟩
      exact ⟨hf.bijOn.mapsTo hx, (hlt x hx).mp hxlt⟩
    · rintro y ⟨hy, hylt⟩
      obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn hy
      exact ⟨x, ⟨hx, (hlt x hx).mpr hylt⟩, rfl⟩
  · apply Subset.antisymm
    · rintro y ⟨x, ⟨hx, hxgt⟩, rfl⟩
      exact ⟨hf.bijOn.mapsTo hx, (hgt x hx).mp hxgt⟩
    · rintro y ⟨hy, hygt⟩
      obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn hy
      exact ⟨x, ⟨hx, (hgt x hx).mpr hygt⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LinkHeightSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/VertexSectionSubdivision.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem notMem_heightSingularPoints_of_geometricLink_section_encard_le_two_of_injOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLSphere 2 M.space) {p : E} (hp : {p} ∈ M.faces)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ (insert p M.vertices))
    (hcard : ((SimplicialComplex.geometricLink M {p}).space ∩
      {x | ℓ x = ℓ p}).encard ≤ 2) :
    p ∉ heightSingularPoints M.space ℓ := by
  classical
  have hlink : IsPLSphere 1 (SimplicialComplex.geometricLink M {p}).space :=
    isPLSphere_geometricLink_of_isPLSphere M hM hp
  have havoid : ∀ v ∈ (SimplicialComplex.geometricLink M {p}).vertices,
      ℓ v ≠ ℓ p := by
    intro v hv heq
    have hvM : v ∈ M.vertices := SimplicialComplex.geometricLink_le M {p} hv
    have hvp : v = p := hinj (by simp [hvM]) (by simp) heq
    have hvspace : v ∈ (SimplicialComplex.geometricLink M {p}).space :=
      (SimplicialComplex.geometricLink M {p}).vertices_subset_space hv
    exact notMem_geometricLink_space M (hvp ▸ hvspace)
  have hfiber : ℓ ⁻¹' ({ℓ p} : Set ℝ) = {x | ℓ x = ℓ p} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  have hsection := height_section_eq_empty_or_pair_of_encard_le_two
    (SimplicialComplex.geometricLink M {p}) hlink ℓ (ℓ p) havoid (by rwa [hfiber])
  rcases hsection with hempty | ⟨a, b, hab, hpair⟩
  · apply notMem_heightSingularPoints_of_geometricLink_section_eq_empty M hp ℓ.toLinearMap
    rwa [hfiber] at hempty
  · have ha : a ∈ (SimplicialComplex.geometricLink M {p}).space ∩
        ℓ ⁻¹' ({ℓ p} : Set ℝ) := by
      rw [hpair]
      exact Set.mem_insert a {b}
    obtain ⟨hneg, hpos⟩ :=
      exists_lt_and_gt_of_mem_height_section_of_avoids_vertices
        (SimplicialComplex.geometricLink M {p}) ℓ (ℓ p) havoid ha
    obtain ⟨T, hT, -, -, -, hTnhds⟩ :=
      exists_affineIndependent_openSimplex_subset (n := 2) hdimE p Filter.univ_mem
    let D := convexHull ℝ (T : Set E)
    have hD : IsPolyhedron D := isPolyhedron_convexHull_of_affineIndependent T hT
    obtain ⟨K, hKfinite, hKspace, hKM, -, hKside⟩ :=
      exists_triangulation_union_with_halfSpace_faces M hD ℓ.toLinearMap.toAffineMap (ℓ p)
    let _ : Finite K.faces := hKfinite.to_subtype
    let L := restrict K M.space
    let _ : Finite L.faces := (restrict_faces_finite K M.space).to_subtype
    change IsSubdivision L M at hKM
    have hpL : {p} ∈ L.faces := hKM.singleton_mem hp
    have hKL : L.faces ⊆ K.faces := restrict_faces_subset K M.space
    have hKnhds : K.space ∈ 𝓝 p := by
      rw [hKspace]
      exact Filter.mem_of_superset hTnhds subset_union_right
    have hside : ∀ s ∈ K.faces,
        convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
          convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x} := by
      intro s hs
      simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using hKside s hs
    have hlinkL : IsPLSphere 1 (SimplicialComplex.geometricLink L {p}).space :=
      (isPLSphere_geometricLink_iff_of_isSubdivision hKM hp).mpr hlink
    obtain ⟨f, hf, hfzero, hflt, hfgt⟩ :=
      exists_isPLHomeomorphOn_geometricLink_of_isSubdivision_preserving_height_sign
        hKM hp ℓ.toLinearMap (fun s hs => hside s (hKL hs))
    have hfzero' : f '' ((SimplicialComplex.geometricLink L {p}).space ∩
        {x | ℓ x = ℓ p}) = {a, b} := by
      simpa only [ContinuousLinearMap.coe_coe] using hfzero.trans hpair
    obtain ⟨a', ha', hfa'⟩ : ∃ a' ∈
        (SimplicialComplex.geometricLink L {p}).space ∩ {x | ℓ x = ℓ p}, f a' = a := by
      have : a ∈ f '' ((SimplicialComplex.geometricLink L {p}).space ∩
          {x | ℓ x = ℓ p}) := hfzero'.symm.subset (Set.mem_insert a {b})
      simpa only [Set.mem_image] using this
    obtain ⟨b', hb', hfb'⟩ : ∃ b' ∈
        (SimplicialComplex.geometricLink L {p}).space ∩ {x | ℓ x = ℓ p}, f b' = b := by
      have : b ∈ f '' ((SimplicialComplex.geometricLink L {p}).space ∩
          {x | ℓ x = ℓ p}) := hfzero'.symm.subset (Set.mem_insert_iff.mpr (Or.inr rfl))
      simpa only [Set.mem_image] using this
    have hab' : a' ≠ b' := fun heq => hab (hfa'.symm.trans (heq ▸ hfb'))
    have hpairL : (SimplicialComplex.geometricLink L {p}).space ∩
        {x | ℓ x = ℓ p} = {a', b'} := by
      apply Subset.antisymm
      · intro x hx
        have hfx : f x ∈ ({a, b} : Set E) := hfzero'.subset (mem_image_of_mem f hx)
        rcases hfx with hfx | hfx
        · exact Or.inl (hf.bijOn.injOn hx.1 ha'.1 (hfx.trans hfa'.symm))
        · exact Or.inr (hf.bijOn.injOn hx.1 hb'.1 (hfx.trans hfb'.symm))
      · rintro x (rfl | rfl)
        · exact ha'
        · exact hb'
    have hnegL : ∃ x ∈ (SimplicialComplex.geometricLink L {p}).space, ℓ x < ℓ p := by
      obtain ⟨x, hx, hlt⟩ := hneg
      have hx' : x ∈ (SimplicialComplex.geometricLink M {p}).space ∩
          {x | ℓ x < ℓ p} := ⟨hx, hlt⟩
      obtain ⟨y, hy, hfy⟩ := hflt.symm.subset hx'
      exact ⟨y, hy.1, hy.2⟩
    have hposL : ∃ x ∈ (SimplicialComplex.geometricLink L {p}).space, ℓ p < ℓ x := by
      obtain ⟨x, hx, hlt⟩ := hpos
      have hx' : x ∈ (SimplicialComplex.geometricLink M {p}).space ∩
          {x | ℓ p < ℓ x} := ⟨hx, hlt⟩
      obtain ⟨y, hy, hfy⟩ := hfgt.symm.subset hx'
      exact ⟨y, hy.1, hy.2⟩
    have hcross : HasPLCrossingAt L.space {x | ℓ x = ℓ p} p :=
      hasPLCrossingAt_fiber_of_geometricLink_section_at hdimE K L hKL hpL hKnhds
        ℓ hℓ hside hlinkL hab' hpairL hposL hnegL
    rw [← hKM.space_eq]
    exact notMem_heightSingularPoints_of_hasPLCrossingAt hcross

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/VertexSectionSubdivision.lean ======
