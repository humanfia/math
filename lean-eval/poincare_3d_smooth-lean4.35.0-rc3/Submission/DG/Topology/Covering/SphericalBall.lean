-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Covering/RegionDescent.lean, DifferentialGeometry/Topology/SphereSeparation/Innermost.lean, DifferentialGeometry/Topology/SphereSeparation/InnermostBall.lean, DifferentialGeometry/Topology/Covering/SphericalBall.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Covering.DeckGroup
import Submission.DG.Topology.Connected.CoverBySides
import Mathlib.Order.Preorder.Finite
import Submission.DG.Topology.SphereSeparation.Nesting
import Submission.DG.Topology.Manifold.PuncturedSphereChart
import Submission.DG.Topology.Manifold.PartialChartEmbedding
import Submission.DG.Topology.ThreeManifold.SmoothSchoenflies
import Submission.DG.Topology.SphereSeparation.SmoothSchoenfliesBallFilling
import Submission.DG.Topology.Covering.SphereLifts
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Submission.DG.Topology.Embedding.Frontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Covering/RegionDescent.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry

variable {E M S : Type*} [TopologicalSpace E] [PreconnectedSpace E]
  [TopologicalSpace M] [Nonempty S]
  {p : E → M} {e : S → M} {lift : S → E}

theorem coveringDeckGroup_eq_one_of_preserves_lift_range
    (hp : IsCoveringMap p) (he : Function.Injective e) (hlift : ∀ z, p (lift z) = e z)
    (gamma : coveringDeckGroup p)
    (hgamma : (fun y => gamma • y) '' range lift = range lift) : gamma = 1 := by
  obtain ⟨z⟩ := (inferInstance : Nonempty S)
  have hz : gamma • lift z ∈ range lift := hgamma ▸ mem_image_of_mem _ (mem_range_self z)
  obtain ⟨w, hw⟩ := hz
  have hwz : w = z := he (by rw [← hlift w, hw, coveringDeckGroup_map (p := p) gamma (lift z), hlift z])
  subst w
  exact coveringDeckGroup_eq_one_of_apply_eq hp gamma (lift z) hw.symm

theorem coveringDeckGroup_eq_one_of_preserves_set_with_lifted_frontier
    (hp : IsCoveringMap p) (he : Function.Injective e) (hlift : ∀ z, p (lift z) = e z)
    {B : Set E} (hfrontier : frontier B = range lift) (gamma : coveringDeckGroup p)
    (hgamma : (fun y => gamma • y) '' B = B) : gamma = 1 := by
  apply coveringDeckGroup_eq_one_of_preserves_lift_range hp he hlift gamma
  change (coveringDeckGroupHomeomorph gamma) '' range lift = range lift
  rw [← hfrontier, Homeomorph.image_frontier]
  exact congrArg frontier hgamma

end DifferentialGeometry

end

end

section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry

variable {E M S : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] [TopologicalSpace M] [Nonempty S]
  {p : E → M} {e : S → M} {lift : S → E}

theorem IsCoveringMap.injOn_closure_of_lifted_frontier
    (hp : IsCoveringMap p) (he : Function.Injective e) (hlift : ∀ z, p (lift z) = e z)
    {B : Set E} (hBopen : IsOpen B) (hBconn : IsPreconnected B)
    (hfrontier : frontier B = range lift) (havoid : Disjoint B (p ⁻¹' range e)) :
    InjOn p (closure B) := by
  have hnot (y : E) (hy : y ∈ B) : p y ∉ range e := fun hs => havoid.le_bot ⟨hy, hs⟩
  have hproj (y : E) (hy : y ∈ frontier B) : p y ∈ range e := by
    obtain ⟨z, rfl⟩ := hfrontier ▸ hy
    exact ⟨z, (hlift z).symm⟩
  intro x hx y hy hxy
  by_cases hxB : x ∈ B
  · have hyB : y ∈ B := by
      by_contra hyB
      have hyF : y ∈ frontier B := ⟨hy, by simpa only [hBopen.interior_eq] using hyB⟩
      exact hnot x hxB (hxy ▸ hproj y hyF)
    obtain ⟨gamma, hgamma⟩ := (coveringDeckGroup_apply_eq_iff hp).mp hxy.symm
    let H := coveringDeckGroupHomeomorph gamma
    have hHproj (z : E) : p (H z) = p z := coveringDeckGroup_map gamma z
    have hmeet : (H '' B ∩ B).Nonempty := ⟨y, ⟨x, hxB, hgamma⟩, hyB⟩
    have hdis : Disjoint (H '' B) (frontier B) := by
      rw [Set.disjoint_left]
      rintro z ⟨w, hw, rfl⟩ hz
      exact hnot w hw (hHproj w ▸ hproj (H w) hz)
    have hsub : H '' B ⊆ B :=
      (Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
        (hBconn.image H H.continuous.continuousOn) hmeet hdis).trans interior_subset
    have hdis' : Disjoint B (frontier (H '' B)) := by
      rw [← H.image_frontier, Set.disjoint_left]
      rintro z hz ⟨w, hw, rfl⟩
      exact hnot (H w) hz ((hHproj w).symm ▸ hproj w hw)
    have hsub' : B ⊆ H '' B :=
      (Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
        hBconn (by simpa only [inter_comm] using hmeet) hdis').trans interior_subset
    have hgamma' : gamma = 1 := coveringDeckGroup_eq_one_of_preserves_set_with_lifted_frontier
      hp he hlift hfrontier gamma (hsub.antisymm hsub')
    simpa only [hgamma', one_smul] using hgamma
  · have hxF : x ∈ frontier B := ⟨hx, by simpa only [hBopen.interior_eq] using hxB⟩
    have hyB : y ∉ B := fun hyB => hnot y hyB (hxy ▸ hproj x hxF)
    have hyF : y ∈ frontier B := ⟨hy, by simpa only [hBopen.interior_eq] using hyB⟩
    obtain ⟨a, rfl⟩ := hfrontier ▸ hxF
    obtain ⟨b, rfl⟩ := hfrontier ▸ hyF
    exact congrArg lift (he ((hlift a).symm.trans (hxy.trans (hlift b))))

end DifferentialGeometry

end

end
end
-- ====== end DifferentialGeometry/Topology/Covering/RegionDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/Innermost.lean ======
section


section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_innermost_sphereSides
    {X ι : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {S : ι → Set X} (d : ∀ i, SphereSides (S i))
    (hS : ∀ i, IsConnected (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ i : ι, ∀ j : ι, j ≠ i → Disjoint (closure (d i).compactSide) (S j) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, hmin⟩ := (Finset.univ : Finset ι).exists_minimalFor
    (fun j => closure (d j).compactSide) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  intro j hji
  have hSiSj : Disjoint (S i) (S j) := hdisjoint hji.symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hxiSide : x ∈ (d i).compactSide := by
    rw [(d i).closure_compactSide] at hxi
    exact hxi.resolve_right (fun h => Set.disjoint_left.mp hSiSj h hxj)
  have hxjClosure : x ∈ closure (d j).compactSide := by
    rw [(d j).closure_compactSide]
    exact Or.inr hxj
  obtain ⟨y, hyi, hyj⟩ := mem_closure_iff.mp hxjClosure
    (d i).compactSide (d i).isOpen_compactSide hxiSide
  have hmeet : ((d i).compactSide ∩ (d j).compactSide).Nonempty := ⟨y, hyi, hyj⟩
  rcases ((d i).disjoint_sides_strictly_nested (d j) hSiSj (hS i) (hS j) hmeet).or with
    hij | hji'
  · exact (d j).compactSide_disjoint_sphere.le_bot ⟨hij.1.le hxi, hxj⟩
  · exact hji'.2.2.not_ge (hmin.2 (Finset.mem_univ j) hji'.2.2.le)

theorem exists_sphereSides_compactSide_disjoint_iUnion
    {X ι : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {S : ι → Set X} (d : ∀ i, SphereSides (S i))
    (hS : ∀ i, IsConnected (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ i : ι, Disjoint (d i).compactSide (⋃ j, S j) ∧
      ∀ j : ι, j ≠ i → Disjoint (closure (d i).compactSide) (S j) := by
  obtain ⟨i, hi⟩ := exists_innermost_sphereSides d hS hdisjoint
  refine ⟨i, ?_, hi⟩
  rw [Set.disjoint_left]
  intro x hxi hx
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
  by_cases hji : j = i
  · subst j
    exact (d i).compactSide_disjoint_sphere.le_bot ⟨hxi, hxj⟩
  · exact Set.disjoint_left.mp (hi j hji) (subset_closure hxi) hxj

end DifferentialGeometry.Topology.SphereSeparation

end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/Innermost.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/InnermostBall.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

variable {ι : Type*} [Finite ι] [Nonempty ι]

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem exists_innermost_ball_of_sphere_family
    (e : ι → SphereTwo → S3)
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (e i))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (north : S3) (hnorth : ∀ i, north ∉ range (e i)) :
    ∃ i : ι, ∃ F : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞,
      F.source = univ ∧ F '' Metric.sphere (0 : E3) 1 = range (e i) ∧
      Disjoint (F '' Metric.ball (0 : E3) 1) (⋃ j, range (e j)) := by
  let _ : ConnectedSpace SphereTwo := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : E3) zero_le_one)
  obtain ⟨c, hcsource, hctarget⟩ := Manifold.exists_smooth_punctured_sphere_chart 3 north
  have hsource (i : ι) : range (e i) ⊆ c.source := by
    rw [hcsource]
    intro y hy hyN
    exact hnorth i (hyN ▸ hy)
  let f (i : ι) := c ∘ e i
  have hf (i : ι) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i) :=
    isSmoothEmbedding_comp_partialDiffeomorph c (he i) (hsource i)
  have hfdis : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨z, hz⟩ ⟨w, hw⟩
    have heq : e i z = e j w := c.toPartialEquiv.injOn
      (hsource i (mem_range_self z)) (hsource j (mem_range_self w)) (hz.trans hw.symm)
    exact (hdis hij).le_bot ⟨mem_range_self z, w, heq.symm⟩
  let d (i : ι) := (smoothSphereSidesOpenThreeSpace (f i) (hf i)
    (Diffeomorph.refl (𝓡 3) E3 ∞)).toSphereSides
  obtain ⟨i, havoid, _hclosed⟩ := exists_sphereSides_compactSide_disjoint_iUnion d
    (fun j => isConnected_range (hf j).contMDiff.continuous) hfdis
  have hSch : smoothSchoenfliesThree := by
    intro e he
    obtain ⟨D, hD⟩ := ThreeManifold.smooth_schoenflies_three e he
    exact ⟨D.toPartialDiffeomorph, subset_univ _, hD⟩
  obtain ⟨D, hD⟩ := (smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mp hSch) (f i) (hf i)
  have hsphere : D '' Metric.sphere (0 : E3) 1 = range (f i) := by
    rw [← frontier_ball (0 : E3) one_ne_zero]
    change D.toHomeomorph '' frontier (Metric.ball (0 : E3) 1) = _
    rw [D.toHomeomorph.image_frontier]
    change frontier (D '' Metric.ball (0 : E3) 1) = _
    rw [hD]
    exact (d i).frontier_compactSide
  let F := D.toPartialDiffeomorph.trans c.symm
  have hFsource : F.source = univ := by
    ext y
    change (y ∈ (univ : Set E3) ∧ D y ∈ c.target) ↔ y ∈ (univ : Set E3)
    rw [hctarget]
    simp
  have hFimage (A : Set E3) : F '' A = c.symm '' (D '' A) := by
    change (c.symm ∘ D) '' A = _
    exact image_comp _ _ _
  refine ⟨i, F, hFsource, ?_, ?_⟩
  · rw [hFimage, hsphere, range_comp]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      change c.invFun (c z) ∈ range (e i)
      rw [c.left_inv' (hsource i hz)]
      exact hz
    · rintro ⟨z, rfl⟩
      exact ⟨c (e i z), ⟨e i z, mem_range_self z, rfl⟩,
        c.left_inv' (hsource i (mem_range_self z))⟩
  · rw [hFimage, hD, Set.disjoint_left]
    rintro y ⟨z, hz, rfl⟩ hy
    obtain ⟨j, w, hw⟩ := mem_iUnion.mp hy
    have hztarget : z ∈ c.target := by rw [hctarget]; trivial
    have hfz : f j w = z := by
      change c (e j w) = z
      rw [hw]
      exact c.right_inv' hztarget
    exact havoid.le_bot ⟨hz, mem_iUnion.mpr ⟨j, w, hfz⟩⟩

end DifferentialGeometry.Topology.SphereSeparation

end

end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/InnermostBall.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/SphericalBall.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
theorem exists_ball_chart_of_spherical_cover
    {p : S3 → M} (hp : IsCoveringMap p) (honto : Function.Surjective p)
    (hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)
    (e : SphereTwo → M) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {x : M} (hx : x ∉ range e) :
    ∃ G : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 M ∞,
      Metric.closedBall (0 : E3) 1 ⊆ G.source ∧
      G '' Metric.sphere (0 : E3) 1 = range e := by
  let z₀ : SphereTwo := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨north, hnorth⟩ := honto x
  obtain ⟨lifts, hbase, hemb, hproj, hdis, hcover⟩ :=
    exists_disjoint_smooth_sphere_lifts hp hlocal e he z₀
  let _ : Finite (p ⁻¹' {e z₀}) :=
    Geometry.Riemannian.Topology.UniversalCover.isCoveringMap_fibre_finite_of_compact hp _
  let _ : Nonempty (p ⁻¹' {e z₀}) := by
    obtain ⟨y, hy⟩ := honto (e z₀)
    exact ⟨y, hy⟩
  have hmiss (a : p ⁻¹' {e z₀}) : north ∉ range (lifts a) := by
    rintro ⟨z, hz⟩
    apply hx
    exact ⟨z, (hproj a z).symm.trans ((congrArg p hz).trans hnorth)⟩
  obtain ⟨a, F, hFsrc, hFsphere, hFavoid⟩ :=
    SphereSeparation.exists_innermost_ball_of_sphere_family lifts hemb hdis north hmiss
  have hFcont : Continuous (F : E3 → S3) :=
    (contMDiffOn_univ.mp (hFsrc ▸ F.contMDiffOn_toFun)).continuous
  have hFemb : _root_.Topology.IsOpenEmbedding (F : E3 → S3) :=
    F.toOpenPartialHomeomorph.isOpenEmbedding hFsrc
  let B := F '' Metric.ball (0 : E3) 1
  have hBopen : IsOpen B := hFemb.isOpenMap _ Metric.isOpen_ball
  have hBconn : IsConnected B := (convex_ball (0 : E3) (1 : ℝ)).isConnected
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ |>.image F hFcont.continuousOn
  have hKcompact : IsCompact (F '' Metric.closedBall (0 : E3) 1) :=
    (isCompact_closedBall (0 : E3) 1).image hFcont
  have hBclosure : closure B = F '' Metric.closedBall (0 : E3) 1 := by
    apply subset_antisymm
    · exact closure_minimal (image_mono Metric.ball_subset_closedBall) hKcompact.isClosed
    · rw [← closure_ball (0 : E3) one_ne_zero]
      exact image_closure_subset_closure_image hFcont
  have hBfront : frontier B = range (lifts a) := by
    rw [← hFsphere, frontier, hBclosure, hBopen.interior_eq]
    change F '' Metric.closedBall (0 : E3) 1 \ F '' Metric.ball (0 : E3) 1 = F '' Metric.sphere (0 : E3) 1
    rw [← image_sdiff hFemb.injective]
    congr 1
    ext z
    simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, mem_sdiff, not_lt]
    exact le_antisymm_iff.symm
  have hBavoid : Disjoint B (p ⁻¹' range e) := by rw [hcover]; exact hFavoid
  let _ : SimplyConnectedSpace S3 := inferInstance
  let _ : LocallyPathConnectedSpace S3 := ChartedSpace.locallyPathConnectedSpace E3 S3
  have hinj := DifferentialGeometry.IsCoveringMap.injOn_closure_of_lifted_frontier hp he.isEmbedding.injective (hproj a)
    hBopen hBconn.isPreconnected hBfront hBavoid
  have hcompinj : InjOn (p ∘ F) (Metric.closedBall (0 : E3) 1) := by
    intro z hz w hw hzw
    apply hFemb.injective
    apply hinj
    · rw [hBclosure]; exact mem_image_of_mem _ hz
    · rw [hBclosure]; exact mem_image_of_mem _ hw
    · exact hzw
  have hcompLocal : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (p ∘ F) (Metric.closedBall (0 : E3) 1) := by
    intro z
    have hf := F.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (x := z.val)
      (by rw [hFsrc]; trivial)
    exact hf.comp (𝓡 3) M (hlocal (F z.val))
  obtain ⟨G, hGsrc, hG⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact hcompLocal
    (isCompact_closedBall (0 : E3) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcompinj
  refine ⟨G, hGsrc, ?_⟩
  rw [hG, image_comp, hFsphere, ← range_comp]
  exact congrArg range (funext (hproj a))

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/Covering/SphericalBall.lean ======
