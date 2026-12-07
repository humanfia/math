-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SimplicialComplex/PuncturedConnected.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightFiberCircle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.PuncturedConnected
import Submission.DG.Topology.PiecewiseLinear.VertexChart
import Submission.DG.Topology.PiecewiseLinear.SphereDisk
import Submission.DG.Topology.PiecewiseLinear.BallInterior
import Submission.DG.Topology.Connected.ClosedCover
import Submission.DG.Topology.PiecewiseLinear.HeightFiberClosure
import Submission.DG.Topology.PiecewiseLinear.LevelPolygons
import Submission.DG.Topology.PiecewiseLinear.SingularLevelPolygons

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/PuncturedConnected.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.isConnected_sdiff_singleton
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 2) K) (hconn : IsConnected K.space) (p : E) :
    IsConnected (K.space \ {p}) := by
  classical
  by_cases hp : p ∈ K.space
  · let _ := combinatorialChartedSpace K hK
    let _ : ConnectedSpace K.space := Subtype.connectedSpace hconn
    have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
      rw [← Module.finrank_eq_rank]
      have hfin : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by simp
      exact_mod_cast hfin
    have h := (ChartedSpace.isPathConnected_compl_singleton
      (E := EuclideanSpace ℝ (Fin (n + 2))) hdim (⟨p, hp⟩ : K.space)).isConnected
    have heq : ((↑) : K.space → E) '' ({(⟨p, hp⟩ : K.space)}ᶜ) = K.space \ {p} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, fun he => hy (Subtype.ext he)⟩
      · rintro ⟨hx, hxp⟩
        exact ⟨⟨x, hx⟩, fun h => hxp (congrArg Subtype.val h), rfl⟩
    rw [← heq]
    exact h.image _ continuous_subtype_val.continuousOn
  · rw [sdiff_eq_left.mpr (disjoint_singleton_right.mpr hp)]
    exact hconn

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/PuncturedConnected.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_connectedComponentIn_pair_sdiff {S J : Set E}
    (hS : IsPLSphere 2 S) (hJ : IsPLSphere 1 J) (hJS : J ⊆ S) :
    ∃ x ∈ S \ J, ∃ y ∈ S \ J,
      let C₀ := connectedComponentIn (S \ J) x
      let C₁ := connectedComponentIn (S \ J) y
      Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = S \ J ∧
      ∃ f₀ f₁ : (Fin 3 → ℝ) → E,
        IsPLHomeomorphOn f₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (closure C₀) ∧
        IsPLHomeomorphOn f₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (closure C₁) ∧
        f₀ '' stdSimplexBoundary 2 = J ∧ f₁ '' stdSimplexBoundary 2 = J ∧
        closure C₀ ∪ closure C₁ = S ∧ closure C₀ ∩ closure C₁ = J := by
  obtain ⟨D₀, D₁, hunion, hinter, f₀, f₁, hf₀, hf₁, hf₀J, hf₁J⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hS hJ hJS
  have hD₀ : IsPLBall 2 D₀ := ⟨f₀, hf₀⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨f₁, hf₁⟩
  have hconn₀ : IsConnected (D₀ \ J) := hf₀J ▸ hf₀.isConnected_sdiff_image_stdSimplexBoundary
  have hconn₁ : IsConnected (D₁ \ J) := hf₁J ▸ hf₁.isConnected_sdiff_image_stdSimplexBoundary
  have hclosure₀ : closure (D₀ \ J) = D₀ := hf₀J ▸ hf₀.closure_sdiff_image_stdSimplexBoundary
  have hclosure₁ : closure (D₁ \ J) = D₁ := hf₁J ▸ hf₁.closure_sdiff_image_stdSimplexBoundary
  have hdiff₀ : D₀ \ J = D₀ \ D₁ := by
    rw [← hinter]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hdiff₁ : D₁ \ J = D₁ \ D₀ := by
    rw [← hinter]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  obtain ⟨x, hx⟩ := hconn₀.nonempty
  obtain ⟨y, hy⟩ := hconn₁.nonempty
  have hcomponent₀ : connectedComponentIn (S \ J) x = D₀ \ J := by
    have h := Topology.connectedComponentIn_sdiff_inter_eq_sdiff hD₀.isPolyhedron.isClosed
      hD₁.isPolyhedron.isClosed (hdiff₀ ▸ hconn₀.isPreconnected) (hdiff₀ ▸ hx)
    rwa [hunion, hinter, ← hdiff₀] at h
  have hcomponent₁ : connectedComponentIn (S \ J) y = D₁ \ J := by
    have h := Topology.connectedComponentIn_sdiff_inter_eq_sdiff hD₁.isPolyhedron.isClosed
      hD₀.isPolyhedron.isClosed (hdiff₁ ▸ hconn₁.isPreconnected) (hdiff₁ ▸ hy)
    rwa [union_comm D₁ D₀, inter_comm D₁ D₀, hunion, hinter, ← hdiff₁] at h
  refine ⟨x, ⟨hunion.subset (Or.inl hx.1), hx.2⟩,
    y, ⟨hunion.subset (Or.inr hy.1), hy.2⟩, ?_⟩
  dsimp only
  rw [hcomponent₀, hcomponent₁]
  refine ⟨disjoint_left.mpr (fun z hz₀ hz₁ => hz₀.2 (hinter.subset ⟨hz₀.1, hz₁.1⟩)), ?_, ?_⟩
  · rw [← union_sdiff_distrib, hunion]
  · rw [hclosure₀, hclosure₁]
    exact ⟨f₀, f₁, hf₀, hf₁, hf₀J, hf₁J, hunion, hinter⟩

theorem IsPLSphere.exists_isPLHomeomorphOn_closure_connectedComponentIn_sdiff {S J : Set E}
    (hS : IsPLSphere 2 S) (hJ : IsPLSphere 1 J) (hJS : J ⊆ S) {p : E} (hp : p ∈ S \ J) :
    ∃ f : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (closure (connectedComponentIn (S \ J) p)) ∧
      f '' stdSimplexBoundary 2 = J := by
  obtain ⟨x, -, y, -, -, hcover, f, g, hf, hg, hfJ, hgJ, -, -⟩ :=
    hS.exists_connectedComponentIn_pair_sdiff hJ hJS
  rcases hcover.symm.subset hp with h | h
  · exact ⟨f, (connectedComponentIn_eq h) ▸ hf, hfJ⟩
  · exact ⟨g, (connectedComponentIn_eq h) ▸ hg, hgJ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightFiberCircle.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_levelPolygon_of_between_heights
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z) :
    ∃ J, J ∈ levelPolygons K.space ℓ r := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hKm : IsCombinatorialManifold 2 K := hK.isCombinatorialManifold
  obtain ⟨y, hy, hyr⟩ := hbelow
  obtain ⟨z, hz, hrz⟩ := habove
  by_cases hp : ∃ p ∈ K.vertices, ℓ p = r
  · obtain ⟨p, hp, hpr⟩ := hp
    have hyp : y ≠ p := fun h => hyr.ne (h ▸ hpr)
    have hzp : z ≠ p := fun h => hrz.ne (h ▸ hpr.symm)
    obtain ⟨x, hx, hxr⟩ := (hKm.isConnected_sdiff_singleton hK.isConnected p).isPreconnected
      |>.intermediate_value ⟨hy, hyp⟩ ⟨hz, hzp⟩ ℓ.continuous.continuousOn ⟨hyr.le, hrz.le⟩
    have hxpoly := mem_sUnion_levelPolygons_of_ne_vertex K hKm hdimE ℓ.toLinearMap hlinear hinj
      hp hx.1 hx.2 (hxr.trans hpr.symm)
    obtain ⟨J, hJ, -⟩ := mem_sUnion.mp hxpoly
    exact ⟨J, hpr ▸ hJ⟩
  · have havoid : ∀ p ∈ K.vertices, ℓ.toLinearMap p ≠ r := fun p hpK hpheight => hp ⟨p, hpK,
      hpheight⟩
    obtain ⟨x, hx, hxr⟩ := hK.isConnected.isPreconnected.intermediate_value hy hz
      ℓ.continuous.continuousOn ⟨hyr.le, hrz.le⟩
    have hxpoly : x ∈ ⋃₀ levelPolygons K.space ℓ.toLinearMap r := by
      rw [sUnion_levelPolygons_of_ne_vertex_heights K hKm hdimE ℓ.toLinearMap hlinear havoid]
      exact ⟨hx, hxr⟩
    obtain ⟨J, hJ, -⟩ := mem_sUnion.mp hxpoly
    exact ⟨J, hJ⟩

theorem fiber_eq_levelPolygon_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z)
    {J : Set E} (hJ : J ∈ levelPolygons K.space ℓ r) :
    K.space ∩ {x | ℓ x = r} = J := by
  obtain ⟨hcllow, hclhigh⟩ := closure_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero r
      hbelow habove
  obtain ⟨hconnlow, hconnhigh⟩ := isPreconnected_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ
      hinj hzero r
  obtain ⟨A, B, hunion, hinter, f, g, hf, hg, hfJ, hgJ⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hK hJ.1 (hJ.2.trans inter_subset_left)
  have hA : IsClosed A := (show IsPLBall 2 A from ⟨f, hf⟩).isPolyhedron.isClosed
  have hB : IsClosed B := (show IsPLBall 2 B from ⟨g, hg⟩).isPolyhedron.isClosed
  have hAproper : ¬ K.space ⊆ A := by
    intro hsub
    obtain ⟨x, hxB, hxJ⟩ := hg.isConnected_sdiff_image_stdSimplexBoundary.nonempty
    exact hxJ (hgJ.symm.subset (hinter.subset ⟨hsub (hunion.subset (Or.inr hxB)), hxB⟩))
  have hBproper : ¬ K.space ⊆ B := by
    intro hsub
    obtain ⟨x, hxA, hxJ⟩ := hf.isConnected_sdiff_image_stdSimplexBoundary.nonempty
    exact hxJ (hfJ.symm.subset (hinter.subset ⟨hxA, hsub (hunion.subset (Or.inl hxA))⟩))
  have hchoice {P : Set E} (hP : IsPreconnected P) (hPK : P ⊆ K.space) (hPJ : Disjoint P J) :
      P ⊆ A ∨ P ⊆ B := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hP A B hA hB
      (hPK.trans_eq hunion.symm)
    rw [hinter, hPJ.inter_eq]
  have hlowchoice : K.space ∩ {x | ℓ x < r} ⊆ A ∨ K.space ∩ {x | ℓ x < r} ⊆ B :=
    hchoice hconnlow inter_subset_left (disjoint_left.mpr fun x hx hxJ =>
      (show ℓ x < r from hx.2).ne (hJ.2 hxJ).2)
  have hhighchoice : K.space ∩ {x | r < ℓ x} ⊆ A ∨ K.space ∩ {x | r < ℓ x} ⊆ B :=
    hchoice hconnhigh inter_subset_left (disjoint_left.mpr fun x hx hxJ =>
      (show r < ℓ x from hx.2).ne (hJ.2 hxJ).2.symm)
  have hcover : K.space ⊆ closure (K.space ∩ {x | ℓ x < r}) ∪
      closure (K.space ∩ {x | r < ℓ x}) := by
    rw [hcllow, hclhigh]
    intro x hx
    exact (le_total (ℓ x) r).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hnot {D : Set E} (hD : IsClosed D) (hproper : ¬ K.space ⊆ D)
      (hlow : K.space ∩ {x | ℓ x < r} ⊆ D) (hhigh : K.space ∩ {x | r < ℓ x} ⊆ D) : False :=
    hproper (hcover.trans (union_subset (closure_minimal hlow hD) (closure_minimal hhigh hD)))
  have hF : K.space ∩ {x | ℓ x = r} ⊆ closure (K.space ∩ {x | ℓ x < r}) ∩
      closure (K.space ∩ {x | r < ℓ x}) := by
    rw [hcllow, hclhigh]
    rintro x ⟨hxK, hxr⟩
    have hxr' : ℓ x = r := hxr
    exact ⟨⟨hxK, hxr'.le⟩, hxK, hxr'.ge⟩
  apply Subset.antisymm _ hJ.2
  rcases hlowchoice with hlow | hlow <;> rcases hhighchoice with hhigh | hhigh
  · exact (hnot hA hAproper hlow hhigh).elim
  · exact hF.trans ((inter_subset_inter (closure_minimal hlow hA)
      (closure_minimal hhigh hB)).trans_eq hinter)
  · exact hF.trans ((inter_subset_inter (closure_minimal hlow hB)
      (closure_minimal hhigh hA)).trans_eq ((inter_comm B A).trans hinter))
  · exact (hnot hB hBproper hlow hhigh).elim

theorem isPLSphere_one_fiber_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z) :
    IsPLSphere 1 (K.space ∩ {x | ℓ x = r}) := by
  obtain ⟨J, hJ⟩ := exists_levelPolygon_of_between_heights K hK hdimE ℓ hℓ hinj r hbelow habove
  rw [fiber_eq_levelPolygon_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero r hbelow habove hJ]
  exact hJ.1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightFiberCircle.lean ======
