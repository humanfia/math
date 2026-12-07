-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SimplicialComplex/VertexStarContractible.lean, DifferentialGeometry/Topology/SimplicialComplex/VertexLinkLocalEuler.lean, DifferentialGeometry/Topology/SimplicialComplex/GeometricManifoldLinks.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Contractible
import Submission.DG.Topology.SimplicialComplex.VertexStar
import Submission.DG.Topology.Homology.EulerCharacteristic
import Submission.DG.Topology.SimplicialComplex.GeometricEulerCharacteristic
import Submission.DG.Topology.Homology.Local.Manifold
import Submission.DG.Topology.Homotopy.ConvexProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/VertexStarContractible.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (p : E) (hp : {p} ∈ K.faces)

include hp


theorem vertex_mem_openStar : p ∈ vertexOpenStar K p := by
  apply (vertexHeight_pos_iff K p ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩).mp
  rw [(vertexHeight_eq_one_iff K p hp _).mpr rfl]
  exact zero_lt_one


theorem starConvex_vertexOpenStar : StarConvex ℝ p (vertexOpenStar K p) := by
  intro x hx a b ha hb hab
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx.1
  have hps : p ∈ s := by
    by_contra h
    exact hx.2 (Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s, ⟨hs, by simpa only [Finset.singleton_subset_iff] using h⟩, hxs⟩)
  have hph : p ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hps
  let pp : K.space := ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩
  let xx : K.space := ⟨x, hx.1⟩
  have hc : a • p + b • x ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space hs
      ((convex_convexHull ℝ (s : Set E)) hph hxs ha hb hab)
  have hpp : vertexHeight K p pp = 1 := (vertexHeight_eq_one_iff K p hp pp).mpr rfl
  have hxx : 0 < vertexHeight K p xx := (vertexHeight_pos_iff K p xx).mpr hx
  have hv := vertexFunction_combo K (fun q ↦ if q = p then 1 else 0)
    hs pp xx hph hxs ha hb hab
  change vertexHeight K p ⟨a • p + b • x, _⟩ =
    a * vertexHeight K p pp + b * vertexHeight K p xx at hv
  rw [hpp, mul_one] at hv
  apply (vertexHeight_pos_iff K p ⟨_, hc⟩).mp
  rw [hv]
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by simpa only [hb0, add_zero] using hab
    rw [hb0, ha1, zero_mul, add_zero]
    exact zero_lt_one
  · exact add_pos_of_nonneg_of_pos ha (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hxx)


def vertexOpenStarContraction :
    ContinuousMap.Homotopy (ContinuousMap.id (vertexOpenStar K p))
      (ContinuousMap.const (vertexOpenStar K p) ⟨p, vertex_mem_openStar K p hp⟩) where
  toFun z := ⟨z.1.val • p + (1 - z.1.val) • z.2.val,
    starConvex_vertexOpenStar K p hp z.2.prop z.1.prop.1
      (sub_nonneg.mpr z.1.prop.2) (add_sub_cancel _ _)⟩
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_fst).smul continuous_const).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp


@[simp]
theorem vertexOpenStarContraction_apply (t : unitInterval) (x : vertexOpenStar K p) :
    (vertexOpenStarContraction K p hp (t, x)).val =
      t.val • p + (1 - t.val) • x.val := rfl


theorem contractibleSpace_vertexOpenStar : ContractibleSpace (vertexOpenStar K p) :=
  (starConvex_vertexOpenStar K p hp).contractibleSpace ⟨p, vertex_mem_openStar K p hp⟩


theorem finiteHomologyType_vertexOpenStar (k : Type u) [Field k] :
    DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of (vertexOpenStar K p)) := by
  let := contractibleSpace_vertexOpenStar K p hp
  exact DifferentialGeometry.Homology.finiteHomologyType_of_contractible k


theorem eulerChar_vertexOpenStar (k : Type u) [Field k] :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of (vertexOpenStar K p)) = 1 := by
  let := contractibleSpace_vertexOpenStar K p hp
  exact DifferentialGeometry.Homology.eulerChar_of_contractible k

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/VertexStarContractible.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/VertexLinkLocalEuler.lean ======
section


set_option autoImplicit false
noncomputable section
open Set CategoryTheory ContinuousMap DifferentialGeometry.Homology
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (p : E)


def vertexStarNeighborhoodHomeomorphism :
    ((Subtype.val : K.space → E) ⁻¹' vertexOpenStar K p) ≃ₜ vertexOpenStar K p where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable (hp : {p} ∈ K.faces)
include hp


def puncturedOpenStarHomeomorphism :
    ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set (vertexOpenStar K p)) ≃ₜ
      puncturedVertexOpenStar K p where
  toFun x := ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem neighborhood_puncture_iff
    (y : (Subtype.val : K.space → E) ⁻¹' vertexOpenStar K p) :
    y ∈ ({(⟨⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩,
        vertex_mem_openStar K p hp⟩ :
          (Subtype.val : K.space → E) ⁻¹' vertexOpenStar K p)}ᶜ : Set _) ↔
      vertexStarNeighborhoodHomeomorphism K p y ∈
        ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set _) :=
  not_congr (vertexStarNeighborhoodHomeomorphism K p).injective.eq_iff.symm


def puncturedVertexStarHomotopyEquiv :
    puncturedVertexOpenStar K p ≃ₕ (geometricLink K {p}).space :=
  (puncturedVertexStarHomeomorphism K p hp).toHomotopyEquiv.trans
    (DifferentialGeometry.HomotopyEquiv.productConvex _ (convex_Ioo (0 : ℝ) 1)
      ⟨1 / 2, by constructor <;> norm_num⟩)


@[simp]
theorem puncturedVertexStarHomotopyEquiv_symm_apply (y : (geometricLink K {p}).space) :
    ((puncturedVertexStarHomotopyEquiv K p hp).symm y).val =
      (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • y.val := by
  change (1 / 2 : ℝ) • p + (1 - 1 / 2 : ℝ) • y.val = _
  norm_num


theorem finiteHomologyType_puncturedVertexStar (k : Type u) [Field k] :
    finiteHomologyType k (TopCat.of (puncturedVertexOpenStar K p)) :=
  (finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of (puncturedVertexOpenStar K p))
    (Y := TopCat.of (geometricLink K {p}).space)
    (puncturedVertexStarHomotopyEquiv K p hp)).mpr
      (finiteHomologyType_geometricSpace (geometricLink K {p}) k)


theorem eulerChar_puncturedVertexStar (k : Type u) [Field k] :
    eulerChar k (TopCat.of (puncturedVertexOpenStar K p)) =
      eulerChar k (TopCat.of (geometricLink K {p}).space) :=
  eulerChar_eq_of_homotopyEquiv k
    (X := TopCat.of (puncturedVertexOpenStar K p))
    (Y := TopCat.of (geometricLink K {p}).space)
    (puncturedVertexStarHomotopyEquiv K p hp)


theorem finiteHomologyType_localGeometricVertex (k : Type u) [Field k] :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of K.space)
        ({(⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩ : K.space)}ᶜ : Set K.space)
        (ModuleCat.of k k)) := by
  let U : Set K.space := (Subtype.val : K.space → E) ⁻¹' vertexOpenStar K p
  let x : K.space := ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩
  have hx : x ∈ U := vertex_mem_openStar K p hp
  have hf := (finiteHomologyType_iff_of_homeomorph k
    (X := TopCat.of ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set _))
    (Y := TopCat.of (puncturedVertexOpenStar K p))
    (puncturedOpenStarHomeomorphism K p hp)).mpr
      (finiteHomologyType_puncturedVertexStar K p hp k)
  have hs := finiteHomologyType_relativeChainComplex (TopCat.of (vertexOpenStar K p))
    ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set _) k hf
    (finiteHomologyType_vertexOpenStar K p hp k)
  let e := relativeChainIso (X := TopCat.of U) (Y := TopCat.of (vertexOpenStar K p))
    (ModuleCat.of k k) (vertexStarNeighborhoodHomeomorphism K p)
    (neighborhood_puncture_iff K p hp)
  have hn := (DifferentialGeometry.HomologicalComplex.finiteHomologyType_iff_of_quasiIso e.hom).mpr hs
  exact (finiteHomologyType_puncturedNeighborhood_iff (TopCat.of K.space) U x hx k
    (isOpen_vertexOpenStar K p)).mp hn


theorem relativeEulerChar_vertex_eq_one_sub_link (k : Type u) [Field k] :
    relativeEulerChar (TopCat.of K.space)
      ({(⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩ : K.space)}ᶜ : Set K.space) k =
        1 - eulerChar k (TopCat.of (geometricLink K {p}).space) := by
  let U : Set K.space := (Subtype.val : K.space → E) ⁻¹' vertexOpenStar K p
  let x : K.space := ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩
  have hx : x ∈ U := vertex_mem_openStar K p hp
  have he : ∀ y : U,
      y ∈ ({(⟨x, hx⟩ : U)}ᶜ : Set U) ↔
        vertexStarNeighborhoodHomeomorphism K p y ∈
          ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set (vertexOpenStar K p)) :=
    neighborhood_puncture_iff K p hp
  have hf := (finiteHomologyType_iff_of_homeomorph k
    (X := TopCat.of ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set _))
    (Y := TopCat.of (puncturedVertexOpenStar K p))
    (puncturedOpenStarHomeomorphism K p hp)).mpr
      (finiteHomologyType_puncturedVertexStar K p hp k)
  calc
    _ = relativeEulerChar (TopCat.of U) ({(⟨x, hx⟩ : U)}ᶜ : Set U) k :=
      (relativeEulerChar_puncturedNeighborhood (TopCat.of K.space) U x hx k
        (isOpen_vertexOpenStar K p)).symm
    _ = relativeEulerChar (TopCat.of (vertexOpenStar K p))
        ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set _) k :=
      relativeEulerChar_eq_of_homeomorph (X := TopCat.of U)
        (Y := TopCat.of (vertexOpenStar K p)) k (vertexStarNeighborhoodHomeomorphism K p) he
    _ = 1 - eulerChar k (TopCat.of (geometricLink K {p}).space) := by
      rw [relativeEulerChar_eq_sub (TopCat.of (vertexOpenStar K p))
        ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set _) k hf (finiteHomologyType_vertexOpenStar K p hp k),
        eulerChar_vertexOpenStar K p hp k,
        eulerChar_eq_of_homeomorph k
          (X := TopCat.of ({(⟨p, vertex_mem_openStar K p hp⟩ : vertexOpenStar K p)}ᶜ : Set _))
          (Y := TopCat.of (puncturedVertexOpenStar K p)) (puncturedOpenStarHomeomorphism K p hp),
        eulerChar_puncturedVertexStar K p hp k]


theorem faceEulerChar_vertexLink_eq_one_sub_local (k : Type u) [Field k] :
    faceEulerChar (link K.toPreAbstractSimplicialComplex {p}) =
      1 - relativeEulerChar (TopCat.of K.space)
        ({(⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩ : K.space)}ᶜ : Set K.space) k := by
  have h := relativeEulerChar_vertex_eq_one_sub_link K p hp k
  rw [eulerChar_geometricSpace_eq_faceEulerChar] at h
  change _ = 1 - faceEulerChar (link K.toPreAbstractSimplicialComplex {p}) at h
  omega

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/VertexLinkLocalEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialComplex/GeometricManifoldLinks.lean ======
section


set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Homology
open scoped Manifold
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [d : DecidableEq E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (p : E) (hp : {p} ∈ K.faces)
  {M : Type} [TopologicalSpace M] [T1Space M] (e : K.space ≃ₜ M)


theorem faceEulerChar_vertexLink_of_interior {n : ℕ} {H : Type} [TopologicalSpace H]
    [ChartedSpace H M] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    (hx : I.IsInteriorPoint (e ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩)) :
    faceEulerChar (link K.toPreAbstractSimplicialComplex {p}) = 1 - (-1 : ℤ) ^ n := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let x : K.space := ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩
  have hlink := faceEulerChar_vertexLink_eq_one_sub_local K p hp ℚ
  have hmap := relativeEulerChar_chart (X := TopCat.of K.space) (Y := TopCat.of M)
    e.toOpenPartialHomeomorph x (mem_univ x) ℚ
  change relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ =
    relativeEulerChar (TopCat.of M) ({e x}ᶜ : Set M) ℚ at hmap
  have hlocal := relativeEulerChar_localManifold_interior ℚ I (e x) hx
  change _ = 1 - relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ at hlink
  rw [hmap, hlocal] at hlink
  have hd : (fun a b : E => LinearOrder.toDecidableEq a b) = d := Subsingleton.elim _ _
  exact (congrArg (fun d' : DecidableEq E =>
    faceEulerChar (@link E d' K.toPreAbstractSimplicialComplex {p})) hd).symm.trans hlink


theorem faceEulerChar_vertexLink_of_boundary {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M]
    (hx : (𝓡∂ n).IsBoundaryPoint (e ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩)) :
    faceEulerChar (link K.toPreAbstractSimplicialComplex {p}) = 1 := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let x : K.space := ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩
  have hlink := faceEulerChar_vertexLink_eq_one_sub_local K p hp ℚ
  have hmap := relativeEulerChar_chart (X := TopCat.of K.space) (Y := TopCat.of M)
    e.toOpenPartialHomeomorph x (mem_univ x) ℚ
  change relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ =
    relativeEulerChar (TopCat.of M) ({e x}ᶜ : Set M) ℚ at hmap
  have hlocal := relativeEulerChar_localManifold_boundary ℚ (e x) hx
  change _ = 1 - relativeEulerChar (TopCat.of K.space) ({x}ᶜ : Set K.space) ℚ at hlink
  rw [hmap, hlocal, sub_zero] at hlink
  have hd : (fun a b : E => LinearOrder.toDecidableEq a b) = d := Subsingleton.elim _ _
  exact (congrArg (fun d' : DecidableEq E =>
    faceEulerChar (@link E d' K.toPreAbstractSimplicialComplex {p})) hd).symm.trans hlink


theorem faceEulerChar_vertexLink_three_interior
    [ChartedSpace (EuclideanHalfSpace 3) M]
    (hx : (𝓡∂ 3).IsInteriorPoint (e ⟨p, Geometry.SimplicialComplex.vertices_subset_space hp⟩)) :
    faceEulerChar (link K.toPreAbstractSimplicialComplex {p}) = 2 := by
  simpa using faceEulerChar_vertexLink_of_interior K p hp e (𝓡∂ 3) hx

end DifferentialGeometry.Topology.SimplicialComplex
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialComplex/GeometricManifoldLinks.lean ======
