import Submission.Obl.hs304_homotopy_fiber_rational_acyclic.PathModel

namespace Submission.Obl.hs304_homotopy_fiber_rational_acyclic

open scoped ContinuousMap
open CategoryTheory AlgebraicTopology

/-- Rational singular homology in a specified degree. -/
noncomputable abbrev rationalHomology (q : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic continuous maps give the same rational homology map. -/
theorem rationalHomology_map_homotopy {f g : C(X, Y)} (H : f.Homotopy g) (q : ℕ) :
    (rationalHomology q).map (TopCat.ofHom f) =
      (rationalHomology q).map (TopCat.ofHom g) :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H (ModuleCat.of ℚ ℚ) q

/-- The constant-path inclusion induces isomorphisms on rational singular homology. -/
theorem mappingPathInclusion_homology_isIso (f : C(X, Y)) (q : ℕ) :
    IsIso ((rationalHomology q).map (TopCat.ofHom (mappingPathInclusion f))) := by
  refine ⟨⟨(rationalHomology q).map (TopCat.ofHom (mappingPathProjection f)), ?_, ?_⟩⟩
  · rw [← Functor.map_comp]
    change (rationalHomology q).map
      (TopCat.ofHom ((mappingPathProjection f).comp (mappingPathInclusion f))) = _
    rw [mappingPathProjection_inclusion]
    exact (rationalHomology q).map_id _
  · rw [← Functor.map_comp]
    change (rationalHomology q).map
      (TopCat.ofHom ((mappingPathInclusion f).comp (mappingPathProjection f))) = _
    rw [rationalHomology_map_homotopy (mappingPathContraction f)]
    exact (rationalHomology q).map_id _

/-- A rational homology equivalence remains one after mapping-path replacement. -/
theorem mappingPathEndpoint_homology_isIso (f : C(X, Y)) (q : ℕ)
    [IsIso ((rationalHomology q).map (TopCat.ofHom f))] :
    IsIso ((rationalHomology q).map (TopCat.ofHom (mappingPathEndpoint f))) := by
  haveI := mappingPathInclusion_homology_isIso f q
  have h : (rationalHomology q).map (TopCat.ofHom (mappingPathEndpoint f)) =
      inv ((rationalHomology q).map (TopCat.ofHom (mappingPathInclusion f))) ≫
        (rationalHomology q).map (TopCat.ofHom f) := by
    apply (cancel_epi ((rationalHomology q).map
      (TopCat.ofHom (mappingPathInclusion f)))).mp
    simp only [← Functor.map_comp, IsIso.hom_inv_id_assoc]
    rfl
  rw [h]
  infer_instance

end Submission.Obl.hs304_homotopy_fiber_rational_acyclic
