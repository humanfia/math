-- Adapted from o003, x0033 commit 0f19d57.
import Submission.Obl.dsol_m_condensed_cell_attachment_exact.CompactPushouts
import Submission.Lib.CellAttachment
import Submission.Seed.dglib.Topology.Homology.Algebra.PushoutExact

set_option linter.style.haveILetI false

noncomputable section

namespace Submission.Obl.dsol_m_condensed_cell_attachment_exact

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Lib.CellAttachment

/-- The free light condensed module functor preserves monomorphisms. -/
theorem free_map_mono {X Y : LightCondSet.{0}} (f : X ⟶ Y) [Mono f] :
    Mono ((LightCondensed.free ℤ).map f) := by
  haveI h (S : LightProfinite.{0}ᵒᵖ) : Mono ((ModuleCat.free ℤ).map (f.hom.app S)) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    apply Finsupp.mapDomain_injective
    exact (CategoryTheory.mono_iff_injective (f.hom.app S)).mp inferInstance
  haveI : Mono (Functor.whiskerRight f.hom (ModuleCat.free ℤ)) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ (fun S ↦ h S)
  change Mono ((presheafToSheaf (coherentTopology LightProfinite) (ModuleCat ℤ)).map
    (Functor.whiskerRight f.hom (ModuleCat.free ℤ)))
  infer_instance

/-- The boundary-to-disk map is a closed embedding, also in dimension zero. -/
theorem boundaryInclusion_isClosedEmbedding (n : ℕ) :
    IsClosedEmbedding (boundaryInclusion n) := by
  apply (boundaryInclusion n).hom.continuous.isClosedEmbedding
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun z : disk n ↦ (z : Fin n → ℝ)) hab

/-- Free light condensed groups send a compact cell attachment to its
relation-and-gluing short exact sequence. -/
theorem free_cellAttachment_shortExact (s : Square) :
    (shortComplex LightCondensed.Solid.freeLightCondAbOfTopFunctor s).ShortExact := by
  letI := s.compact_base
  letI := s.t2_base
  letI := s.metrizable_base
  letI := s.t2_space
  letI : topCatToLightCondSet.IsRightAdjoint := LightCondSet.topCatAdjunction.isRightAdjoint
  haveI : Mono (boundaryInclusion s.dim) :=
    (TopCat.mono_iff_injective _).mpr (boundaryInclusion_isClosedEmbedding s.dim).injective
  haveI : Mono (LightCondensed.Solid.freeLightCondAbOfTopFunctor.map
      (boundaryInclusion s.dim)) := free_map_mono (topCatToLightCondSet.map _)
  have h := (toLightCondSet_isPushout s.isPushout
    (boundaryInclusion_isClosedEmbedding s.dim)).map (LightCondensed.free ℤ)
  have hc := DifferentialGeometry.ShortComplex.pushoutSumIsCokernel h
  change (DifferentialGeometry.ShortComplex.pushoutShortComplex h).ShortExact
  refine {
    exact := ShortComplex.exact_of_g_is_cokernel _ hc
    mono_f := ?_
    epi_g := epi_of_isColimit_cofork hc }
  exact mono_of_mono_fac
    (show (DifferentialGeometry.ShortComplex.pushoutShortComplex h).f ≫ biprod.snd =
      -LightCondensed.Solid.freeLightCondAbOfTopFunctor.map (boundaryInclusion s.dim)
      from biprod.lift_snd _ _)

/-- The complete condensed exactness input for finite cellular comparison. -/
theorem cellAttachment_freeExact : FreeExact := free_cellAttachment_shortExact

end Submission.Obl.dsol_m_condensed_cell_attachment_exact
