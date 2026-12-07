import Submission.Obl.dsol_m_finite_cw_approximation
import Submission.Lib.CompactSingularContinuity

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits LightCondensed.Solid Functor

/-- A natural transformation invertible on a diagram is invertible at a common colimit. -/
theorem isIso_app_of_colimit {J C A : Type*} [Category* J] [Category* C] [Category* A]
    {K : J ⥤ C} (t : Cocone K) {F G : C ⥤ A} (a : F ⟶ G)
    (hF : IsColimit (F.mapCocone t)) (hG : IsColimit (G.mapCocone t))
    (ha : ∀ j, IsIso (a.app (K.obj j))) : IsIso (a.app t.pt) := by
  let b := whiskerLeft K a
  haveI : IsIso b := (NatTrans.isIso_iff_isIso_app b).mpr ha
  let hG' := (IsColimit.precomposeHomEquiv (asIso b) (G.mapCocone t)).symm hG
  let e := hF.coconePointUniqueUpToIso hG'
  have he : a.app t.pt = e.hom := by
    apply hF.hom_ext
    intro j
    rw [hF.comp_coconePointUniqueUpToIso_hom hG']
    exact a.naturality (t.ι.app j)
  rw [he]
  infer_instance

/-- Finite comparison isomorphisms extend as soon as the solid-side homology functors
preserve filtered colimits of light condensed abelian groups. -/
theorem extension_of_homology_continuity
    (D : DLightCondAb ⥤ DSolid)
    (hcont : ∀ n : ℤ, PreservesFilteredColimitsOfSize.{0,0}
      ((DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙
        DerivedCategory.homologyFunctor LightCondAb n))
    (a : singularChainsLightCondAbCWDerivedFunctor ⟶
      CWTopCat.toTopCat ⋙ freeLightCondAbOfTopFunctor ⋙
        (DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion)
    (ha : ∀ (X : CWTopCat) [c : Topology.CWComplex (Set.univ : Set X.obj)]
      [Topology.CWComplex.Finite (Set.univ : Set X.obj)], IsIso (a.app X))
    (X : CWTopCat) : IsIso (a.app X) := by
  obtain ⟨I, _, _, K, c, rfl, hfin, hcompact, ⟨hfree⟩⟩ :=
    Submission.dsol_m_finite_cw_approximation X
  apply (DerivedCategory.isIso_iff LightCondAb _).mpr
  intro n
  let H := DerivedCategory.homologyFunctor LightCondAb n
  change IsIso ((whiskerRight a H).app c.pt)
  apply isIso_app_of_colimit c (whiskerRight a H)
  · exact Submission.Lib.CompactSingularContinuity.singularHomologyCoconeIsColimit_of_compact
      (CWTopCat.toTopCat.mapCocone c) hcompact n
  · letI := hcont n
    exact isColimitOfPreserves
      ((DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙ H)
      hfree
  · intro E
    obtain ⟨ci, hc⟩ := hfin E
    letI := ci
    letI := hc
    haveI := ha (K.obj E)
    exact H.map_isIso _

end Submission.Obl.dsol_m_cw_extension_from_finite
