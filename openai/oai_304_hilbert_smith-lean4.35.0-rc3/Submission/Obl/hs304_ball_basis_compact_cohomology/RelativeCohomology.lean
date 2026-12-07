import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A preceding surjection and a following injection in the restriction map
force the cohomology of the relative object to vanish. -/
theorem triangleFirstCohomologyIsZero (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang _) (r : ℤ)
    (hepi : Epi ((DerivedCategory.Plus.homologyFunctor C (r - 1)).map T.mor₂))
    (hmono : Mono ((DerivedCategory.Plus.homologyFunctor C r).map T.mor₂)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₁) := by
  let F := DerivedCategory.Plus.homologyFunctor C 0
  have hδ : F.homologySequenceδ T (r - 1) r (by omega) = 0 :=
    (F.homologySequence_exact₃ T hT (r - 1) r (by omega)).epi_f_iff.mp hepi
  have hmap : (DerivedCategory.Plus.homologyFunctor C r).map T.mor₁ = 0 :=
    (F.homologySequence_exact₂ T hT r).mono_g_iff.mp hmono
  exact (F.homologySequence_exact₁ T hT (r - 1) r (by omega)).isZero_X₂ hδ hmap

/-- Adjacent vanishing in the middle term identifies boundary and relative
cohomology by the actual connecting map.

Adapted from session x0733 of this LOT tree, obligation o204, branch x0733,
Submission/Obl/hs304_local_ball_dual_interior_constant/Connecting.lean,
`triangleConnectingIso` (own tree code, not yet an accepted import). -/
def relativeConnectingIso (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _)
    (r : ℤ) (h₀ : IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₂))
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor C (r + 1)).obj T.obj₂)) :
    (DerivedCategory.Plus.homologyFunctor C r).obj T.obj₃ ≅
      (DerivedCategory.Plus.homologyFunctor C (r + 1)).obj T.obj₁ := by
  let F := DerivedCategory.Plus.homologyFunctor C 0
  let δ := F.homologySequenceδ T r (r + 1) rfl
  haveI : Mono δ := (F.homologySequence_exact₃ T hT r (r + 1) rfl).mono_g
    (h₀.eq_of_src _ _)
  haveI : Epi δ := (F.homologySequence_exact₁ T hT r (r + 1) rfl).epi_f
    (h₁.eq_of_tgt _ _)
  haveI : IsIso δ := isIso_of_mono_of_epi δ
  exact asIso δ

/-- Relative cohomology in degree one is the cokernel of the degree-zero
restriction when the middle term has zero degree-one cohomology. -/
def relativeFirstCohomologyCokernelIso (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang _)
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor C 1).obj T.obj₂)) :
    cokernel ((DerivedCategory.Plus.homologyFunctor C 0).map T.mor₂) ≅
      (DerivedCategory.Plus.homologyFunctor C 1).obj T.obj₁ := by
  let F := DerivedCategory.Plus.homologyFunctor C 0
  let δ := F.homologySequenceδ T 0 1 (by norm_num)
  let S := ShortComplex.mk ((DerivedCategory.Plus.homologyFunctor C 0).map T.mor₂)
    δ (F.comp_homologySequenceδ T hT 0 1 (by norm_num))
  haveI : Epi S.g := (F.homologySequence_exact₁ T hT 0 1 (by norm_num)).epi_f
    (h₁.eq_of_tgt _ _)
  have hS : S.Exact := F.homologySequence_exact₃ T hT 0 1 (by norm_num)
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel S.f) hS.gIsCokernel

/-- The relative object of an acyclic ball and a cohomological sphere in
positive dimension at least two is the top coefficient single complex. -/
def relativeIsoSingleOfSphere (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang _) (n : ℤ) (hn : 1 < n) (K : C)
    (hball : ∀ r : ℤ, r ≠ 0 →
      IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₂))
    (hboundary : ∀ r : ℤ, r ≠ 0 → r ≠ n - 1 →
      IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₃))
    (hlow : IsIso ((DerivedCategory.Plus.homologyFunctor C 0).map T.mor₂))
    (htop : (DerivedCategory.Plus.homologyFunctor C (n - 1)).obj T.obj₃ ≅ K) :
    T.obj₁ ≅ ((DerivedCategory.Plus.singleFunctor C 0).obj K)⟦-n⟧ := by
  letI := hlow
  have hvan (r : ℤ) (hr : r ≠ n) :
      IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₁) := by
    apply triangleFirstCohomologyIsZero T hT r
    · by_cases hr1 : r = 1
      · subst r
        simpa using (inferInstanceAs
          (Epi ((DerivedCategory.Plus.homologyFunctor C 0).map T.mor₂)))
      · exact (hboundary (r - 1) (by omega) (by omega)).epi _
    · by_cases hr0 : r = 0
      · subst r
        infer_instance
      · exact (hball r hr0).mono _
  let e := Classical.choice (plus_iso_single_of_homology T.obj₁ n hvan)
  let c : (DerivedCategory.Plus.homologyFunctor C n).obj T.obj₁ ≅ K :=
    (relativeConnectingIso T hT (n - 1) (hball _ (by omega))
        (hball _ (by omega)) ≪≫ eqToIso (by simp only [sub_add_cancel])).symm ≪≫ htop
  exact e ≪≫ (DerivedCategory.Plus.singleFunctor C n).mapIso c ≪≫
    ((DerivedCategory.Plus.singleFunctors C).shiftIso (-n) n 0 (by omega)).symm.app K

/-- In dimension one the same relative calculation uses the cokernel of
restriction to the two-point boundary. -/
def relativeIsoSingleOfZeroDimensionalBoundary (T : Triangle (DerivedCategory.Plus C))
    (hT : T ∈ distTriang _) (K : C)
    (hball : ∀ r : ℤ, r ≠ 0 →
      IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₂))
    (hboundary : ∀ r : ℤ, r ≠ 0 →
      IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₃))
    (hlow : Mono ((DerivedCategory.Plus.homologyFunctor C 0).map T.mor₂))
    (hcoker : cokernel ((DerivedCategory.Plus.homologyFunctor C 0).map T.mor₂) ≅ K) :
    T.obj₁ ≅ ((DerivedCategory.Plus.singleFunctor C 0).obj K)⟦(-1 : ℤ)⟧ := by
  have hvan (r : ℤ) (hr : r ≠ 1) :
      IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₁) := by
    apply triangleFirstCohomologyIsZero T hT r
    · exact (hboundary (r - 1) (by omega)).epi _
    · by_cases hr0 : r = 0
      · subst r
        exact hlow
      · exact (hball r hr0).mono _
  let e := Classical.choice (plus_iso_single_of_homology T.obj₁ 1 hvan)
  let c := (relativeFirstCohomologyCokernelIso T hT (hball 1 (by omega))).symm ≪≫ hcoker
  exact e ≪≫ (DerivedCategory.Plus.singleFunctor C 1).mapIso c ≪≫
    ((DerivedCategory.Plus.singleFunctors C).shiftIso (-1) 1 0 (by omega)).symm.app K

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
