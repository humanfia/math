-- Adapted from: here:o035
import Submission.Lib.AbelianHomExtension.GroupIrreducible
import Submission.Lib.AbelianHomExtension.SmoothFiber
import Submission.Lib.ValuativeHomExtension
namespace Submission.Lib.AbelianHomExtension
open AlgebraicGeometry CategoryTheory Limits
open scoped CategoryTheory.Obj
universe u
/-- A smooth scheme over an affine integral base is reduced. -/
theorem reduced_smooth_over_domain (R : Type u) [CommRing R] [IsDomain R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) [Smooth g] : IsReduced X := by
  have h (B : CommRingCat.{u}) (v : Spec B ⟶ X) [IsOpenImmersion v] : IsReduced (Spec B) := by
    let φ := Spec.preimage (v ≫ g)
    let _ : Algebra R B := φ.hom.toAlgebra
    have : Algebra.Smooth R B := by
      change φ.hom.Smooth
      apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      rw [Spec.map_preimage]
      infer_instance
    exact (affine_isReduced_iff B).mpr (isReduced_of_smooth R B)
  rw [IsReduced.iff_of_openCover X X.affineCover]
  intro i
  exact @h _ (X.affineCover.f i) (X.affineCover.map_prop i)
/-- A smooth quasi-compact geometrically connected group over an integral affine base is
integral. The geometric generic fiber is irreducible and dense in the total space. -/
theorem integral_smooth_connected_group (R : Type u) [CommRing R] [IsDomain R]
    (G : Over (Spec (.of R))) [GrpObj G] [Smooth G.hom] [QuasiCompact G.hom]
    [GeometricallyConnected G.hom] : AlgebraicGeometry.IsIntegral G.left := by
  let K := AlgebraicClosure (FractionRing R)
  let φ : R →+* K := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  let j := Spec.map (CommRingCat.ofHom φ)
  let F := Over.pullback j
  have hφ : Function.Injective φ := (algebraMap (FractionRing R) K).injective.comp
    (IsFractionRing.injective R (FractionRing R))
  have hj : IsDominant j := by
    constructor
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).mpr
      (le_trans ((RingHom.injective_iff_ker_eq_bot φ).mp hφ).le bot_le)
  have : IsSchemeTheoreticallyDominant j := .of_isDominant _
  have : GeometricallyConnected (F.obj G).hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.hom j))
  have := GeometricallyConnected.connectedSpace_of_subsingleton (F.obj G).hom
  have : LocallyOfFiniteType (F.obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom j))
  have : QuasiCompact (F.obj G).hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom j))
  have := irreducible_group_over_algClosed K (F.obj G)
  let v := pullback.fst G.hom j
  have := reduced_smooth_over_domain R G.hom
  have : IrreducibleSpace G.left := by
    rw [irreducibleSpace_def]
    change IsIrreducible Set.univ
    have h := (IrreducibleSpace.isIrreducible_univ (F.obj G).left).image v v.continuous.continuousOn
    rw [Set.image_univ] at h
    exact v.denseRange.closure_range ▸ h.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced G.left
/-- A generic homomorphism between abelian schemes over a DVR has an extension over the DVR. -/
theorem extend_abelian_hom_over_dvr (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (J A : Submission.Lib.PointedAlbanese.AbelianScheme (Spec (.of R)))
    (q : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj J.group.X ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A.group.X) [IsMonHom q] :
    ∃ f : J.group.X ⟶ A.group.X, IsMonHom f ∧
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map f = q := by
  have := J.smooth
  have := J.proper
  have := J.connected
  have := A.proper
  have := integral_smooth_connected_group R J.group.X
  exact Submission.Lib.ValuativeHomExtension.extend_hom_over_dvr R K q
    (dense_valuation_stalks_in_closed_fiber R J.group.X.hom)
end Submission.Lib.AbelianHomExtension
