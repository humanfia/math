import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.FiberInjection
import Submission.Lib.ToricIdentityModel
import Submission.Lib.GeometricDivisors
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Submission.Lib.SplitToricReduction Submission.Lib.PointedAlbanese
open Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
noncomputable section
universe u
theorem quasiCompact_of_fibers {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [CompactSpace (pullback f (Spec.algebraMap R K) : Scheme.{u})]
    [CompactSpace (pullback f (Spec.map (CommRingCat.ofHom (residue R))) : Scheme.{u})] :
    QuasiCompact f := by
  let i := Spec.algebraMap R K
  let s := Spec.map (CommRingCat.ofHom (residue R))
  let a := pullback.fst f i
  let b := pullback.fst f s
  have h : Set.range a ∪ Set.range b = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    change x ∈ Set.range (pullback.fst f i) ∨ x ∈ Set.range (pullback.fst f s)
    rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
    exact generic_or_residue K (f x)
  have : CompactSpace X := ⟨h ▸ ((isCompact_range a.continuous).union (isCompact_range b.continuous))⟩
  infer_instance
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [CharZero K]
    [Algebra R K] [IsFractionRing R K]
    {J : AbelianScheme (Spec (.of ℚ))} {G : Grp (Over (Spec (.of R)))}
    {L : Type} [AddCommGroup L]
theorem quasiCompact_of_markings
    (h : (genericFiber K).mapGrp.obj G ≅ (genericFiber K).mapGrp.obj J.group)
    (s : splitTorus (ResidueField R) L ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).mapGrp.obj G) :
    QuasiCompact G.X.hom := by
  let e := (Grp.forget _ ⋙ Over.forget _).mapIso h
  let d := (Grp.forget _ ⋙ Over.forget _).mapIso s
  have : IsProper (pullback.snd J.group.X.hom (Spec.algebraMap ℚ K)) :=
    (Submission.Lib.GeometricDivisors.baseChange (Spec.algebraMap ℚ K) J).proper
  have qJ : QuasiCompact (pullback.snd J.group.X.hom (Spec.algebraMap ℚ K)) := inferInstance
  let : CompactSpace ((Grp.forget _ ⋙ Over.forget _).obj ((genericFiber K).mapGrp.obj J.group)).carrier :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ _ qJ inferInstance
  let : CompactSpace ((Grp.forget _ ⋙ Over.forget _).obj (splitTorus (ResidueField R) L)).carrier :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (AddMonoidAlgebra (ResidueField R) L)))
  have : CompactSpace (pullback G.X.hom (Spec.algebraMap R K) : Scheme) :=
    e.inv.homeomorph.compactSpace
  have : CompactSpace (pullback G.X.hom (Spec.map (CommRingCat.ofHom (residue R))) : Scheme) :=
    d.hom.homeomorph.compactSpace
  exact quasiCompact_of_fibers K _
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
