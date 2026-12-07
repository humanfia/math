import Submission.Lib.ToricIdentityModel
import Submission.Lib.GeometricDivisors
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.PointedAlbanese Submission.Lib.SplitToricReduction
open Submission.Lib.GroupHomExtension Submission.Lib.ToricIdentityModel
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [CharZero K]
    [Algebra R K] [IsFractionRing R K] {A : AbelianScheme (Spec (.of ℚ))}
variable (I : Presentation R K A) (N : Model R K A)
attribute [local instance] Presentation.smooth Presentation.separated Model.smooth Model.separated
/-- The extension property produces a group homomorphism inducing the given
identification on the generic fiber. -/
theorem comparison_hom : ∃ f : I.group ⟶ N.group,
    (genericFiber K).mapGrp.map f = I.mark.hom ≫ N.mark.inv := by
  let q := I.mark.hom ≫ N.mark.inv
  obtain ⟨f,hf⟩ := N.extend I.group.X I.smooth q.hom.hom
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  change (Over.pullback i).map f = q.hom.hom at hf
  have : IsMonHom ((Over.pullback i).map f) := hf ▸ q.hom.isMonHom_hom
  have := isMonHom_of_base_change i f
  exact ⟨Grp.homMk f,Grp.hom_ext _ _ hf⟩
omit [IsLocalRing R] in
/-- A flat smooth model of a connected abelian variety over the fraction field
is connected, since its generic fiber is dense. -/
theorem connected_of_mark (G : Grp (Over (Spec (.of R)))) [Flat G.X.hom]
    (m : (genericFiber K).mapGrp.obj G ≅ (genericFiber K).mapGrp.obj A.group) :
    ConnectedSpace G.X.left := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let e := (Grp.forget _ ⋙ Over.forget _).mapIso m
  let B := Submission.Lib.GeometricDivisors.baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ K))) A
  have := B.smooth
  have := B.connected
  have hB := GeometricallyConnected.connectedSpace_of_subsingleton B.group.X.hom
  have hG : ConnectedSpace ↥(pullback G.X.hom i) := e.hom.homeomorph.connectedSpace_iff.mpr hB
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  let j := pullback.fst G.X.hom i
  have : PreconnectedSpace G.X.left := j.denseRange.preconnectedSpace j.continuous
  exact ⟨⟨j (Classical.arbitrary ↥(pullback G.X.hom i))⟩⟩
omit [IsLocalRing R] [CharZero K] in
/-- Generic injectivity of a group map between separated models detects equality of sections. -/
theorem injective_sections {G H : Over (Spec (.of R))} [IsSeparated G.hom]
    (f : G ⟶ H) [Mono ((genericFiber K).map f)] :
    Function.Injective (fun a : 𝟙_ (Over (Spec (.of R))) ⟶ G ↦ a ≫ f) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : Flat (𝟙_ (Over (Spec (.of R)))).hom := inferInstanceAs (Flat (𝟙 (Spec (.of R))))
  intro a b h
  apply base_change_hom_injective i
  apply (cancel_mono ((genericFiber K).map f)).mp
  change (genericFiber K).map a ≫ _ = (genericFiber K).map b ≫ _
  rw [← Functor.map_comp,← Functor.map_comp]
  exact congrArg ((genericFiber K).map ·) h
end
end Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
