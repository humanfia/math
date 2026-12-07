import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ModularCondition
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.OpenBaseChart
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardSheaf
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SmoothAtlas
import Submission.Lib.ValuativeHomExtension
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite IsLocalRing
open Submission.Lib.SplitToricReduction Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open NodalPicardFunctor
noncomputable section
universe u
/-- A map from a field to a trait factors scheme-theoretically through one of its two points. -/
theorem field_of_trait {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type u} [Field E] (t : Spec (.of E) ⟶ Spec (.of R)) :
    (∃ u : Spec (.of E) ⟶ Spec (.of K), u ≫ Spec.algebraMap R K = t) ∨
    ∃ v : Spec (.of E) ⟶ Spec (.of (ResidueField R)), v ≫ Spec.map (CommRingCat.ofHom (residue R)) = t := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective t
  by_cases ha : Function.Injective a.hom
  · refine Or.inl ⟨Spec.map (CommRingCat.ofHom (IsFractionRing.lift (K := K) ha)), ?_⟩
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (IsFractionRing.lift_algebraMap ha)))
  · have hk : RingHom.ker a.hom = maximalIdeal R := eq_maximalIdeal <|
      (RingHom.ker_isPrime a.hom).isMaximal (fun h ↦ ha ((RingHom.injective_iff_ker_eq_bot _).mpr h))
    let v := Ideal.Quotient.lift (maximalIdeal R) a.hom (fun _ hx ↦ hk.ge hx)
    exact Or.inr ⟨Spec.map (CommRingCat.ofHom v), (Spec.map_comp ..).symm⟩
/-- A smooth chart through a field-valued class has an affine smooth
refinement through the same class. -/
theorem affine_chart_through {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {E : Type u} [Field E] {a : TotalPresheaf.Element F (Spec (.of E))}
    (H : OpenChart F) (sm : Smooth H.space.hom) (x : Spec (.of E) ⟶ H.space.left)
    (hx : TotalPresheaf.restrict F x H.universal = a) :
    ∃ P : OpenChart F, IsAffine P.space.left ∧ Smooth P.space.hom ∧
      ∃ f : Spec (.of E) ⟶ P.space.left, TotalPresheaf.restrict F f P.universal = a := by
  obtain ⟨U,hU,hxU,-⟩ := exists_isAffineOpen_mem_and_subset
    (show x (closedPoint E) ∈ (⊤ : H.space.left.Opens) from trivial)
  have hi : Set.range x ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact (Subsingleton.elim z (closedPoint E)) ▸ hxU
  let l := IsOpenImmersion.lift U.ι x hi
  refine ⟨H.subchart U,hU,inferInstanceAs (Smooth (U.ι ≫ H.space.hom)),l,?_⟩
  change TotalPresheaf.restrict F l (H.subchart U).universal = a
  rw [OpenChart.subchart_universal, TotalPresheaf.restrict_comp, IsOpenImmersion.lift_fac, hx]
variable (p : ℕ) [Fact p.Prime] [CharZero (wittRing p)] (M : Submission.Lib.PrimeEisensteinQuotient.Model p)
local notation "K" => FractionRing (wittRing p)
local notation "j" => Spec.algebraMap (wittRing p) K
local notation "F" => (wittPicard p ⋙ forget _)
private def genericRepBy :
    ((Over.map j).op ⋙ F).RepresentableBy ((genericFiber K).mapGrp.obj M.J.group).X :=
  (yonedaGrpObjRepresentableBy _).ofIso (Functor.isoWhiskerRight (genericRepresentation p M).symm (forget _))
include M in
/-- Only the closed stratum of a Witt atlas needs divisor charts. -/
theorem atlas_of_closed
    (cov : ∀ (E : Type) [Field E] [IsAlgClosed E] (v : Spec (.of E) ⟶ Spec (.of (closedField p)))
      (L : (F).obj (op (Over.mk (v ≫ closedMap p)))),
      ∃ H : OpenChart F, Smooth H.space.hom ∧ ∃ f : Over.mk (v ≫ closedMap p) ⟶ H.space,
        (F).map f.op H.value = L) :
    OpenChart.GeometricAtlas F := by
  let := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic (wittRing p) K
  intro E _ _ a
  obtain ⟨t,L⟩ := a
  rcases field_of_trait K t with ⟨u,rfl⟩ | ⟨v,rfl⟩
  · let Y := ((genericFiber K).mapGrp.obj M.J.group).X
    let r := genericRepBy p M
    let H := OpenBaseChart.chart j r
    have hs : Smooth Y.hom := (baseChange (Spec.algebraMap ℚ K) M.J).smooth
    have hH : Smooth H.space.hom := inferInstanceAs (Smooth (Y.hom ≫ j))
    let f := (r.homEquiv (X := Over.mk u)).symm L
    apply affine_chart_through H hH ((Over.map j).map f).left
    refine (TotalPresheaf.restrict_element F ((Over.map j).map f) H.value).trans ?_
    apply congrArg (TotalPresheaf.element F (Over.mk (u ≫ j)))
    change ((Over.map j).op ⋙ F).map f.op (r.homEquiv (𝟙 Y)) = L
    rw [← r.homEquiv_comp, Category.comp_id, r.homEquiv.apply_symm_apply]
  · obtain ⟨H,hs,f,hf⟩ := cov E v L
    apply affine_chart_through H hs f.left
    exact (TotalPresheaf.restrict_element F f H.value).trans (congrArg (TotalPresheaf.element F _) hf)
omit [CharZero (wittRing p)] in
theorem represented_of_atlas (cov : OpenChart.GeometricAtlas F) :
    ∃ G : Grp (Over (Spec (.of (wittRing p)))), Smooth G.X.hom ∧ Nonempty (yonedaGrp.obj G ≅ wittPicard p) := by
  obtain ⟨idx,H,hs,hcover⟩ := OpenChart.small_atlas cov
  have sc : UniversallyScalar (wittCurve p) := fun T ↦
    modular_witt_functions p T.hom _ _ (IsPullback.of_hasPullback _ _)
  obtain ⟨V,sm,⟨r⟩⟩ := OpenChart.smooth_representation H hcover (isSheaf _ _ sc) hs
  let := GrpObj.ofRepresentableBy V (wittPicard p) r
  exact ⟨⟨V⟩,sm,⟨yonedaGrpObjIsoOfRepresentableBy V _ r⟩⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
