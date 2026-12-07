import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ModelConjugacy
import Submission.Lib.EisensteinWeakDescent.FieldKernel
import Submission.Lib.SplitToricReduction
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.AbelianHomExtension Submission.Lib.GroupHomExtension
open Submission.Lib.EisensteinWeakDescent.FieldKernel
open scoped CategoryTheory.Obj
open Kummer
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (R F : Type) [CommRing R] [IsDomain R] [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
/-- A smooth finite-type separated group model of the specified rational abelian
variety over the trait, with the usual extension property on smooth test schemes. -/
structure MarkedModel (A : AbelianScheme baseQ) extends Submission.Lib.SplitToricReduction.Model R F A
variable {R F} {A : AbelianScheme baseQ} (N : MarkedModel R F A)
namespace MarkedModel
open Submission.Lib.SplitToricReduction.Model in
attribute [local instance] smooth separated qc commutative AbelianScheme.commutative
/-- Schematic density of the generic fiber gives uniqueness of extension. -/
theorem injective_generic (W : Over (Spec (.of R))) [Flat W.hom] :
    Function.Injective (fun g : W ⟶ N.group.X ↦ (generic F).map g) := by
  let i := (test R F).hom
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R F
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  exact base_change_hom_injective i
private def markedGeneric (f : A.group ⟶ A.group) :=
  N.mark.hom ≫ (generic F).mapGrp.map f ≫ N.mark.inv
private theorem exists_end (f : A.group ⟶ A.group) :
    ∃ h : N.group ⟶ N.group, (generic F).mapGrp.map h = N.markedGeneric f := by
  let q := N.markedGeneric f
  obtain ⟨h,hh⟩ := N.extend _ N.smooth q.hom.hom
  let i := (test R F).hom
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R F
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  change (Over.pullback i).map h = q.hom.hom at hh
  have : IsMonHom ((Over.pullback i).map h) := hh ▸ q.hom.isMonHom_hom
  have := isMonHom_of_base_change i h
  exact ⟨Grp.homMk h,Grp.hom_ext _ _ hh⟩
/-- The integral endomorphism of the marked model extending a rational endomorphism. -/
def extendEnd (f : A.group ⟶ A.group) : N.group ⟶ N.group := (N.exists_end f).choose
theorem extendEnd_spec (f : A.group ⟶ A.group) :
    (generic F).mapGrp.map (N.extendEnd f) ≫ N.mark.hom = N.mark.hom ≫ (generic F).mapGrp.map f := by
  rw [show (generic F).mapGrp.map (N.extendEnd f) = N.markedGeneric f from (N.exists_end f).choose_spec]
  simp [markedGeneric]
private abbrev markX : (generic F).obj N.group.X ≅ (generic F).obj A.group.X := (Grp.forget _).mapIso N.mark
private theorem extend_eq (f : A.group ⟶ A.group) :
    (generic F).map (N.extendEnd f).hom.hom = N.markX.hom ≫ (generic F).map f.hom.hom ≫ N.markX.inv :=
  congrArg (fun m ↦ m.hom.hom) (N.exists_end f).choose_spec
theorem extendEnd_id : N.extendEnd (𝟙 A.group) = 𝟙 _ := by
  apply Grp.hom_ext
  apply N.injective_generic
  change (generic F).map (N.extendEnd (𝟙 A.group)).hom.hom = (generic F).map (𝟙 _)
  rw [N.extend_eq]
  change _ ≫ (generic F).map (𝟙 _) ≫ _ = (generic F).map (𝟙 _)
  simp
  exact N.markX.hom_inv_id
theorem extendEnd_comp (f g : A.group ⟶ A.group) : N.extendEnd (f ≫ g) = N.extendEnd f ≫ N.extendEnd g := by
  apply Grp.hom_ext
  apply N.injective_generic
  change (generic F).map (N.extendEnd (f ≫ g)).hom.hom = (generic F).map ((N.extendEnd f).hom.hom ≫ (N.extendEnd g).hom.hom)
  rw [Functor.map_comp,N.extend_eq,N.extend_eq,N.extend_eq]
  change _ ≫ (generic F).map (_ ≫ _) ≫ _ = _
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
theorem extendEnd_zero (f : A.group ⟶ A.group) (hf : f.hom.hom = 1) : (N.extendEnd f).hom.hom = 1 := by
  apply N.injective_generic
  change (generic F).map (N.extendEnd f).hom.hom = (generic F).map (1 : N.group.X ⟶ N.group.X)
  have : IsMonHom N.markX.inv := N.mark.inv.hom.isMonHom_hom
  rw [N.extend_eq, hf, Functor.map_one, Functor.map_one, one_comp, comp_one]
theorem extendEnd_add (f g h : A.group ⟶ A.group) (he : h.hom.hom = f.hom.hom * g.hom.hom) :
    (N.extendEnd h).hom.hom = (N.extendEnd f).hom.hom * (N.extendEnd g).hom.hom := by
  apply N.injective_generic
  change (generic F).map (N.extendEnd h).hom.hom = (generic F).map (_ * _)
  have : IsMonHom N.markX.inv := N.mark.inv.hom.isMonHom_hom
  rw [N.extend_eq,he,Functor.map_mul,Functor.map_mul,N.extend_eq,N.extend_eq,mul_comp,comp_mul]
/-- The generic fiber is connected and dense, so the total group scheme is connected. -/
theorem connectedSpace : ConnectedSpace N.group.X.left := by
  let t := (test R F).hom
  let j := (Grp.forget _ ⋙ Over.forget _).mapIso N.mark
  let A' := Submission.Lib.GeometricDivisors.baseChange (test ℚ F).hom A
  have := A'.smooth
  have := A'.connected
  have : ConnectedSpace (test ℚ F).left := inferInstanceAs (ConnectedSpace ↥(Spec (.of F)))
  have hA := GeometricallyConnected.connectedSpace A'.group.X.hom A'.group.X.hom.isOpenMap
  have hN : ConnectedSpace ↥(pullback N.group.X.hom t) := j.hom.homeomorph.connectedSpace_iff.mpr hA
  have : IsSchemeTheoreticallyDominant t := generic_point_schematically_dense R F
  have : QuasiCompact t := inferInstanceAs (QuasiCompact (Spec.map _))
  let v := pullback.fst N.group.X.hom t
  have : PreconnectedSpace N.group.X.left := v.denseRange.preconnectedSpace v.continuous
  exact ⟨⟨v (Classical.arbitrary ↥(pullback N.group.X.hom t))⟩⟩
private def up : (𝟙_ (Over (Spec (.of R))) ⟶ N.group.X) →*
    (𝟙_ (Over (Spec (.of F))) ⟶ (generic F).obj N.group.X) where
  toFun x := Functor.LaxMonoidal.ε (generic F) ≫ (generic F).map x
  map_one' := by rw [Functor.map_one,comp_one]
  map_mul' x y := by rw [Functor.map_mul, comp_mul]
private theorem up_bijective : Function.Bijective N.up := by
  let J := generic (R := R) F
  have : Smooth (𝟙_ (Over (Spec (.of R)))).hom := inferInstanceAs (Smooth (𝟙 (Spec (.of R))))
  constructor
  · intro x y h
    exact N.injective_generic _ ((cancel_epi (Functor.LaxMonoidal.ε J)).mp h)
  · intro x
    obtain ⟨y,hy⟩ := N.extend _ this ((Functor.Monoidal.εIso J).inv ≫ x)
    change J.map y = _ at hy
    exact ⟨y, by change (Functor.Monoidal.εIso J).hom ≫ J.map y = x; rw [hy,Iso.hom_inv_id_assoc]⟩
/-- All local-field points are precisely the integral sections of the marked Néron model. -/
def sectionsEquiv : (𝟙_ (Over (Spec (.of R))) ⟶ N.group.X) ≃* (test ℚ F ⟶ A.group.X) :=
  ((MulEquiv.ofBijective N.up N.up_bijective).trans (groupPointIso N.mark _)).trans
    (fiberEquiv (test ℚ F).hom A.group.X).symm
theorem sectionsEquiv_map (f : A.group ⟶ A.group) (x : 𝟙_ _ ⟶ N.group.X) :
    N.sectionsEquiv (x ≫ (N.extendEnd f).hom.hom) = N.sectionsEquiv x ≫ f.hom.hom := by
  let J := generic (R := R) F
  let Q := generic (R := ℚ) F
  let E := fiberEquiv (test ℚ F).hom A.group.X
  apply E.injective
  change E (E.symm (N.up (_ ≫ _) ≫ N.markX.hom)) = E (E.symm (N.up x ≫ N.markX.hom) ≫ f.hom.hom)
  have post (y : test ℚ F ⟶ A.group.X) : E (y ≫ f.hom.hom) = E y ≫ Q.map f.hom.hom := by
    change _ ≫ Q.map (_ ≫ _) = (_ ≫ Q.map _) ≫ _
    rw [Q.map_comp,Category.assoc]
  rw [post,E.apply_symm_apply,E.apply_symm_apply]
  change (Functor.LaxMonoidal.ε J ≫ J.map (x ≫ _)) ≫ _ = _
  rw [J.map_comp,Category.assoc,Category.assoc,show J.map (N.extendEnd f).hom.hom ≫ N.markX.hom = _ from
    congrArg (fun t ↦ t.hom.hom) (N.extendEnd_spec f)]
  simp only [up, MonoidHom.coe_mk, OneHom.coe_mk, Category.assoc]
  rfl
end MarkedModel
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
