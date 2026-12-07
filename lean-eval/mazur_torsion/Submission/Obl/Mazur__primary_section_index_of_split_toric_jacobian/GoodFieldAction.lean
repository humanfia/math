import Submission.Lib.GeometricDivisorDescent
import Submission.Lib.PrimaryHeckeDescent
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.FieldScalarExtension
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GoodPrimeDeterminant
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LieEndomorphism
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GoodFieldAction
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent Submission.Lib.GeometricDivisors
open Submission.Lib.AbelianHomExtension Submission.Lib.GroupHomExtension
open Kummer InfinitesimalIndices
open scoped CategoryTheory.Obj TensorProduct Submission.Lib.PrimaryHeckeDescent InfinitesimalIndices
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} {M : Model p} (D : FieldFactor M)
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R ℚ] [IsFractionRing R ℚ] (A : AbelianScheme (Spec (.of R)))
  (e : (generic ℚ).mapGrp.obj A.group ≅ D.A.group)
attribute [local instance] AbelianScheme.commutative
private abbrev eX : (generic ℚ).obj A.group.X ≅ D.A.group.X := (Grp.forget _).mapIso e
/-- Action of an integral morphism on the generic geometric points, in the marked model. -/
def geometricAction (f : A.group.X ⟶ A.group.X) (x : geometricGroup D.A) : geometricGroup D.A :=
  (show Points D.A.group.X from x) ≫ (eX D A e).inv ≫ (generic ℚ).map f ≫ (eX D A e).hom
omit [IsDiscreteValuationRing R] in
private theorem ext_generic {f g : A.group.X ⟶ A.group.X}
    (h : ∀ x, geometricAction D A e f x = geometricAction D A e g x) : f = g := by
  have := D.A.smooth
  have := D.A.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme D.A
  have eq : (eX D A e).inv ≫ (generic ℚ).map f ≫ (eX D A e).hom =
      (eX D A e).inv ≫ (generic ℚ).map g ≫ (eX D A e).hom :=
    Submission.Lib.GeometricDivisorDescent.hom_ext_on_points h
  let i := (test R ℚ).hom
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R ℚ
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have := A.smooth
  have := A.proper
  apply base_change_hom_injective i
  exact (cancel_mono (eX D A e).hom).mp ((cancel_epi (eX D A e).inv).mp eq)
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R ℚ] in
private theorem action_id (x : geometricGroup D.A) : geometricAction D A e (𝟙 _) x = x := by
  let y : Points D.A.group.X := x
  change y ≫ (eX D A e).inv ≫ (generic ℚ).map (𝟙 _) ≫ (eX D A e).hom = y
  rw [(generic ℚ).map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R ℚ] in
private theorem action_comp (f g : A.group.X ⟶ A.group.X) (x : geometricGroup D.A) :
    geometricAction D A e (f ≫ g) x = geometricAction D A e g (geometricAction D A e f x) := by
  change _ ≫ (eX D A e).inv ≫ (generic ℚ).map (f ≫ g) ≫ (eX D A e).hom = (_ ≫ _) ≫ _
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R ℚ] in
private theorem action_zero (x : geometricGroup D.A) : geometricAction D A e 1 x = 0 := by
  have : IsMonHom (eX D A e).hom := inferInstanceAs (IsMonHom e.hom.hom.hom)
  have eq : (generic ℚ).map (1 : A.group.X ⟶ A.group.X) = 1 := (generic ℚ).homMonoidHom.map_one
  change _ ≫ _ ≫ (generic ℚ).map 1 ≫ _ = 1
  rw [eq, one_comp, comp_one, comp_one]
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R ℚ] in
private theorem action_add (f g : A.group.X ⟶ A.group.X) (x : geometricGroup D.A) :
    geometricAction D A e (f*g) x = geometricAction D A e f x + geometricAction D A e g x := by
  have : IsMonHom (eX D A e).hom := inferInstanceAs (IsMonHom e.hom.hom.hom)
  have eq : (generic ℚ).map (f*g) = (generic ℚ).map f * (generic ℚ).map g := (generic ℚ).homMonoidHom.map_mul f g
  let y : Points D.A.group.X := x
  change y ≫ (eX D A e).inv ≫ (generic ℚ).map (f*g) ≫ (eX D A e).hom =
    (y ≫ (eX D A e).inv ≫ (generic ℚ).map f ≫ (eX D A e).hom) *
    (y ≫ (eX D A e).inv ≫ (generic ℚ).map g ≫ (eX D A e).hom)
  rw [eq, mul_comp, comp_mul, comp_mul]
private theorem exists_integralEnd (t : M.T) : ∃ f : A.group.X ⟶ A.group.X, IsMonHom f ∧
    ∀ x, geometricAction D A e f x = D.action t x := by
  obtain ⟨v, hv⟩ := D.endomorphism t
  let w := e.hom ≫ v ≫ e.inv
  obtain ⟨f,hf,he⟩ := extend_abelian_hom_over_dvr R ℚ A A w.hom.hom
  refine ⟨f,hf, fun x ↦ ?_⟩
  rw [hv]
  change _ ≫ (eX D A e).inv ≫ (generic ℚ).map f ≫ (eX D A e).hom = _ ≫ v.hom.hom
  rw [show (generic ℚ).map f = (eX D A e).hom ≫ v.hom.hom ≫ (eX D A e).inv from he]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rfl
/-- The integral Hecke endomorphism specified by its action on the geometric fiber. -/
def integralEnd (t : M.T) : A.group.X ⟶ A.group.X := (exists_integralEnd D A e t).choose
private theorem integralEnd_hom (t : M.T) : IsMonHom (integralEnd D A e t) :=
  (exists_integralEnd D A e t).choose_spec.1
attribute [local instance] integralEnd_hom
theorem integralEnd_spec (t : M.T) (x : geometricGroup D.A) :
    geometricAction D A e (integralEnd D A e t) x = D.action t x :=
  (exists_integralEnd D A e t).choose_spec.2 x
/-- The Hecke order acts linearly on the actual integral tangent lattice of the good model. -/
def integralLieAction : M.T →+* Module.End R (LieModule A.group.X R) where
  toFun t := lieMap (integralEnd D A e t)
  map_one' := by
    have eq : integralEnd D A e 1 = 𝟙 _ := ext_generic D A e fun x ↦ by
      rw [integralEnd_spec, map_one, action_id]; rfl
    ext x : 1
    exact Subtype.ext (by change x.toMul.val ≫ integralEnd D A e 1 = x.toMul.val; rw [eq, Category.comp_id])
  map_mul' t s := by
    have eq : integralEnd D A e (t*s) = integralEnd D A e s ≫ integralEnd D A e t :=
      ext_generic D A e fun x ↦ by rw [integralEnd_spec, action_comp, integralEnd_spec, integralEnd_spec, map_mul]; rfl
    ext x : 1
    exact Subtype.ext (by change x.toMul.val ≫ integralEnd D A e (t*s) = (x.toMul.val ≫ _) ≫ _; rw [eq, Category.assoc])
  map_zero' := lieMap_zero _ (ext_generic D A e fun x ↦ by rw [integralEnd_spec, map_zero, action_zero]; rfl)
  map_add' t s := lieMap_add _ _ _ (ext_generic D A e fun x ↦ by
    rw [integralEnd_spec, action_add, integralEnd_spec, integralEnd_spec, map_add]; rfl)
theorem integralLieAction_zero (t : M.T) (h : D.character t = 0) : integralLieAction D A e t = 0 :=
  lieMap_zero _ (ext_generic D A e fun x ↦ by
    rw [integralEnd_spec, (D.exact_kernel t).mpr h, action_zero]; rfl)
/-- The rationalization of the good model's Lie lattice has a Hecke-field action whose
restriction to the Hecke ring is the derivative of the integral Hecke action. -/
theorem exists_field_representation :
    ∃ ρ : D.F →ₐ[ℚ] Module.End ℚ (ℚ ⊗[R] LieModule A.group.X R),
      ∀ t, ρ (D.character t) = (integralLieAction D A e t).baseChange ℚ := by
  let u := ((Module.End.baseChangeHom R ℚ (LieModule A.group.X R)).toRingHom).comp (integralLieAction D A e)
  exact FieldScalarExtension.extend D.character D.lift_multiple u (fun t ht ↦ by
    change (Module.End.baseChangeHom R ℚ _) (integralLieAction D A e t) = 0
    rw [integralLieAction_zero D A e t ht, map_zero])
/-- The integral Hecke endomorphism extends every geometric realization with the specified action. -/
theorem integralEnd_generic (t : M.T) (h : D.A.group ⟶ D.A.group) (hr : D.action t = onPoints h) :
    (generic ℚ).map (integralEnd D A e t) = (e.hom ≫ h ≫ e.inv).hom.hom := by
  have := D.A.smooth
  have := D.A.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme D.A
  have eq : (eX D A e).inv ≫ (generic ℚ).map (integralEnd D A e t) ≫ (eX D A e).hom = h.hom.hom := by
    apply Submission.Lib.GeometricDivisorDescent.hom_ext_on_points
    intro x
    exact (integralEnd_spec D A e t (show geometricGroup D.A from x)).trans (DFunLike.congr_fun hr x)
  calc
    _ = (eX D A e).hom ≫ ((eX D A e).inv ≫ (generic ℚ).map (integralEnd D A e t) ≫ (eX D A e).hom) ≫
        (eX D A e).inv := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [eq]; rfl
/-- The primary endomorphism is an isogeny on the given good model itself. -/
theorem primary_integral_isogeny {ℓ : ℕ} (P : PrimaryIsogeny D ℓ) :
    AlgebraicGeometry.IsFinite (integralEnd D A e P.t).left ∧ Surjective (integralEnd D A e P.t).left := by
  let q := e.hom ≫ P.h ≫ e.inv
  have := P.finite
  have := P.onto
  have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (eX D A e)).hom)
  have : IsIso e.inv.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (eX D A e)).inv)
  have : AlgebraicGeometry.IsFinite q.hom.hom.left :=
    inferInstanceAs (AlgebraicGeometry.IsFinite (e.hom.hom.hom.left ≫ P.h.hom.hom.left ≫ e.inv.hom.hom.left))
  have : Surjective q.hom.hom.left :=
    inferInstanceAs (Surjective (e.hom.hom.hom.left ≫ P.h.hom.hom.left ≫ e.inv.hom.hom.left))
  exact finite_surjective_extension A A q _ (integralEnd_generic D A e P.t P.h P.realizes)
/-- A marked integral model of the rational field factor. -/
abbrev ModelMark := (generic ℚ).mapGrp.obj A.group ≅ D.A.group
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable (B : AbelianScheme (Spec (.of (primeLocalRing ℓ))))
variable (mark : ModelMark D B)
attribute [local instance] Kummer.primeLocalRing_dvr
local notation "S" => primeLocalRing ℓ
variable {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
/-- The primary Hecke operator costs at most its index on an integral character lattice
of the same rank, on which the Hecke action factors through the field character. -/
theorem primary_index_dvd (P : PrimaryIsogeny D ℓ) (d : ℕ) [SmoothOfRelativeDimension d B.group.X.hom]
    (hL : Module.finrank ℤ L = d) (c : M.T →+* Module.End ℤ L)
    (hk : ∀ t, D.character t = 0 → c t = 0) (hi : Function.Injective (c P.t)) :
    (mapJets S (integralEnd D B mark P.t)).range.index ∣ (c P.t).range.cardQuot := by
  let V := LieModule B.group.X S
  obtain ⟨v, hv⟩ := exists_field_representation D B mark
  let u := (Module.End.baseChangeHom ℤ ℚ L).toRingHom.comp c
  obtain ⟨w, hw⟩ := FieldScalarExtension.extend D.character D.lift_multiple u (fun t ht ↦ by
    change (Module.End.baseChangeHom ℤ ℚ L) (c t) = 0
    rw [hk t ht, map_zero])
  let : Module D.F (ℚ ⊗[S] V) := Module.compHom _ v.toRingHom
  let : Module D.F (ℚ ⊗[ℤ] L) := Module.compHom _ w.toRingHom
  have := FieldScalarExtension.representation_tower v
  have := FieldScalarExtension.representation_tower w
  obtain ⟨hfin, hsurj⟩ := primary_integral_isogeny D B mark P
  apply tangent_index_dvd_character_index ℓ B d hL _ (D.character P.t) _ hi
  · exact fun x ↦ DFunLike.congr_fun (hv P.t).symm x
  · exact fun x ↦ DFunLike.congr_fun (hw P.t).symm x
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GoodFieldAction
