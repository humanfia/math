-- Adapted from: here:o173
-- Native and semialgebraic category/presentation proofs developed by x0633.
import Submission.Lib.HS304SemialgebraicWitt.RestrictedWitt
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Lib.HS304FiniteAlgebra

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Lib.HS304SemialgebraicWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance presentationDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance presentationTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance presentationSemialgebraicTriangulated {j : ℕ} (T : Geometry j) : (semialgebraicTestObjects T).IsTriangulated :=
  semialgebraicTestObjects_triangulated T

/-- Restriction and inclusion recover the original ambient form exactly. -/
theorem inclusion_restrictedForm {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : SemialgebraicForm T) :
    (semialgebraicInclusion T h).mapForm (restrictedSemialgebraicForm T h A) = A.val :=
  congrArg Subtype.val ((semialgebraicFormEquiv T h).apply_symm_apply A)

/-- Each frozen semialgebraic relation vanishes in its actual quotient. -/
theorem semialgebraicRelation_zero {j : ℕ} (T : Geometry j)
    (r : FreeAbelianGroup (SemialgebraicForm T)) (h : SemialgebraicRelation T r) :
    QuotientAddGroup.mk' (semialgebraicRelations T) r = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure h)

/-- Equality of homomorphisms out of the frozen quotient is tested on its actual forms. -/
theorem semialgebraic_hom_ext {j : ℕ} (T : Geometry j) {G : Type*} [AddCommGroup G]
    (f g : SemialgebraicWittGroup T →+ G)
    (h : ∀ A : SemialgebraicForm T, f (semialgebraicClass T A) = g (semialgebraicClass T A)) :
    f = g := by
  have hf : f.comp (QuotientAddGroup.mk' (semialgebraicRelations T)) =
      g.comp (QuotientAddGroup.mk' (semialgebraicRelations T)) :=
    FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (semialgebraicRelations T) x
  exact DFunLike.congr_fun hf a

/-- The native restricted category maps to the specified free-abelian
semialgebraic presentation, retaining semialgebraic lagrangians. -/
def nativeToSemialgebraic {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    WittGroup (semialgebraicDuality T h) →+ SemialgebraicWittGroup T :=
  QuotientAddGroup.lift (wittRelations (semialgebraicDuality T h))
    (FreeAbelianGroup.lift (fun A => semialgebraicClass T (ambientSemialgebraicForm T h A))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift
        (fun A => semialgebraicClass T (ambientSemialgebraicForm T h A)) r = 0
      let F := semialgebraicExactInclusion T h
      cases hr with
      | isometry A B e =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _
              (SemialgebraicRelation.isometry (ambientSemialgebraicForm T h A)
                (ambientSemialgebraicForm T h B) (nativeMapIsometry F.toDualityFunctor e))
      | orthogonal A B Z hz =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _
              (SemialgebraicRelation.orthogonal (ambientSemialgebraicForm T h A)
                (ambientSemialgebraicForm T h B) (ambientSemialgebraicForm T h Z)
                (nativeMapOrthogonal F.toDualityFunctor F.additive hz))
      | opposite A B hz =>
          simpa only [map_add, FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _
              (SemialgebraicRelation.opposite (ambientSemialgebraicForm T h A)
                (ambientSemialgebraicForm T h B)
                (nativeMapOpposite F.toDualityFunctor F.additive hz))
      | neutral A hz =>
          obtain ⟨L⟩ := hz
          simpa only [FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _
              (SemialgebraicRelation.neutral (ambientSemialgebraicForm T h A)
                (nativeMapLagrangian F A L) L.obj.property))

theorem nativeToSemialgebraic_class {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : (semialgebraicDuality T h).Form) :
    nativeToSemialgebraic T h (wittClass _ A) =
      semialgebraicClass T (ambientSemialgebraicForm T h A) := rfl

/-- Every defining relation of the frozen presentation restricts to a
native relation in the actual semialgebraic category. -/
def semialgebraicToNative {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    SemialgebraicWittGroup T →+ WittGroup (semialgebraicDuality T h) :=
  QuotientAddGroup.lift (semialgebraicRelations T)
    (FreeAbelianGroup.lift (fun A => wittClass _ (restrictedSemialgebraicForm T h A))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift
        (fun A => wittClass _ (restrictedSemialgebraicForm T h A)) r = 0
      let F := semialgebraicInclusion T h
      letI : F.functor.Full := inferInstanceAs ((semialgebraicTestObjects T).ι.Full)
      letI : F.functor.Faithful := inferInstanceAs ((semialgebraicTestObjects T).ι.Faithful)
      cases hr with
      | isometry A B e =>
          have e' : (F.mapForm (restrictedSemialgebraicForm T h A)).Isometry
              (F.mapForm (restrictedSemialgebraicForm T h B)) := by
            simpa only [F, inclusion_restrictedForm] using e
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero] using
            nativeWittClass_isometry _ (nativeReflectIsometry F e')
      | orthogonal A B Z hz =>
          have hz' : (F.mapForm (restrictedSemialgebraicForm T h A)).IsOrthogonalSum
              (F.mapForm (restrictedSemialgebraicForm T h B))
              (F.mapForm (restrictedSemialgebraicForm T h Z)) := by
            simpa only [F, inclusion_restrictedForm] using hz
          simp only [map_sub, FreeAbelianGroup.lift_apply_of]
          exact (sub_sub _ _ _).trans (sub_eq_zero.mpr
            (nativeWittClass_orthogonal _
              (nativeReflectOrthogonal F (semialgebraicExactInclusion T h).additive hz')))
      | opposite A B hz =>
          have hz' : (F.mapForm (restrictedSemialgebraicForm T h A)).IsOpposite
              (F.mapForm (restrictedSemialgebraicForm T h B)) := by
            simpa only [F, inclusion_restrictedForm] using hz
          simpa only [map_add, FreeAbelianGroup.lift_apply_of] using
            nativeWittClass_opposite _
              (nativeReflectOpposite F (semialgebraicExactInclusion T h).additive hz')
      | neutral A L hL =>
          simpa only [FreeAbelianGroup.lift_apply_of] using
            nativeWittClass_neutral _ ⟨restrictedLagrangian T h A L hL⟩)

theorem semialgebraicToNative_class {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : SemialgebraicForm T) :
    semialgebraicToNative T h (semialgebraicClass T A) =
      wittClass _ (restrictedSemialgebraicForm T h A) := rfl

theorem native_semialgebraic_left_inv {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (x : WittGroup (semialgebraicDuality T h)) :
    semialgebraicToNative T h (nativeToSemialgebraic T h x) = x := by
  have hh : (semialgebraicToNative T h).comp (nativeToSemialgebraic T h) =
      AddMonoidHom.id (WittGroup (semialgebraicDuality T h)) := by
    apply nativeWitt_hom_ext (semialgebraicDuality T h)
    intro A
    exact (congrArg (semialgebraicToNative T h) (nativeToSemialgebraic_class T h A)).trans
      ((semialgebraicToNative_class T h (ambientSemialgebraicForm T h A)).trans
        (congrArg (wittClass (semialgebraicDuality T h))
          ((semialgebraicFormEquiv T h).symm_apply_apply A)))
  exact DFunLike.congr_fun hh x

theorem semialgebraic_native_right_inv {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (x : SemialgebraicWittGroup T) :
    nativeToSemialgebraic T h (semialgebraicToNative T h x) = x := by
  have hh : (nativeToSemialgebraic T h).comp (semialgebraicToNative T h) =
      AddMonoidHom.id (SemialgebraicWittGroup T) := by
    apply semialgebraic_hom_ext T
    intro A
    exact (congrArg (nativeToSemialgebraic T h) (semialgebraicToNative_class T h A)).trans
      ((nativeToSemialgebraic_class T h (restrictedSemialgebraicForm T h A)).trans
        (congrArg (semialgebraicClass T)
          ((semialgebraicFormEquiv T h).apply_symm_apply A)))
  exact DFunLike.congr_fun hh x

/-- The actual restricted Witt presentation is additively equivalent to the
frozen semialgebraic quotient, with no change in neutral witnesses. -/
def semialgebraicWittEquiv {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    WittGroup (semialgebraicDuality T h) ≃+ SemialgebraicWittGroup T where
  toFun := nativeToSemialgebraic T h
  invFun := semialgebraicToNative T h
  map_add' := (nativeToSemialgebraic T h).map_add
  left_inv := native_semialgebraic_left_inv T h
  right_inv := semialgebraic_native_right_inv T h

/-- The equivalence sends actual native form classes to their frozen classes. -/
theorem semialgebraicWittEquiv_class {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : (semialgebraicDuality T h).Form) :
    semialgebraicWittEquiv T h (wittClass _ A) =
      semialgebraicClass T (ambientSemialgebraicForm T h A) := rfl

/-- The frozen comparison is exactly the native inclusion map under the
presentation equivalence. -/
theorem semialgebraicWittEquiv_comparison {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    (semialgebraicComparison T).comp (semialgebraicWittEquiv T h).toAddMonoidHom =
      nativeMapWittGroup (semialgebraicExactInclusion T h) := by
  apply nativeWitt_hom_ext (semialgebraicDuality T h)
  intro A
  rfl

/-- Transfer an exponent bound for the actual native inclusion to the exact
comparison fixed in the obligation. -/
theorem comparison_bound_of_native {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (q : ℕ)
    (hq : Submission.Lib.HS304FiniteAlgebra.HasExponentBound
      (nativeMapWittGroup (semialgebraicExactInclusion T h)) q) :
    Submission.Lib.HS304FiniteAlgebra.HasExponentBound (semialgebraicComparison T) q := by
  let e := semialgebraicWittEquiv T h
  have hc : ∀ x, semialgebraicComparison T (e x) =
      nativeMapWittGroup (semialgebraicExactInclusion T h) x :=
    DFunLike.congr_fun (semialgebraicWittEquiv_comparison T h)
  constructor
  · intro x hx
    have hz := hq.1 (e.symm x) (by rw [← hc, e.apply_symm_apply, hx])
    have hh := congrArg e hz
    simpa only [map_nsmul, map_zero, e.apply_symm_apply] using hh
  · intro y
    obtain ⟨x, hx⟩ := hq.2 y
    exact ⟨e x, (hc x).trans hx⟩

end
end Submission.Lib.HS304SemialgebraicWitt
