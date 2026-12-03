-- Adapted from this LOT tree, obligation o252, session x1228, branch x1228
-- at b2da1101; original endpoint and finite-chain assembly.
-- The displayed support presentations are those of the accepted
-- HS304SupportedWittStages. Generic quotient maps follow the presentation
-- methods of HS304SemialgebraicWitt; the actual comparisons are retained.
import Submission.Lib.HS304SupportedWittStages

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SupportedWittStages Submission.Lib.HS304CharacterLattice

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

section Presentation

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  (D : Duality C) (S : ObjectProperty C)

/-- A supported quotient homomorphism is determined by its actual form classes. -/
private theorem endpointSupportedHomExt {G : Type*} [AddCommGroup G]
    (f g : WittIn D S →+ G) (h : ∀ A, f (classIn D S A) = g (classIn D S A)) : f = g := by
  have hh : f.comp (QuotientAddGroup.mk' (relationsIn D S)) =
      g.comp (QuotientAddGroup.mk' (relationsIn D S)) := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (relationsIn D S) x
  exact DFunLike.congr_fun hh x

/-- If every object is allowed, the native forms map to the supported presentation. -/
def allObjectsWitt (hS : ∀ A, S A) : WittGroup D →+ WittIn D S :=
  QuotientAddGroup.lift (wittRelations D)
    (FreeAbelianGroup.lift (fun A : D.Form => classIn D S ⟨A, hS A.obj⟩)) (by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift (fun A : D.Form => classIn D S ⟨A, hS A.obj⟩) r = 0
      cases hr with
      | isometry A B e =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero D S _ (RelationIn.isometry ⟨A, hS A.obj⟩ ⟨B, hS B.obj⟩ e)
      | orthogonal A B E he =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero D S _ (RelationIn.orthogonal ⟨A, hS A.obj⟩
              ⟨B, hS B.obj⟩ ⟨E, hS E.obj⟩ he)
      | opposite A B he =>
          simpa only [map_add, FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero D S _ (RelationIn.opposite ⟨A, hS A.obj⟩ ⟨B, hS B.obj⟩ he)
      | neutral A he =>
          obtain ⟨L⟩ := he
          simpa only [FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero D S _ (RelationIn.neutral ⟨A, hS A.obj⟩ L (hS L.obj)))

/-- Forgetting a redundant object property is an integral equivalence. -/
def allObjectsEquiv (hS : ∀ A, S A) : WittIn D S ≃+ WittGroup D :=
  { forgetWitt D S with
    invFun := allObjectsWitt D S hS
    left_inv := fun x => by
      have h : (allObjectsWitt D S hS).comp (forgetWitt D S) = AddMonoidHom.id _ := by
        apply endpointSupportedHomExt
        intro A
        rfl
      exact DFunLike.congr_fun h x
    right_inv := fun x => by
      have h : (forgetWitt D S).comp (allObjectsWitt D S hS) = AddMonoidHom.id _ := by
        apply nativeWitt_hom_ext
        intro A
        rfl
      exact DFunLike.congr_fun h x }

end Presentation

-- Adapted from o194/x1018, HemisphereCover.hemisphere_cover, in
-- Submission/Obl/hs304_geometric_pole_rows/HemisphereCover.lean.
/-- The initial ordered hemisphere stage is the whole literal sphere. -/
theorem stage_zero (d : ℕ) : stage d 0 = Set.univ := by
  ext x
  simp only [stage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨fun i hi => (Nat.not_lt_zero _ hi).elim, ?_⟩
  by_cases h : ∃ i : Fin (d + 1), 0 < x.val i
  · obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨i, Nat.zero_le _, hi⟩
  · right
    have hnonpos : ∀ i, x.val i ≤ 0 := by simpa only [not_exists, not_lt] using h
    have hne : x.val ≠ 0 := by
      intro he
      have hn : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      rw [he, norm_zero] at hn
      norm_num at hn
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
      by_contra! hz
      apply hne
      ext i
      exact hz i
    exact Finset.sum_neg' (fun i _ => hnonpos i)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hnonpos i) hi⟩

/-- The whole compact sphere is a support bound for every ambient object. -/
theorem support_stage_zero (d : ℕ) (A : TestCategory (TestSpace.sphere d).top) :
    CompactSupportIn (stage d 0) A.obj := by
  let : CompactSpace (TestSpace.sphere d).top := by
    change CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    infer_instance
  rw [stage_zero]
  refine ⟨Set.univ, isCompact_univ, Set.Subset.rfl, ?_⟩
  intro x hx
  exact (hx (Set.mem_univ x)).elim

section Endpoint

variable {j : ℕ} (T : Geometry j)

private abbrev endpointProperty (s : Bool) :=
  nativeProperty (2 * j + 3) s (stage (2 * j + 3) 0)

private abbrev endpointDuality := degreeDuality T 0 (TestSpace.sphere (2 * j + 3))

private def toSemialgebraicForm (A : FormIn (endpointDuality T) (endpointProperty true)) :
    SemialgebraicForm T := ⟨A.val, A.property.1⟩

private def fromSemialgebraicForm (A : SemialgebraicForm T) :
    FormIn (endpointDuality T) (endpointProperty true) :=
  ⟨A.val, A.property, support_stage_zero _ A.val.obj⟩

private def sourceToSemialgebraic :
    WittIn (endpointDuality T) (endpointProperty true) →+ SemialgebraicWittGroup T :=
  QuotientAddGroup.lift (relationsIn (endpointDuality T) (endpointProperty true))
    (FreeAbelianGroup.lift (fun A => semialgebraicClass T (toSemialgebraicForm T A))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift (fun A => semialgebraicClass T (toSemialgebraicForm T A)) r = 0
      cases hr with
      | isometry A B e =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _
              (SemialgebraicRelation.isometry (toSemialgebraicForm T A) (toSemialgebraicForm T B) e)
      | orthogonal A B E he =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _ (SemialgebraicRelation.orthogonal
              (toSemialgebraicForm T A) (toSemialgebraicForm T B) (toSemialgebraicForm T E) he)
      | opposite A B he =>
          simpa only [map_add, FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _
              (SemialgebraicRelation.opposite (toSemialgebraicForm T A) (toSemialgebraicForm T B) he)
      | neutral A L hL =>
          simpa only [FreeAbelianGroup.lift_apply_of, semialgebraicClass] using
            semialgebraicRelation_zero T _ (SemialgebraicRelation.neutral
              (toSemialgebraicForm T A) L hL.1))

private def semialgebraicToSource :
    SemialgebraicWittGroup T →+ WittIn (endpointDuality T) (endpointProperty true) :=
  QuotientAddGroup.lift (semialgebraicRelations T)
    (FreeAbelianGroup.lift (fun A => classIn _ _ (fromSemialgebraicForm T A))) (by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change FreeAbelianGroup.lift (fun A => classIn _ _ (fromSemialgebraicForm T A)) r = 0
      cases hr with
      | isometry A B e =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero _ _ _
              (RelationIn.isometry (fromSemialgebraicForm T A) (fromSemialgebraicForm T B) e)
      | orthogonal A B E he =>
          simpa only [map_sub, FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero _ _ _ (RelationIn.orthogonal (fromSemialgebraicForm T A)
              (fromSemialgebraicForm T B) (fromSemialgebraicForm T E) he)
      | opposite A B he =>
          simpa only [map_add, FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero _ _ _
              (RelationIn.opposite (fromSemialgebraicForm T A) (fromSemialgebraicForm T B) he)
      | neutral A L hL =>
          simpa only [FreeAbelianGroup.lift_apply_of, classIn] using
            relationIn_zero _ _ _ (RelationIn.neutral (fromSemialgebraicForm T A) L
              ⟨hL, support_stage_zero _ L.obj⟩))

/-- The supported semialgebraic presentation at stage zero is the frozen one. -/
def endpointSourceEquiv :
    (supportedComparison T (2 * j + 3) 0 (stage (2 * j + 3) 0)).source ≃+
      SemialgebraicWittGroup T :=
  { sourceToSemialgebraic T with
    invFun := semialgebraicToSource T
    left_inv := fun x => by
      have h : (semialgebraicToSource T).comp (sourceToSemialgebraic T) = AddMonoidHom.id _ := by
        apply endpointSupportedHomExt
        intro A
        rfl
      exact DFunLike.congr_fun h x
    right_inv := fun x => by
      have h : (sourceToSemialgebraic T).comp (semialgebraicToSource T) = AddMonoidHom.id _ := by
        apply semialgebraic_hom_ext
        intro A
        rfl
      exact DFunLike.congr_fun h x }

/-- The supported continuous presentation at stage zero is the frozen one. -/
def endpointTargetEquiv :
    (supportedComparison T (2 * j + 3) 0 (stage (2 * j + 3) 0)).target ≃+ sphereGroup T :=
  allObjectsEquiv _ _ (fun A => ⟨A.property, support_stage_zero _ A⟩)

theorem endpoint_comparison (x :
    (supportedComparison T (2 * j + 3) 0 (stage (2 * j + 3) 0)).source) :
    semialgebraicComparison T (endpointSourceEquiv T x) =
      endpointTargetEquiv T
        ((supportedComparison T (2 * j + 3) 0 (stage (2 * j + 3) 0)).map x) := by
  have h : (semialgebraicComparison T).comp (endpointSourceEquiv T).toAddMonoidHom =
      (endpointTargetEquiv T).toAddMonoidHom.comp
        (supportedComparison T (2 * j + 3) 0 (stage (2 * j + 3) 0)).map := by
    apply endpointSupportedHomExt
    intro A
    rfl
  exact DFunLike.congr_fun h x

end Endpoint
end
end Submission.Obl.hs304_reduced_stage_chain

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SupportedWittStages
open Submission.Lib.HS304CharacterLattice

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

universe u

/-- Forgetting the kernel of a map to a zero group is an additive equivalence. -/
def kernelForget {A P : Type u} [AddCommGroup A] [AddCommGroup P] [Subsingleton P]
    (f : A →+ P) : f.ker ≃+ A :=
  AddEquiv.ofBijective f.ker.subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x, Subsingleton.elim _ _⟩, rfl⟩⟩

/-- The fixed reduced degree-zero stage has the exact frozen endpoint. -/
theorem reduced_endpoint {j : ℕ} (T : Geometry j)
    (h0 : Subsingleton (testWittGroup T TestSpace.point)) :
    ∃ (a : (reducedStage T (2 * j + 3) 0).source ≃+ SemialgebraicWittGroup T)
      (b : (reducedStage T (2 * j + 3) 0).target ≃+ sphereGroup T),
      ∀ x, semialgebraicComparison T (a x) = b ((reducedStage T (2 * j + 3) 0).map x) := by
  let : Subsingleton (WittGroup (degreeDuality T 0 TestSpace.point)) := h0
  let c := supportedComparison T (2 * j + 3) 0 (stage (2 * j + 3) 0)
  let p := augmentation T (2 * j + 3) 0 (stage (2 * j + 3) 0)
  refine ⟨(kernelForget (p.comp c.map)).trans (endpointSourceEquiv T),
    (kernelForget p).trans (endpointTargetEquiv T), ?_⟩
  intro x
  exact endpoint_comparison T x.val

end
end Submission.Obl.hs304_reduced_stage_chain
