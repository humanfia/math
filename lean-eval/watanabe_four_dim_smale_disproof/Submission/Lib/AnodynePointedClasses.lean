-- Adapted from: here:o030
-- Session x0103, branch x0061, Lifting.lean at ebe53ab.
import Submission.Lib.PointedEx

/-! # Pointed homotopy classes and anodyne extensions between Kan complexes -/

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace Submission.Lib.AnodynePointedClasses

open Submission.Lib.SimplicialConnectedCover

universe u
variable {A B K L X Y : SSet.{u}}

/-- An anodyne extension allows any map to a Kan complex to be extended. -/
theorem extendKan {i : A ⟶ B} (hi : anodyneExtensions i) [KanComplex X] (f : A ⟶ X) :
    ∃ g : B ⟶ X, i ≫ g = f := by
  have : HasLiftingProperty i (terminal.from X) :=
    hi _ ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs (KanComplex X)))
  let sq : CommSq f i (terminal.from X) (terminal.from B) := ⟨Subsingleton.elim ..⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- A family of extensions can be prescribed along a monomorphism of parameter spaces. -/
theorem extendRectangle {i : A ⟶ B} {j : K ⟶ L} (hi : anodyneExtensions i) [Mono j]
    [KanComplex X] (f : A ⊗ L ⟶ X) (g : B ⊗ K ⟶ X)
    (h : i ▷ K ≫ g = A ◁ j ≫ f) :
    ∃ F : B ⊗ L ⟶ X, i ▷ L ≫ F = f ∧ B ◁ j ≫ F = g := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) i j
  obtain ⟨F, hF⟩ := extendKan (anodyneExtensions_pushoutObjObjι' sq hi)
    (sq.isPushout.desc g f h)
  refine ⟨F, ?_, ?_⟩
  · simpa using sq.inr ≫= hF
  · simpa using sq.inl ≫= hF

/-- A simplex in the boundary of the interval has a single vertex value. -/
theorem intervalBoundary_eq {m : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj m)
    (a b : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom t.val a = stdSimplex.asOrderHom t.val b := by
  obtain ⟨⟨m⟩⟩ := m
  obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range t.val).mp t.property
  have ha : stdSimplex.asOrderHom t.val a ≠ i := fun h ↦ hi ⟨a, h⟩
  have hb : stdSimplex.asOrderHom t.val b ≠ i := fun h ↦ hi ⟨b, h⟩
  omega

/-- The map on the two ends of a cylinder given by two endpoint values. -/
noncomputable def ends (f g : X ⟶ Y) : X ⊗ (∂Δ[1] : SSet.{u}) ⟶ Y where
  app m := ↾fun z ↦ if stdSimplex.asOrderHom z.2.val 0 = 0 then f.app m z.1 else g.app m z.1
  naturality {m k} θ := by
    ext ⟨x,t⟩
    change (if stdSimplex.asOrderHom t.val (θ.unop 0) = 0 then f.app k (X.map θ x) else g.app k (X.map θ x)) =
      Y.map θ (if stdSimplex.asOrderHom t.val 0 = 0 then f.app m x else g.app m x)
    rw [intervalBoundary_eq t _ 0]
    split <;> simp

/-- If an anodyne extension has fibrant source and target, it is a simplicial
deformation retract, with the deformation stationary on the whole source. -/
theorem deformation_of_anodyne {i : X ⟶ Y} (hi : anodyneExtensions i)
    [KanComplex X] [KanComplex Y] :
    ∃ (r : Y ⟶ X) (H : Y ⊗ Δ[1] ⟶ Y),
      i ≫ r = 𝟙 X ∧ ι₀ ≫ H = r ≫ i ∧ ι₁ ≫ H = 𝟙 Y ∧ i ▷ _ ≫ H = fst _ _ ≫ i := by
  obtain ⟨r, hr⟩ := extendKan hi (𝟙 X)
  obtain ⟨H, hH, he⟩ := extendRectangle (j := ∂Δ[1].ι) hi
    (fst _ _ ≫ i) (ends (r ≫ i) (𝟙 _)) (by
      ext m ⟨x,t⟩
      change (if stdSimplex.asOrderHom t.val 0 = 0 then i.app _ (r.app _ (i.app _ x)) else i.app _ x) = i.app _ x
      rw [show r.app _ (i.app _ x) = x from congr($(hr).app m x)]
      simp)
  refine ⟨r, H, hr, ?_, ?_, hH⟩
  · ext m x
    exact congr($(he).app m (x, (boundary.ι 1).app m (stdSimplex.objMk (OrderHom.const _ 0))))
  · ext m x
    exact congr($(he).app m (x, (boundary.ι 0).app m (stdSimplex.objMk (OrderHom.const _ 0))))

/-- A simplicial deformation retract induces equivalences on all pointed classes
at vertices of the retract. -/
noncomputable def classesOfDeformation (i : X ⟶ Y) (r : Y ⟶ X)
    (H : Y ⊗ Δ[1] ⟶ Y) (hr : i ≫ r = 𝟙 X)
    (h₀ : ι₀ ≫ H = r ≫ i) (h₁ : ι₁ ≫ H = 𝟙 Y)
    (hrel : i ▷ _ ≫ H = fst _ _ ≫ i) (v : X _⦋0⦌) (n : ℕ) :
    pointedClasses v n ≃ pointedClasses (i.app _ v) n where
  toFun := PointedEx.mapClasses i v n
  invFun a := a.postcomp (RelativeMorphism.ofSimplex₀ r _ v (congr($(hr).app _ v))) (by simp)
  left_inv := by
    rintro ⟨a⟩
    apply congrArg (Quot.mk _)
    apply RelativeMorphism.ext
    change (a.map ≫ i) ≫ r = a.map
    simp [hr]
  right_inv := by
    rintro ⟨b⟩
    apply RelativeMorphism.Homotopy.eq
    refine { h := b.map ▷ _ ≫ H
             h₀ := ?_
             h₁ := ?_
             rel := ?_ }
    · change ι₀ ≫ b.map ▷ _ ≫ H = (b.map ≫ r) ≫ i
      rw [ι₀_comp_assoc, h₀, Category.assoc]
    · rw [ι₁_comp_assoc, h₁, Category.comp_id]
    · rw [← comp_whiskerRight_assoc, b.comm]
      simp only [Subcomplex.ofSimplex_ι]
      rw [← const_comp, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hrel]
      simp

/-- Postcomposition with an anodyne inclusion between Kan complexes is bijective
on pointed homotopy classes at any vertex of its domain. -/
theorem mapClasses_bijective_of_anodyne (i : X ⟶ Y) (hi : anodyneExtensions i)
    [KanComplex X] [KanComplex Y] (v : X _⦋0⦌) (n : ℕ) :
    Function.Bijective (PointedEx.mapClasses i v n) := by
  obtain ⟨r, H, hr, h₀, h₁, hrel⟩ := deformation_of_anodyne hi
  exact (classesOfDeformation i r H hr h₀ h₁ hrel v n).bijective

end Submission.Lib.AnodynePointedClasses
