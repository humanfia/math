import Submission.Lib.CurvePicardDiagonal.Generators
import Submission.Lib.CurvePicardDiagonal.Diagonal
namespace Submission.Lib.CurvePicardDiagonal
open AlgebraicGeometry CategoryTheory MonoidalCategory Limits TopologicalSpace
open Scheme.IdealSheafData Submission.Lib.CurvePicard
noncomputable section
universe u
variable {S : Scheme.{u}}
theorem graph_diagonal_square (C T : Over S) (x : T ⟶ C) :
    IsPullback (pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm))
      x.left (C ◁ x).left (pullback.diagonal C.hom) := by
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · simp
  · simp
  · exact fun t => t.fst ≫ pullback.snd C.hom T.hom
  · intro t
    have h1 := congrArg (· ≫ pullback.fst C.hom C.hom) t.condition
    have h2 := congrArg (· ≫ pullback.snd C.hom C.hom) t.condition
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.whiskerLeft_left_fst, Over.whiskerLeft_left_snd,
        pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h1 h2
      simpa only [Category.assoc, pullback.lift_fst] using h2.trans h1.symm
    · simp
  · intro t
    simpa only [Category.assoc, Over.whiskerLeft_left_snd, pullback.diagonal_snd, Category.comp_id]
      using congrArg (· ≫ pullback.snd C.hom C.hom) t.condition
  · intro t l h₁ _
    simp [← h₁]
theorem support_point_ker {Z : Scheme.{u}} {k : Type u} [Field k] (p : Spec (.of k) ⟶ Z)
    [IsClosedImmersion p] :
    (p.ker.support : Set Z) = {p (IsLocalRing.closedPoint k)} := by
  rw [Scheme.Hom.support_ker, p.isClosedEmbedding.isClosed_range.closure_eq]
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact congrArg p (Subsingleton.elim y _)
  · rintro rfl
    exact ⟨_, rfl⟩
theorem stalkIdeal_ker_point {Z : Scheme.{u}} {k : Type u} [Field k] (p : Spec (.of k) ⟶ Z)
    [IsClosedImmersion p] : stalkIdeal p.ker (p (IsLocalRing.closedPoint k)) =
      IsLocalRing.maximalIdeal _ := by
  let φ := Scheme.stalkClosedPointTo p
  have h : IsPullback (Spec.map φ) (𝟙 _) (Z.fromSpecStalk _) p :=
    IsPullback.of_vert_isIso_mono ⟨(Scheme.Spec_stalkClosedPointTo_fromSpecStalk p).trans
      (Category.id_comp _).symm⟩
  rw [stalkIdeal, ker_comap_of_isPullback h, specIdeal_ker]
  exact IsLocalRing.ker_eq_maximalIdeal _ ((ConcreteCategory.bijective_of_isIso
    (stalkClosedPointIso (.of k)).hom).surjective.comp (p.stalkMap_surjective _))
/-- Restrict effective equations to a regular integral curve. If their ideal
restricts to the ideal of a reduced rational point, the class is [point]. -/
theorem pull_eq_pointClass {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z]
    [IsLocallyNoetherian Z] [NoetherianSpace Z] {k : Type u} [Field k]
    (E : EffectiveEquations Y) (f : Z ⟶ Y) (I : Y.IdealSheafData)
    (hE : ∀ y, stalkIdeal I y = Ideal.span {Y.presheaf.germ _ y (E.mem y) (E.sectionAt y)})
    (p : Spec (.of k) ⟶ Z) [IsClosedImmersion p] (hp : I.comap f = p.ker)
    (v : CurveDivisors.Point Z) (hv : p (IsLocalRing.closedPoint k) = v.val)
    (hd : ∀ z : CurveDivisors.Point Z, IsDiscreteValuationRing (Z.presheaf.stalk z.val)) :
    Picard.pull f E.lineClass = CurveDivisors.lineClass hd (.ofAdd (Finsupp.single v 1)) := by
  classical
  let a (z : Z) := f.stalkMap z (Y.presheaf.germ _ _ (E.mem (f z)) (E.sectionAt (f z)))
  have ha (z : Z) : stalkIdeal p.ker z = Ideal.span {a z} := by
    rw [← hp, stalkIdeal_comap, hE, Ideal.map_span, Set.image_singleton]
  have hu (z : Z) (hz : z ≠ v.val) : IsUnit (a z) := by
    apply (Ideal.span_singleton_eq_top).mp
    rw [← ha]
    apply stalkIdeal_eq_top
    change z ∉ (p.ker.support : Set _)
    rwa [support_point_ker, hv]
  apply E.pull_eq_lineClass f hd
  · exact Scheme.algebraMap_functionField_ne_zero (hu _ v.property.symm).ne_zero
  · intro w
    have := hd w
    change Z.ord (algebraMap (Z.presheaf.stalk w.val) Z.functionField (a w.val)) w.val =
      Finsupp.single v 1 w
    by_cases hw : v = w
    · subst w
      rw [Finsupp.single_eq_same]
      apply Scheme.ord_algebraMap_irreducible
      apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
      have hm := stalkIdeal_ker_point p
      rw [hv] at hm
      exact hm.symm.trans (ha _)
    · rw [Finsupp.single_eq_of_ne (Ne.symm hw)]
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit (hu w.val (fun h => hw (Subtype.ext h.symm)))
variable (C : Over S) [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom]
variable {k : Type u} [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ C)
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsAlgClosed k] in
theorem ker_diagonal_on_fiber :
    (pullback.diagonal C.hom).ker.comap (C ◁ x).left = (fiberPointEquiv C t x).val.ker :=
  ker_comap_of_isPullback (graph_diagonal_square C _ x)
include x in
theorem diagonal_support_proper [IsIntegral (C ⊗ C).left] :
    genericPoint (C ⊗ C).left ∉ (pullback.diagonal C.hom).ker.support := by
  let p := (fiberPointEquiv C t x).val
  have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id (pullback.snd C.hom t) p
    (fiberPointEquiv C t x).property
  let Z := pullback C.hom t
  have : IsIntegral Z := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
  let z := genericPoint Z
  have h : z ∉ p.ker.support := by
    change z ∉ (p.ker.support : Set _)
    rw [support_point_ker]
    exact Ne.symm (pointsEquiv C t x).property
  intro H
  apply h
  rw [show p.ker = _ from (ker_diagonal_on_fiber C t x).symm, support_comap]
  exact ((genericPoint_spec _).specializes (Set.mem_univ ((C ◁ x).left z))).mem_closed
    (pullback.diagonal C.hom).ker.support.isClosed H
theorem pointClass_of_equations [IsIntegral (C ⊗ C).left] (E : EffectiveEquations (C ⊗ C).left)
    (hE : ∀ y, stalkIdeal (pullback.diagonal C.hom).ker y =
      Ideal.span {(C ⊗ C).left.presheaf.germ _ y (E.mem y) (E.sectionAt y)}) :
    IsPointClass C E.lineClass := by
  classical
  intro k _ _ t x
  let Z := pullback C.hom t
  have : IsIntegral Z := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
  have : Smooth (pullback.snd C.hom t) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd C.hom t)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (pullback.snd C.hom t)
  have : AlgebraicGeometry.IsNoetherian Z := {}
  let f : Z ⟶ (C ⊗ C).left := (C ◁ x).left
  let p := (fiberPointEquiv C t x).val
  have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id (pullback.snd C.hom t) p
    (fiberPointEquiv C t x).property
  let hd := dvr_curve_point (pullback.snd C.hom t)
  change Picard.pull f E.lineClass = CurveDivisors.lineClass hd
    (.ofAdd ((Finsupp.domCongr (M := ℤ) (pointsEquiv C t)) (Finsupp.single x 1)))
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  exact pull_eq_pointClass E f _ hE p (ker_diagonal_on_fiber C t x) _ rfl hd
end
end Submission.Lib.CurvePicardDiagonal
