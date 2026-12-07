import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrier

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
noncomputable section

variable (C C' : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* C'] [Abelian C'] [HasDerivedCategory C']
  (D : Submission.Lib.HS304CategoricalForms.Biduality (BoundedFullCarrier C))
  (E : Submission.Lib.HS304CategoricalForms.Biduality (BoundedFullCarrier C'))
  (F : BidualityFunctor D E)

def boundedPlusMapFunctor : BoundedPlusCarrier C ⥤ BoundedPlusCarrier C' :=
  boundedPlusToFull C ⋙ F.functor ⋙ boundedFullToPlus C'

/-- Actual proper/open comparison transported through the strict bounded carriers. -/
def boundedPlusBidualityMap : BidualityFunctor (boundedPlusBiduality C D) (boundedPlusBiduality C' E) where
  functor := boundedPlusMapFunctor C C' D E F
  comparison := isoWhiskerLeft (boundedPlusToFull C).op
    (isoWhiskerRight F.comparison (boundedFullToPlus C'))
  coherent A := by
    change (boundedFullToPlus C').map
          (F.functor.map (D.evaluation.app ((boundedPlusToFull C).obj A))) ≫
        (boundedFullToPlus C').map
          (F.comparison.hom.app (op (D.obj ((boundedPlusToFull C).obj A)))) =
      (boundedFullToPlus C').map
          (E.evaluation.app (F.functor.obj ((boundedPlusToFull C).obj A))) ≫
        (boundedFullToPlus C').map
          (E.map (F.comparison.hom.app (op ((boundedPlusToFull C).obj A))))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (boundedFullToPlus C').map (F.coherent ((boundedPlusToFull C).obj A))

def boundedPlusMapUnderlying :
    boundedPlusMapFunctor C C' D E F ⋙ boundedPlusToFull C' ≅
      boundedPlusToFull C ⋙ F.functor := Iso.refl _

section Additive
variable [F.functor.Additive]
theorem boundedPlusMapAdditive : (boundedPlusMapFunctor C C' D E F).Additive := by
  letI := boundedPlusToFullAdditive C
  letI := boundedFullToPlusAdditive C'
  dsimp [boundedPlusMapFunctor]
  infer_instance
end Additive

section Scalar
variable [Linear ℝ C] [Linear ℝ C']
theorem boundedPlusMap_map_smul
    (hF : ∀ (A B : BoundedFullCarrier C) (r : ℝ) (f : A ⟶ B),
      F.functor.map (r • f) = r • F.functor.map f)
    (A B : BoundedPlusCarrier C) (r : ℝ) (f : A ⟶ B) :
    (boundedPlusMapFunctor C C' D E F).map (r • f) =
      r • (boundedPlusMapFunctor C C' D E F).map f := by
  letI := boundedPlusToFullLinear C
  letI := boundedFullToPlusLinear C'
  change (boundedFullToPlus C').map (F.functor.map ((boundedPlusToFull C).map (r • f))) =
    r • (boundedFullToPlus C').map (F.functor.map ((boundedPlusToFull C).map f))
  rw [(boundedPlusToFull C).map_smul, hF, (boundedFullToPlus C').map_smul]
end Scalar

variable [F.functor.CommShift ℤ]

@[instance_reducible] def boundedPlusMapCommShift :
    (boundedPlusMapFunctor C C' D E F).CommShift ℤ := by
  letI := boundedPlusToFullCommShift C
  letI := boundedPlusToFullCommShift C'
  letI : (boundedPlusToFull C').Full := (boundedPlusToFullFullyFaithful C').full
  letI : (boundedPlusToFull C').Faithful := (boundedPlusToFullFullyFaithful C').faithful
  exact Functor.CommShift.ofComp (boundedPlusMapUnderlying C C' D E F) ℤ

theorem boundedPlusMapUnderlying_commShift :
    letI := boundedPlusToFullCommShift C
    letI := boundedPlusToFullCommShift C'
    letI := boundedPlusMapCommShift C C' D E F
    NatTrans.CommShift (boundedPlusMapUnderlying C C' D E F).hom ℤ := by
  letI := boundedPlusToFullCommShift C
  letI := boundedPlusToFullCommShift C'
  letI : (boundedPlusToFull C').Full := (boundedPlusToFullFullyFaithful C').full
  letI : (boundedPlusToFull C').Faithful := (boundedPlusToFullFullyFaithful C').faithful
  exact Functor.CommShift.ofComp_compatibility (boundedPlusMapUnderlying C C' D E F) ℤ

theorem boundedPlusMap_triangulated [F.functor.IsTriangulated] :
    letI := boundedPlusMapCommShift C C' D E F
    (boundedPlusMapFunctor C C' D E F).IsTriangulated := by
  letI := boundedPlusToFullCommShift C
  letI := boundedPlusToFullCommShift C'
  letI := boundedPlusMapCommShift C C' D E F
  letI : (boundedPlusToFull C').Full := (boundedPlusToFullFullyFaithful C').full
  letI : (boundedPlusToFull C').Faithful := (boundedPlusToFullFullyFaithful C').faithful
  letI : (boundedPlusToFull C).IsTriangulated := boundedPlusToFull_triangulated C
  letI : (boundedPlusToFull C').IsTriangulated := boundedPlusToFull_triangulated C'
  letI : NatTrans.CommShift (boundedPlusMapUnderlying C C' D E F).hom ℤ :=
    boundedPlusMapUnderlying_commShift C C' D E F
  apply (Functor.isTriangulated_iff_comp_right (boundedPlusMapUnderlying C C' D E F)).mpr
  infer_instance


variable [D.functor.Additive] [D.functor.CommShift ℤ]
  [E.functor.Additive] [E.functor.CommShift ℤ]
  [NatTrans.CommShift F.comparison.hom ℤ]

set_option maxHeartbeats 1000000 in
/-- The transported comparison retains the precise original shift equation. -/
theorem boundedPlusMapComparison_commShift :
    letI := boundedPlusBidualityCommShift C D
    letI := boundedPlusBidualityCommShift C' E
    letI := boundedPlusMapCommShift C C' D E F
    letI : (boundedPlusBidualityMap C C' D E F).functor.CommShift ℤ :=
      boundedPlusMapCommShift C C' D E F
    NatTrans.CommShift (boundedPlusBidualityMap C C' D E F).comparison.hom ℤ := by
  let S := boundedPlusToFull C
  let S' := boundedPlusToFull C'
  let T := boundedPlusMapFunctor C C' D E F
  let D' := boundedPlusBiduality C D
  let E' := boundedPlusBiduality C' E
  letI := boundedPlusToFullCommShift C
  letI := boundedPlusToFullCommShift C'
  letI := boundedPlusBidualityCommShift C D
  letI := boundedPlusBidualityCommShift C' E
  letI := boundedPlusMapCommShift C C' D E F
  letI : (boundedPlusBidualityMap C C' D E F).functor.CommShift ℤ :=
    boundedPlusMapCommShift C C' D E F
  letI : S'.Faithful := (boundedPlusToFullFullyFaithful C').faithful
  let a : T ⋙ S' ≅ S ⋙ F.functor := boundedPlusMapUnderlying C C' D E F
  let d : D'.functor ⋙ S ≅ S.op ⋙ D.functor := boundedPlusBidualityComparison C D
  let e : E'.functor ⋙ S' ≅ S'.op ⋙ E.functor := boundedPlusBidualityComparison C' E
  letI : NatTrans.CommShift a.hom ℤ := boundedPlusMapUnderlying_commShift C C' D E F
  letI : NatTrans.CommShift d.hom ℤ := boundedPlusBidualityComparison_commShift C D
  letI : NatTrans.CommShift e.hom ℤ := boundedPlusBidualityComparison_commShift C' E
  letI := Submission.Obl.hs304_open_core_image_duality.oppositeCompositionShift S F.functor
  letI := Submission.Obl.hs304_open_core_image_duality.oppositeCompositionShift T S'
  let c₁ := Functor.associator D'.functor T S' ≪≫
    isoWhiskerLeft D'.functor a ≪≫ (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight d F.functor ≪≫ Functor.associator _ _ _
  let c₂ := isoWhiskerLeft S.op F.comparison
  let aop : (S ⋙ F.functor).op ≅ (T ⋙ S').op := NatIso.op a.symm
  letI : NatTrans.CommShift aop.hom ℤ :=
    CategoryTheory.Pretriangulated.Opposite.commShift_natTrans_op_int
      (F := T ⋙ S') (G := S ⋙ F.functor) a.hom
  let q₁ := (Functor.associator S.op F.functor.op E.functor).symm
  let q₂ := isoWhiskerRight (Functor.opComp S F.functor).symm E.functor
  let q₃ := isoWhiskerRight aop E.functor
  let q₄ := isoWhiskerRight (Functor.opComp T S') E.functor
  let q₅ := Functor.associator T.op S'.op E.functor
  let q₆ := isoWhiskerLeft T.op e.symm
  let q₇ := (Functor.associator T.op E'.functor S').symm
  letI : NatTrans.CommShift q₁.hom ℤ := by dsimp only [q₁]; infer_instance
  letI : NatTrans.CommShift q₂.hom ℤ :=
    NatTrans.CommShift.whiskerRight (Functor.opComp S F.functor).inv E.functor ℤ
  letI : NatTrans.CommShift q₃.hom ℤ :=
    NatTrans.CommShift.whiskerRight (F₁ := (S ⋙ F.functor).op)
      (F₂ := (T ⋙ S').op) aop.hom E.functor ℤ
  letI : NatTrans.CommShift q₄.hom ℤ :=
    NatTrans.CommShift.whiskerRight (Functor.opComp T S').hom E.functor ℤ
  letI : NatTrans.CommShift q₅.hom ℤ := by dsimp only [q₅]; infer_instance
  letI : NatTrans.CommShift q₆.hom ℤ :=
    NatTrans.CommShift.whiskerLeft (F₁ := T.op)
      (S'.op ⋙ E.functor) (E'.functor ⋙ S') e.inv ℤ
  letI : NatTrans.CommShift q₇.hom ℤ := by dsimp only [q₇]; infer_instance
  let p₂ := q₁ ≪≫ q₂
  letI : NatTrans.CommShift p₂.hom ℤ := NatTrans.CommShift.comp q₁.hom q₂.hom ℤ
  let p₃ := p₂ ≪≫ q₃
  letI : NatTrans.CommShift p₃.hom ℤ := NatTrans.CommShift.comp p₂.hom q₃.hom ℤ
  let p₄ := p₃ ≪≫ q₄
  letI : NatTrans.CommShift p₄.hom ℤ := NatTrans.CommShift.comp p₃.hom q₄.hom ℤ
  let p₅ := p₄ ≪≫ q₅
  letI : NatTrans.CommShift p₅.hom ℤ := NatTrans.CommShift.comp p₄.hom q₅.hom ℤ
  let p₆ := p₅ ≪≫ q₆
  letI : NatTrans.CommShift p₆.hom ℤ := NatTrans.CommShift.comp p₅.hom q₆.hom ℤ
  let c₃ := p₆ ≪≫ q₇
  letI : NatTrans.CommShift c₁.hom ℤ := by dsimp [c₁]; infer_instance
  letI : NatTrans.CommShift c₂.hom ℤ := by dsimp [c₂]; infer_instance
  letI : NatTrans.CommShift c₃.hom ℤ := NatTrans.CommShift.comp p₆.hom q₇.hom ℤ
  let c := c₁ ≪≫ c₂ ≪≫ c₃
  have hc : NatTrans.CommShift c.hom ℤ := by dsimp [c]; infer_instance
  refine NatTrans.CommShift.of_comp_faithful (G := S') (h := ?_)
  have heq : Functor.whiskerRight (boundedPlusBidualityMap C C' D E F).comparison.hom S' =
      c.hom := by
    ext A
    dsimp [c, c₁, c₂, c₃, p₆, p₅, p₄, p₃, p₂, q₁, q₂, q₃, q₄, q₅, q₆, q₇,
      aop, a, d, e, T, D', E', S, S', boundedPlusBidualityMap,
      boundedPlusMapFunctor, boundedPlusMapUnderlying, boundedPlusBidualityComparison]
    simp
    erw [E.functor.map_id]
    dsimp [boundedPlusToFull, boundedFullToPlus, boundedPlusBiduality]
    simp only [Category.comp_id]
  rw [heq]
  exact hc

end
end Submission.Obl.hs304_local_verdier_theory_exists
