import Submission.Lib.SimplicialSections
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
open Submission.Lib.SimplicialSections
open scoped Simplicial

namespace Submission.Obl.Serre__finiteStrictFiberHomologyStep

noncomputable section

variable {E B : SSet.{0}} (p : E ⟶ B)

/-- The horizontal simplicial set of families parametrized by a fixed simplex. -/
abbrev row (n : ℕ) := (sectionBicomplexSet p).flip.obj (op ⦋n⦌)

def constantRow (n : ℕ) : E ⟶ row p n where
  app d := ↾fun e ↦ ⟨p.app d e, fst _ _ ≫ SSet.yonedaEquiv.symm e, by
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp]⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply FamilySimplex.ext
    · exact p.naturality_apply θ x
    · exact (fst _ _) ≫= (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm

private def insertZero (A : SSet.{0}) (n : ℕ) : A ⟶ A ⊗ Δ[n] :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))

def evalRow (n : ℕ) : row p n ⟶ E where
  app d := ↾fun f ↦ SSet.yonedaEquiv (insertZero _ n ≫ f.family)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro f
    exact (SSet.yonedaEquiv_naturality θ.unop (insertZero _ n ≫ f.family)).symm

private def contractParameter (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{0}) where
  app | ⟨⟨m⟩⟩ => ↾fun (s,t) ↦ SSet.stdSimplex.objMk {
    toFun j := if t j = 0 then 0 else s j
    monotone' := by
      intro a b h
      dsimp only
      split_ifs with ha hb hb
      · rfl
      · exact Fin.zero_le _
      · have ht := (SSet.stdSimplex.asOrderHom t).monotone h
        exact False.elim (ha (le_antisymm (ht.trans_eq hb) (Fin.zero_le _)))
      · exact (SSet.stdSimplex.asOrderHom s).monotone h }
  naturality _ _ _ := rfl

private def slideParameter {A : SSet.{0}} (n : ℕ) (t : A ⟶ Δ[1]) : A ⊗ Δ[n] ⟶ A ⊗ Δ[n] :=
  lift (fst _ _) (lift (snd _ _) (fst _ _ ≫ t) ≫ contractParameter n)

private theorem slideParameter_zero (A : SSet.{0}) (n : ℕ) :
    slideParameter (A := A) n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      fst _ _ ≫ insertZero _ n := rfl

private theorem slideParameter_one (A : SSet.{0}) (n : ℕ) :
    slideParameter (A := A) n (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) = 𝟙 _ := by
  apply NatTrans.ext
  funext ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.ext
  intro j
  rfl

private theorem map_eval_base (n : ℕ) {d : SimplexCategoryᵒᵖ} (s : (row p n).obj d) :
    p.app d ((evalRow p n).app d s) = s.base := by
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (p.app d (SSet.yonedaEquiv _)) = _
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Category.assoc, s.comm]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def rowHomotopy (n : ℕ) : SSet.Homotopy (evalRow p n ≫ constantRow p n) (𝟙 _) where
  h := {
    app d := ↾fun (s,t) ↦ ⟨s.base, slideParameter n (SSet.yonedaEquiv.symm t) ≫ s.family,
      by rw [Category.assoc, s.comm]; rfl⟩
    naturality d e θ := by
      apply ConcreteCategory.hom_ext
      rintro ⟨s,t⟩
      refine FamilySimplex.ext ?_ ?_
      · rfl
      change slideParameter n (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{0}).map θ t)) ≫ _ = _
      erw [← SSet.yonedaEquiv_symm_naturality_left θ.unop t]
      rfl }
  h₀ := by
    ext d s : 4
    apply FamilySimplex.ext (map_eval_base p n s).symm
    change slideParameter n (SSet.yonedaEquiv.symm _) ≫ s.family =
      fst _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
    rw [Equiv.symm_apply_apply]
    have h : SSet.yonedaEquiv.symm ((ι₀.app d s).2) = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective
      simp only [Equiv.apply_symm_apply]
      rfl
    change slideParameter n (SSet.yonedaEquiv.symm ((ι₀.app d s).2)) ≫ s.family = _
    rw [h, slideParameter_zero, Category.assoc]
  h₁ := by
    ext d s : 4
    refine FamilySimplex.ext ?_ ?_
    · rfl
    have h : SSet.yonedaEquiv.symm ((ι₁.app d s).2) = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
      apply SSet.yonedaEquiv.injective
      simp only [Equiv.apply_symm_apply]
      rfl
    change slideParameter n (SSet.yonedaEquiv.symm ((ι₁.app d s).2)) ≫ s.family = s.family
    rw [h, slideParameter_one, Category.id_comp]
  rel := by ext d ⟨⟨_,h⟩,_⟩ : 4; exact h.elim

theorem constantRow_iso (n : ℕ) (M : ModZ) (j : ℕ) :
    IsIso (SSet.homologyMap (constantRow p n) M j) := by
  refine ⟨SSet.homologyMap (evalRow p n) M j, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp]
    have h : constantRow p n ≫ evalRow p n = 𝟙 _ := by
      ext d x : 4
      exact SSet.yonedaEquiv.apply_symm_apply x
    rw [h, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, (rowHomotopy p n).congr_homologyMap, SSet.homologyMap_id]

end
end Submission.Obl.Serre__finiteStrictFiberHomologyStep

namespace Submission.Obl.Serre__finiteStrictFiberHomologyStep

noncomputable section

variable {E B : SSet.{0}} (p : E ⟶ B)

private abbrev rowFree : SimplicialObject (SimplicialObject ModZ) := (sectionBicomplexSet p).flip ⋙
  (SimplicialObject.whiskering _ _).obj (sigmaConst.obj (ModuleCat.of ℤ ℤ))

private abbrev H (j : ℕ) :=
  alternatingFaceMapComplex ModZ ⋙ HomologicalComplex.homologyFunctor ModZ (.down ℕ) j

private theorem face_iso (q j : ℕ) (i : Fin (q+2)) :
    IsIso ((H j).map ((rowFree p).δ i)) := by
  let δ := (sectionBicomplexSet p).flip.map (SimplexCategory.δ i).op
  change IsIso (SSet.homologyMap δ (ModuleCat.of ℤ ℤ) j)
  have w : constantRow p (q+1) ≫ δ = constantRow p q := by
    ext d x : 4
    rfl
  have := constantRow_iso p (q+1) (ModuleCat.of ℤ ℤ) j
  apply (isIso_comp_left_iff (SSet.homologyMap (constantRow p (q+1)) (ModuleCat.of ℤ ℤ) j) _).mp
  rw [← SSet.homologyMap_comp, w]
  exact constantRow_iso .. 

theorem positiveRows_zero (q j : ℕ) :
    IsZero (horizontalHomology ((verticalComplex p).X (q+1)) j) := by
  let a := (inclusionOfMooreComplexMap (rowFree p)).f (q+1)
  let δ := (rowFree p).δ (0 : Fin (q+1)).succ
  have w : a ≫ δ = 0 :=
    DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap q 0 (by simp)
  have h₁ : Mono ((H j).map a) :=
    (((DoldKan.splitMonoInclusionOfMooreComplexMap (rowFree p)).map
      (HomologicalComplex.eval _ _ (q+1))).map (H j)).mono
  have h₂ : IsIso ((H j).map δ) := face_iso p q j _
  apply IsZero.of_mono_eq_zero ((H j).map a)
  rw [← cancel_mono ((H j).map δ), ← Functor.map_comp, w, Functor.map_zero, zero_comp]

def zerothRow_homology (j : ℕ) :
    horizontalHomology ((verticalComplex p).X 0) j ≅ E.homology (ModuleCat.of ℤ ℤ) j := by
  have := constantRow_iso p 0 (ModuleCat.of ℤ ℤ) j
  have : IsIso (⊤ : Subobject ((rowFree p) _⦋0⦌)).arrow := inferInstance
  let e := asIso (⊤ : Subobject ((rowFree p) _⦋0⦌)).arrow
  exact (H j).mapIso e ≪≫
    (asIso (SSet.homologyMap (constantRow p 0) (ModuleCat.of ℤ ℤ) j)).symm

end
end Submission.Obl.Serre__finiteStrictFiberHomologyStep
