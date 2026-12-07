-- Adapted from: here:o034
import Submission.Lib.SimplicialSections

/-! # Homology of the simplicial families of sections above base simplices -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial

namespace Submission.Lib.SimplicialSectionHomology

noncomputable section

variable {X Y : SSet.{0}}

private abbrev ends (X : SSet.{0}) := X ⊗ (Functor.const _).obj Bool

private def endsMap : (Functor.const SimplexCategoryᵒᵖ).obj Bool ⟶ (Δ[1] : SSet.{0}) where
  app d := ↾fun k ↦ SSet.stdSimplex.const 1 (Bool.rec (motive := fun _ ↦ Fin 2) 0 1 k) d
  naturality _ _ _ := rfl

private theorem monoEnds (X : SSet.{0}) : Mono (X ◁ endsMap) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  rintro ⟨a,r⟩ ⟨b,s⟩ h
  have h₁ : a = b := congrArg Prod.fst h
  cases h₁
  congr 1
  have h₂ := congrArg (fun (x : (X ⊗ Δ[1]).obj d) ↦
    (SSet.stdSimplex.objEquiv x.2).toOrderHom 0) h
  cases r <;> cases s
  · rfl
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h₂)
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h₂)
  · rfl

private def endsDesc (f g : X ⟶ Y) : ends X ⟶ Y where
  app d := ↾fun (x,k) ↦ Bool.rec (motive := fun _ ↦ Y.obj d) (f.app d x) (g.app d x) k
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, k⟩
    cases k
    · exact f.naturality_apply θ x
    · exact g.naturality_apply θ x

/-- A simplicial map lifting against all monomorphisms has a section and a cylinder
homotopy from the composite with that section to the identity. -/
theorem homotopySectionOfRLP (p : X ⟶ Y) (hp : (MorphismProperty.monomorphisms _).rlp p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 _ ∧ Nonempty (SSet.Homotopy (p ≫ s) (𝟙 X)) := by
  have := hp (initial.to Y) (by change Mono _; infer_instance)
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨initial.hom_ext ..⟩
  let s := sq.lift
  have hs : s ≫ p = 𝟙 _ := sq.fac_right
  have := hp (X ◁ endsMap) (monoEnds X)
  let b := endsDesc (p ≫ s) (𝟙 X)
  have w : CommSq b (X ◁ endsMap) p (fst _ _ ≫ p) := by
    constructor
    ext d z : 4
    obtain ⟨x,k⟩ := z
    cases k
    · exact congr($(hs).app d (p.app d x))
    · rfl
  refine ⟨s, hs, ⟨{ h := w.lift, h₀ := ?_, h₁ := ?_, rel := by ext d ⟨⟨_, h⟩, _⟩ : 4; exact h.elim }⟩⟩
  · ext d x : 4
    exact congr($(w.fac_left).app d (x, false))
  · ext d x : 4
    exact congr($(w.fac_left).app d (x, true))

theorem isIso_homologyMap_of_rlp (p : X ⟶ Y) (hp : (MorphismProperty.monomorphisms _).rlp p)
    (M : ModuleCat.{0} ℤ) (q : ℕ) : IsIso (SSet.homologyMap p M q) := by
  obtain ⟨s, hs, ⟨H⟩⟩ := homotopySectionOfRLP p hp
  refine ⟨SSet.homologyMap s M q, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, H.congr_homologyMap, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, hs, SSet.homologyMap_id]

end
end Submission.Lib.SimplicialSectionHomology

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.SimplicialSections
open scoped Simplicial

namespace Submission.Lib.SimplicialSectionHomology

noncomputable section

variable {E B : SSet.{0}} (p : E ⟶ B)

abbrev strictFiber (b : B _⦋0⦌) := ((Subcomplex.ofSimplex b).preimage p).toSSet

private theorem fiber_proj (b : B _⦋0⦌) :
    ((Subcomplex.ofSimplex b).preimage p).ι ≫ p = SSet.const b := by
  ext d x : 4
  obtain ⟨e, h⟩ := x
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff b _).1 h
  rw [Subsingleton.elim θ (d.unop.const _ 0)] at hθ
  exact hθ.symm

private def insertPoint (K : SSet.{0}) : K ⟶ Δ[0] ⊗ K :=
  lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)

private theorem snd_insertPoint (K : SSet.{0}) : snd Δ[0] K ≫ insertPoint K = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.stdSimplex.ext₀
  · rfl

/-- The families of sections above a vertex identify with its strict fiber. -/
def sectionAtVertexIso (b : B _⦋0⦌) :
    strictFiber p b ≅ (sectionDiagram p).obj (B.elementsMk _ b) := by
  let F := (Subcomplex.ofSimplex b).preimage p
  let f : F.toSSet ⟶ sections p (SSet.const (X := Δ[0]) b) :=
    sectionCurry p _ ⟨snd _ _ ≫ F.ι, by rw [Category.assoc, fiber_proj]; simp⟩
  have hf : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    constructor
    · intro x y h
      apply Subtype.ext
      have h' := congrArg (fun (z : (sections p (SSet.const (X := Δ[0]) b)).obj d) ↦
        SSet.yonedaEquiv (insertPoint _ ≫ z.val)) h
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x.val) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm y.val) at h'
      simpa using h'
    · intro z
      let s := insertPoint _ ≫ z.val
      let x := SSet.yonedaEquiv s
      have h : s ≫ p = SSet.const b := by rw [Category.assoc, z.property]; rfl
      have hx : p.app d x ∈ (Subcomplex.ofSimplex b).obj d := by
        refine (Subcomplex.mem_ofSimplex_obj_iff b _).2 ⟨d.unop.const _ 0, ?_⟩
        exact congr($(h.symm).app d (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      refine ⟨⟨x,hx⟩, Subtype.ext ?_⟩
      change snd _ _ ≫ SSet.yonedaEquiv.symm x = z.val
      dsimp only [x]
      rw [Equiv.symm_apply_apply]
      change snd _ _ ≫ insertPoint _ ≫ z.val = z.val
      rw [← Category.assoc, snd_insertPoint, Category.id_comp]
  change strictFiber p b ≅ sections p (SSet.yonedaEquiv.symm b)
  rw [SSet.yonedaEquiv_symm_zero]
  exact asIso f

private theorem vertexRestriction_iso (hp : modelCategoryQuillen.J.rlp p)
    {d : B.Elements} {b : B _⦋0⦌} (v : d ⟶ B.elementsMk _ b)
    (M : ModZ) (q : ℕ) : IsIso (SSet.homologyMap ((sectionDiagram p).map v) M q) := by
  apply isIso_homologyMap_of_rlp
  apply restrictSections_rlp _ hp (SSet.stdSimplex.map v.hom.unop)
    ((SSet.yonedaEquiv_symm_naturality_left _ _).trans (congrArg SSet.yonedaEquiv.symm v.map_val))
  have h : v.hom.unop = SimplexCategory.const _ _ (v.hom.unop.toOrderHom 0) := by
    ext j : 3
    have : j = 0 := Fin.ext (by change j.val = 0; have := j.isLt; change j.val < 0+1 at this; omega)
    rw [this]
    rfl
  rw [h]
  exact vertex_anodyne _

/-- The homology groups of the section spaces form a local coefficient system. -/
theorem sectionHomology_local (hp : modelCategoryQuillen.J.rlp p) (M : ModZ) (q : ℕ)
    {d e : B.Elements} (f : d ⟶ e) :
    IsIso (((sectionDiagram p) ⋙ SSet.homologyFunctor M q).map f) := by
  let θ := (SimplexCategory.const ⦋0⦌ e.obj.unop 0).op
  let v : e ⟶ B.elementsMk _ (B.map θ e.val) := ⟨θ,rfl⟩
  let D := sectionDiagram p ⋙ SSet.homologyFunctor M q
  have h₁ : IsIso (D.map v) := vertexRestriction_iso p hp v M q
  have h₂ : IsIso (D.map (f ≫ v)) := vertexRestriction_iso p hp (f ≫ v) M q
  rw [D.map_comp] at h₂
  exact (isIso_comp_right_iff _ _).mp h₂

end
end Submission.Lib.SimplicialSectionHomology

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet AlgebraicTopology
open Submission.Lib.SimplicialSections
open scoped Simplicial

namespace Submission.Lib.SimplicialSectionHomology

noncomputable section

variable {E B : SSet.{0}} (p : E ⟶ B)
abbrev Zcoeff := ModuleCat.of ℤ ℤ

private abbrev evalAt (d : SimplexCategoryᵒᵖ) := (evaluation SimplexCategoryᵒᵖ ModZ).obj d

private abbrev verticalFree := (sectionBicomplexSet p).flip ⋙
  (SimplicialObject.whiskering _ _).obj (sigmaConst.obj Zcoeff)

private abbrev unnormalized := (alternatingFaceMapComplex _).obj (verticalFree p)

private def evalChains (d : SimplexCategoryᵒᵖ) :
    (unnormalized p).asFunctor.obj d ≅ ((sectionBicomplexSet p).obj d).chainComplex Zcoeff :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso (evalAt d)).app (verticalFree p)

/-- Evaluating a complex of diagrams commutes with taking homology. -/
def evaluatedHomologyIso (J : Type) [Category J] (C : ChainComplex (J ⥤ ModZ) ℕ) (q : ℕ) :
    C.asFunctor ⋙ HomologicalComplex.homologyFunctor ModZ _ q ≅ C.homology q :=
  NatIso.ofComponents (fun d ↦ (C.sc q).mapHomologyIso ((evaluation J ModZ).obj d)) (by
    intro d e θ
    have h := (C.sc q).homologyMap_mapNatTrans ((evaluation J ModZ).map θ)
    exact (Iso.eq_comp_inv _).mp h)

private def evalChainsIso : (unnormalized p).asFunctor ≅
    sectionBicomplexSet p ⋙ (SSet.chainComplexFunctor _).obj Zcoeff :=
  NatIso.ofComponents (evalChains p) (fun f ↦ by ext i : 1; change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; erw [Category.id_comp, Category.comp_id]; rfl)

def columnHomologyIso (q : ℕ) :
    (verticalComplex p).homology q ≅ sectionBicomplexSet p ⋙ SSet.homologyFunctor Zcoeff q :=
  (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := verticalFree p)).toHomologyIso q ≪≫ (evaluatedHomologyIso _ (unnormalized p) q).symm ≪≫
    isoWhiskerRight (evalChainsIso p)
      (HomologicalComplex.homologyFunctor ModZ _ q)

private theorem preserves_homology_coproducts (I : Type) (M : ModZ) (q : ℕ) :
    PreservesColimitsOfShape (Discrete I) (SSet.homologyFunctor M q) := by
  have : PreservesColimitsOfShape (Discrete I) (alternatingFaceMapComplex ModZ) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun i ↦
      inferInstanceAs (PreservesColimitsOfShape _ ((evaluation _ ModZ).obj (op ⦋i⦌))))
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete I)
    ((SimplicialObject.whiskering (Type 0) ModZ).obj (sigmaConst.obj M) ⋙
      alternatingFaceMapComplex ModZ ⋙ HomologicalComplex.shortComplexFunctor ModZ (.down ℕ) q ⋙
      ShortComplex.homologyFunctor ModZ))

/-- Include the family over a fixed simplex in the full column. -/
def summand {d : SimplexCategoryᵒᵖ} (s : B.obj d) :
    (sectionDiagram p).obj (B.elementsMk d s) ⟶ (sectionBicomplexSet p).obj d where
  app _ := ↾fun f ↦ ⟨s, f.val, f.property⟩
  naturality _ _ _ := rfl

private def summandColimit (d : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk _ (fun s : B.obj d ↦ summand p s)) := by
  refine Cofan.IsColimit.mk _ (fun c ↦ {
    app v := ↾fun f ↦ (c.inj f.base).app v ⟨f.family,f.comm⟩
    naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _
      (fun f ↦ (c.inj f.base).naturality_apply θ ⟨f.family,f.comm⟩) }) ?_ ?_
  · intro c s
    rfl
  · intro c m hm
    ext v f : 4
    exact congr($(hm f.base).app v ⟨f.family,f.comm⟩)

private def summandHomologyColimit (d : SimplexCategoryᵒᵖ) (q : ℕ) :
    IsColimit (Cofan.mk _ (fun s : B.obj d ↦ SSet.homologyMap (summand p s) Zcoeff q)) := by
  have := preserves_homology_coproducts (B.obj d) Zcoeff q
  exact (isColimitMapCoconeCofanMkEquiv (SSet.homologyFunctor Zcoeff q) _ _)
    (isColimitOfPreserves _ (summandColimit p d))

set_option backward.isDefEq.respectTransparency false in
/-- A trivialization of the local coefficient system computes the vertical homology
as the ordinary simplicial chains of the base with those coefficients. -/
def verticalHomologyOfTrivialization (q : ℕ) (M : ModZ)
    (e : sectionDiagram p ⋙ SSet.homologyFunctor Zcoeff q ≅ (Functor.const _).obj M) :
    (verticalComplex p).homology q ≅ freeChains B M := by
  refine columnHomologyIso p q ≪≫ ?_
  let h d := summandHomologyColimit p d q
  let g (d : SimplexCategoryᵒᵖ) := Cofan.IsColimit.desc (h d) (fun s ↦ e.hom.app (B.elementsMk _ s) ≫
    Sigma.ι (fun _ : B.obj d ↦ M) s)
  let invg (d : SimplexCategoryᵒᵖ) : (∐ fun _ : B.obj d ↦ M) ⟶ ((sectionBicomplexSet p).obj d).homology Zcoeff q := Sigma.desc (fun s : B.obj d ↦ e.inv.app (B.elementsMk _ s) ≫
    SSet.homologyMap (summand p s) Zcoeff q)
  have fac d (s : B.obj d) : SSet.homologyMap (summand p s) Zcoeff q ≫ g d =
    e.hom.app (B.elementsMk _ s) ≫ Sigma.ι (fun _ : B.obj d ↦ M) s :=
    (h d).fac _ ⟨s⟩
  refine NatIso.ofComponents (fun d ↦ ⟨g d, invg d, ?_, ?_⟩) ?_
  · apply (h d).hom_ext
    intro ⟨s⟩
    change SSet.homologyMap (summand p s) _ _ ≫ g d ≫ invg d = _
    erw [← Category.assoc, fac, Category.assoc]
    simp [invg]
    rfl
  · apply Sigma.hom_ext
    intro s
    simp [invg, Category.assoc, fac]
  · intro d v θ
    apply (h d).hom_ext
    intro ⟨s⟩
    let t : B.elementsMk _ s ⟶ B.elementsMk _ (B.map θ s) := ⟨θ,rfl⟩
    have w : summand p s ≫ (sectionBicomplexSet p).map θ =
        (sectionDiagram p).map t ≫ summand p (B.map θ s) := rfl
    change SSet.homologyMap (summand p s) _ _ ≫
      SSet.homologyMap ((sectionBicomplexSet p).map θ) _ _ ≫ g v =
      SSet.homologyMap (summand p s) _ _ ≫ g d ≫ _
    rw [← Category.assoc, ← SSet.homologyMap_comp, w, SSet.homologyMap_comp,
      Category.assoc, fac, ← Category.assoc (SSet.homologyMap (summand p s) _ _), fac]
    have hn := e.hom.naturality t
    change SSet.homologyMap ((sectionDiagram p).map t) _ _ ≫ _ = _ ≫ 𝟙 _ at hn
    erw [Category.comp_id] at hn
    rw [← Category.assoc, hn, Category.assoc]
    congr 1
    change _ = Sigma.ι (fun _ : B.obj d ↦ M) s ≫ Sigma.desc (fun a ↦ 𝟙 M ≫ Sigma.ι (fun _ : B.obj v ↦ M) (B.map θ a))
    rw [Sigma.ι_comp_desc, Category.id_comp]

end
end Submission.Lib.SimplicialSectionHomology
