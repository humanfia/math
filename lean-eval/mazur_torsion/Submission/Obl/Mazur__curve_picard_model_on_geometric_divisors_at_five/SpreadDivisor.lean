import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SpreadLine
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart.AffineOpen
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
open Submission.Lib.CurvePicard FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A T k : Type u} [CommRing R] [CommRing A] [CommRing T] [Field k]
    [Algebra R A] [Algebra R T] [Algebra R k] {C Y : Over (Spec (.of R))}
    [IsProper C.hom] [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
    (W : AffineOpen C A) (P : PencilCover C.hom)
    (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
    (hw : Set.range W.j ⊆ (P.l.U : Set C.left))
include hw in
theorem spread_support (e : Frames (C ⊗ affineTest R T).left) (ns : ∀ x, NonspecialAt (testCover P T) e⁻¹ 1 x)
    (s : sections e⁻¹ ⊤) (b : affineTest R k ⟶ affineTest R T) (p : Point R (powers a n) k)
    (hp : (SectionIdeal.ideal s).comap (C ◁ b).left = W.ideal p) :
    W.LineSpread (n := n) P hu hf (QuotientGroup.mk e) b := by
  let I := SectionIdeal.ideal s
  have hx := W.supportOpen_mem I b (hp.symm ▸ W.support_ideal p)
  obtain ⟨B,_,_,i,hi,v,hv,hU⟩ := affine_neighborhood b (W.supportOpen I) hx
  let f := (C ◁ i).left
  let s' := SectionIdeal.pullDual s f
  have hI : SectionIdeal.ideal s' = I.comap f := (SectionIdeal.ideal_pull s f).symm
  have hs : ((SectionIdeal.ideal s').support : Set _) ⊆ Set.range (W.intoCurve B) := by
    rw [hI]
    exact W.support_over_open I i hU
  rw [← hv]
  apply LineSpread.comp P W hu hf _ i v
  apply W.spread_basis P hu hf hw (pullFrames f e) (test_nonspecial_pull P e ns i) s' hs v p
  rw [hI,← Scheme.IdealSheafData.comap_comp]
  change I.comap ((C ◁ v).left ≫ (C ◁ i).left) = _
  rw [← Over.comp_left,← whiskerLeft_comp,hv]
  exact hp
variable (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C) (hm : W.AvoidsMark c)
include hw hm in
theorem spread_nonspecial (e : Frames (C ⊗ affineTest R T).left)
    (ns : ∀ x, NonspecialAt (testCover P T) e⁻¹ 1 x)
    (b : affineTest R k ⟶ affineTest R T) (p : Point R (powers a n) k) (hn : W.nonspecialOpen P hu hf p = ⊤)
    (he : Picard.pull (C ◁ b).left (QuotientGroup.mk e) = W.lineClass hu hf p) :
    W.LineSpread (n := n) P hu hf (QuotientGroup.mk e) b := by
  obtain ⟨g,rfl⟩ := testMap_surjective b
  let := g.toRingHom.toAlgebra
  let f := (C ◁ testMap g).left
  let H : IsPullback f (PicardDescent.proj C (affineTest R k)) (PicardDescent.proj C (affineTest R T)) (baseMap T k) :=
    (PicardDescent.whisker_square C (testMap g)).flip
  obtain ⟨s,hs⟩ := SectionIdeal.exists_generating_fiber H (testCover P T) e ns
  apply W.spread_support P hu hf hw e ns s (testMap g) p
  rw [SectionIdeal.ideal_pull,← SectionIdeal.ideal_canonical (W.ideal p) (W.isCartier hu hf p)]
  exact SectionIdeal.ideal_eq_of_generates _ _ hs (W.chart_generates P hu hf c hm p hn) he
include hw hm in
theorem spread_affine (L : Picard.Group (C ⊗ affineTest R T).left)
    (b : affineTest R k ⟶ affineTest R T) (p : Point R (powers a n) k) (hn : W.nonspecialOpen P hu hf p = ⊤)
    (he : Picard.pull (C ◁ b).left L = W.lineClass hu hf p) :
    W.LineSpread (n := n) P hu hf L b := by
  obtain ⟨e,rfl⟩ := QuotientGroup.mk'_surjective _ L
  obtain ⟨g,rfl⟩ := testMap_surjective b
  let U : (Spec (.of T)).Opens := ⟨_,isOpen_nonspecialAt (testCover P T) e⁻¹ 1⟩
  have he' : QuotientGroup.mk (W.dualFrames hu hf p) = Picard.pull (C ◁ testMap g).left (QuotientGroup.mk e⁻¹) := by
    change (W.lineClass hu hf p)⁻¹ = Picard.pull _ (QuotientGroup.mk e : Picard.Group _)⁻¹
    rw [map_inv]
    exact congrArg Inv.inv he.symm
  have hx : (testMap g).left (IsLocalRing.closedPoint k) ∈ U :=
    (nonspecial_test_change P g e⁻¹ he' 1 _).mp
      (show IsLocalRing.closedPoint k ∈ W.nonspecialOpen P hu hf p from hn.symm ▸ Opens.mem_top _)
  obtain ⟨B,_,_,i,hi,v,hv,hU⟩ := affine_neighborhood (testMap g) U hx
  obtain ⟨r,rfl⟩ := testMap_surjective i
  let f := (C ◁ testMap r).left
  have ns (x) : NonspecialAt (testCover P B) (pullFrames f e)⁻¹ 1 x := by
    apply (nonspecial_test_change P r e⁻¹ _ 1 x).mpr (hU ⟨x,rfl⟩)
    exact (map_inv (Picard.pull f) (QuotientGroup.mk e)).symm
  rw [← hv]
  apply LineSpread.comp P W hu hf _ (testMap r) v
  apply W.spread_nonspecial P hu hf hw c hm (pullFrames f e) ns v p hn
  change Picard.pull _ (Picard.pull (C ◁ testMap r).left (QuotientGroup.mk e)) = _
  rw [← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp,hv]
  exact he
include hw hm in
theorem spread_line (L : Picard.Group (C ⊗ Y).left) (b : affineTest R k ⟶ Y)
    (p : Point R (powers a n) k) (hn : W.nonspecialOpen P hu hf p = ⊤)
    (he : Picard.pull (C ◁ b).left L = W.lineClass hu hf p) :
    W.LineSpread (n := n) P hu hf L b := by
  obtain ⟨B,_,_,i,hi,v,hv,-⟩ := affine_neighborhood b ⊤ (Opens.mem_top _)
  rw [← hv]
  apply LineSpread.comp P W hu hf L i v
  apply W.spread_affine P hu hf hw c hm _ v p hn
  rw [← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp,hv,he]
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart.AffineOpen
