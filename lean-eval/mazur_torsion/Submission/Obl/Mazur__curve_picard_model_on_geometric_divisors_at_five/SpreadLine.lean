import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ParameterPoints
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.BasisNeighborhood
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FiberGenerator
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
open Submission.Lib.CurvePicard FrameSections
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A T B k : Type u} [CommRing R] [CommRing A] [CommRing T] [CommRing B] [Field k]
    [Algebra R A] [Algebra R T] [Algebra R B] [Algebra R k] {C Y V : Over (Spec (.of R))}
    (P : PencilCover C.hom)
theorem test_nonspecial_pull (e : Frames (C ⊗ affineTest R T).left)
    (ns : ∀ x, NonspecialAt (testCover P T) e⁻¹ 1 x) (g : affineTest R B ⟶ affineTest R T) :
    ∀ x, NonspecialAt (testCover P B) (pullFrames (C ◁ g).left e)⁻¹ 1 x := by
  obtain ⟨h,rfl⟩ := testMap_surjective g
  intro x
  apply (nonspecial_test_change P h e⁻¹ _ 1 x).mpr (ns _)
  exact (map_inv (Picard.pull (C ◁ testMap h).left) (QuotientGroup.mk e)).symm
namespace AffineOpen
variable [IsProper C.hom] [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
    (W : AffineOpen C A) (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
def LineSpread (L : Picard.Group (C ⊗ Y).left) (b : affineTest R k ⟶ Y) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (i : affineTest R B ⟶ Y)
    (_ : IsOpenImmersion i.left) (v : affineTest R k ⟶ affineTest R B), v ≫ i = b ∧
      ∃ q : Point R (powers a n) B, W.nonspecialOpen P hu hf q = ⊤ ∧
        W.lineClass hu hf q = Picard.pull (C ◁ i).left L
theorem LineSpread.comp (L : Picard.Group (C ⊗ Y).left) (i : V ⟶ Y) [IsOpenImmersion i.left]
    (v : affineTest R k ⟶ V) (h : W.LineSpread (n := n) P hu hf (Picard.pull (C ◁ i).left L) v) :
    W.LineSpread (n := n) P hu hf L (v ≫ i) := by
  obtain ⟨B,_,_,j,hj,b,hb,q,hn,he⟩ := h
  have : IsOpenImmersion (j ≫ i).left := inferInstanceAs (IsOpenImmersion (j.left ≫ i.left))
  refine ⟨B,inferInstance,inferInstance,j ≫ i,this,b,by rw [← Category.assoc,hb],q,hn,?_⟩
  rw [he,← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp]
omit [IsProper C.hom] [IsNoetherianRing R] [Algebra.FiniteType R A] in
theorem support_pull (I : (C ⊗ affineTest R T).left.IdealSheafData)
    (hs : (I.support : Set _) ⊆ Set.range (W.intoCurve T)) (g : affineTest R B ⟶ affineTest R T) :
    ((I.comap (C ◁ g).left).support : Set _) ⊆ Set.range (W.intoCurve B) := by
  rw [Scheme.IdealSheafData.support_comap,W.range_intoCurve_preimage g]
  exact Set.preimage_mono hs
omit [IsProper C.hom] [IsNoetherianRing R] [Algebra.FiniteType R A] in
theorem support_pencil (hw : Set.range W.j ⊆ (P.l.U : Set C.left))
    (I : (C ⊗ affineTest R T).left.IdealSheafData) (hs : (I.support : Set _) ⊆ Set.range (W.intoCurve T)) :
    (I.support : Set (C ⊗ affineTest R T).left) ⊆ (testCover P T).l.U := by
  rw [W.range_intoCurve] at hs
  exact hs.trans (Set.preimage_mono hw)
private theorem class_congr {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J)
    (hi : CartierIdeal.IsCartier I) (hj : CartierIdeal.IsCartier J) :
    CartierIdeal.lineClass I hi = CartierIdeal.lineClass J hj := by subst J; rfl
theorem realize_section (hw : Set.range W.j ⊆ (P.l.U : Set C.left)) (e : Frames (C ⊗ affineTest R T).left)
    (ns : ∀ x, NonspecialAt (testCover P T) e⁻¹ 1 x) (s : sections e⁻¹ ⊤)
    (hs : ((SectionIdeal.ideal s).support : Set _) ⊆ Set.range (W.intoCurve T))
    (hb : ∀ x, x ∈ W.basisSet (powers a n) (SectionIdeal.ideal s)) :
    ∃ q : Point R (powers a n) T, W.nonspecialOpen P hu hf q = ⊤ ∧ W.lineClass hu hf q = QuotientGroup.mk e := by
  have hp := W.support_pencil P hw _ hs
  obtain ⟨_,_⟩ := W.finite_projective_quotient (testCover P T).l s (fun _ h => hp h) hs
  obtain ⟨K,hK⟩ := W.based_of_basisSet (powers a n) (SectionIdeal.ideal s) hb
  obtain ⟨q,hq,-⟩ := W.existsUnique_ideal _ hs K hK
  have reg := SectionIdeal.regular_zero_section (PicardDescent.proj C (affineTest R T)) (testCover P T).l s hp
  have he : W.lineClass hu hf q = QuotientGroup.mk e :=
    (class_congr hq (W.isCartier hu hf q) (SectionIdeal.cartier s reg)).trans (SectionIdeal.lineClass s reg)
  refine ⟨q,top_unique (fun x _ => ?_),he⟩
  exact (nonspecial_congr (testCover P T) (e := W.dualFrames hu hf q) (d := e⁻¹) (congrArg Inv.inv he) 1 x).mpr (ns x)
theorem spread_basis (hw : Set.range W.j ⊆ (P.l.U : Set C.left))
    (e : Frames (C ⊗ affineTest R T).left) (ns : ∀ x, NonspecialAt (testCover P T) e⁻¹ 1 x)
    (s : sections e⁻¹ ⊤) (hs : ((SectionIdeal.ideal s).support : Set _) ⊆ Set.range (W.intoCurve T))
    (b : affineTest R k ⟶ affineTest R T) (p : Point R (powers a n) k)
    (hp : (SectionIdeal.ideal s).comap (C ◁ b).left = W.ideal p) :
    W.LineSpread (n := n) P hu hf (QuotientGroup.mk e) b := by
  let I := SectionIdeal.ideal s
  have hP := W.support_pencil P hw I hs
  obtain ⟨_,_⟩ := W.finite_projective_quotient (testCover P T).l s (fun _ h => hP h) hs
  let U : (Spec (.of T)).Opens := ⟨W.basisSet (powers a n) I,isOpen_basisLocus _⟩
  have hx : b.left (IsLocalRing.closedPoint k) ∈ U := by
    apply (W.basis_field _ I b).mpr
    exact ⟨p.basedIdeal,by rw [show I.comap _ = _ from hp,W.restriction_ideal]; rfl⟩
  obtain ⟨B,_,_,i,hi,v,hv,hU⟩ := affine_neighborhood b U hx
  let f := (C ◁ i).left
  let s' := SectionIdeal.pullDual s f
  have hI : SectionIdeal.ideal s' = I.comap f := (SectionIdeal.ideal_pull s f).symm
  have hs' : ((SectionIdeal.ideal s').support : Set _) ⊆ Set.range (W.intoCurve B) := by
    rw [hI]
    exact W.support_pull I hs i
  obtain ⟨q,hq,he⟩ := W.realize_section P hu hf hw _ (test_nonspecial_pull P e ns i) s' hs' (by
    rw [hI,W.basisSet_preimage]
    exact fun x => hU ⟨x,rfl⟩)
  exact ⟨B,inferInstance,inferInstance,i,hi,v,hv,q,hq,he⟩
end AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
