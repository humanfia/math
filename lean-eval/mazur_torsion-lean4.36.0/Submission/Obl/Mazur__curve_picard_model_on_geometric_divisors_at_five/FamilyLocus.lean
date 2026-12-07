import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialPullback
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertFamily
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardDescent
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber
open HilbertChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
def classFrames (l : Picard.Group X) : Frames X := (QuotientGroup.mk'_surjective _ l).choose
theorem classFrames_class (l : Picard.Group X) : QuotientGroup.mk (classFrames l) = l :=
  (QuotientGroup.mk'_surjective _ l).choose_spec
def classGood {p : X ⟶ Spec (.of R)} (P : PencilCover p) (l : Picard.Group X) (m : ℕ) :=
  Good P (classFrames l) m
theorem classGood_mk {p : X ⟶ Spec (.of R)} (P : PencilCover p) (e : Frames X) (m : ℕ) :
    classGood P (QuotientGroup.mk e) m ↔ Good P e m := good_congr p P (classFrames_class _) m
theorem good_opens {p : X ⟶ Spec (.of R)} (P Q : PencilCover p)
    (hl : P.l.U = Q.l.U) (hr : P.r.U = Q.r.U) (e : Frames X) (m : ℕ) :
    Good P e m ↔ Good Q e m := by unfold Good differential; rw [hl,hr]
variable {C : Over (Spec (.of R))} (P : PencilCover C.hom)
def pencilOn (A : Type u) [CommRing A] [Algebra R A] :
    PencilCover (PicardDescent.proj C (affineTest R A)) :=
  P.baseChange (IsPullback.of_hasPullback _ _)
variable {T V : Over (Spec (.of R))}
def fiberGood {K : Type u} [Field K] [Algebra R K] (a : affineTest R K ⟶ T)
    (l : Picard.Group (C ⊗ T).left) (m : ℕ) :=
  classGood (pencilOn P K) (Picard.pull (C ◁ a).left l) m
theorem fiberGood_comp {K : Type u} [Field K] [Algebra R K] (h : V ⟶ T) (a : affineTest R K ⟶ V)
    (l : Picard.Group (C ⊗ T).left) (m : ℕ) :
    fiberGood P a (Picard.pull (C ◁ h).left l) m ↔ fiberGood P (a ≫ h) l m := by
  unfold fiberGood
  rw [← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp]
def affineNonspecial {A : Type u} [CommRing A] [Algebra R A]
    (l : Picard.Group (C ⊗ affineTest R A).left) (m : ℕ) : (Spec (.of A)).Opens :=
  ⟨{x | NonspecialAt (pencilOn P A) (classFrames l) m x},isOpen_nonspecialAt _ _ m⟩
theorem affineNonspecial_spec {A K : Type u} [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    (a : affineTest R K ⟶ affineTest R A) (l : Picard.Group (C ⊗ affineTest R A).left) (m : ℕ) :
    a.left (IsLocalRing.closedPoint K) ∈ affineNonspecial P l m ↔ fiberGood P a l m := by
  obtain ⟨φ,hφ⟩ := Spec.map_surjective a.left
  let := φ.hom.toAlgebra
  have H : IsPullback (C ◁ a).left (PicardDescent.proj C (affineTest R K))
      (PicardDescent.proj C (affineTest R A)) (baseMap A K) := by
    rw [show baseMap A K = a.left from hφ]
    exact (PicardDescent.whisker_square C a).flip
  let e := classFrames l
  let Q := (pencilOn P A).baseChange H
  have opens (U : C.left.Opens) :
      (C ◁ a).left ⁻¹ᵁ ((pullback.fst C.hom (affineTest R A).hom) ⁻¹ᵁ U) =
      (pullback.fst C.hom (affineTest R K).hom) ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage,Over.whiskerLeft_left_fst]
  have he : QuotientGroup.mk (pullFrames (C ◁ a).left e) = Picard.pull (C ◁ a).left l :=
    congrArg (Picard.pull (C ◁ a).left) (classFrames_class l)
  have hpoint : a.left (IsLocalRing.closedPoint K) = FieldConditions.kernelPoint A K := by
    rw [← hφ]
    apply PrimeSpectrum.ext
    change (IsLocalRing.maximalIdeal K).comap φ.hom = RingHom.ker φ.hom
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  change NonspecialAt (pencilOn P A) e m _ ↔ _
  rw [hpoint,← FieldConditions.good_at_point H]
  exact (good_opens Q (pencilOn P K) (opens _) (opens _) _ _).trans
    (good_congr _ (pencilOn P K) (he.trans (classFrames_class _).symm) m)
def chartTest (T : Over (Spec (.of R))) (U : T.left.affineOpens) :
    letI := openScalars T.hom U.1
    affineTest R Γ(T.left,U.1) ⟶ T := Over.homMk U.2.fromSpec (fromSpec_over_base T.hom U.2)
def chartNonspecial (T : Over (Spec (.of R))) (l : Picard.Group (C ⊗ T).left) (m : ℕ)
    (U : T.left.affineOpens) : (Spec Γ(T.left,U.1)).Opens :=
  letI := openScalars T.hom U.1
  affineNonspecial P (Picard.pull (C ◁ chartTest T U).left l) m
def familyNonspecial (T : Over (Spec (.of R))) (l : Picard.Group (C ⊗ T).left) (m : ℕ) : T.left.Opens :=
  ⨆ U : T.left.affineOpens, U.2.fromSpec ''ᵁ chartNonspecial P T l m U
private theorem fieldPoint_lift {K : Type u} [Field K] [Algebra R K] {A : Type u} [CommRing A] [Algebra R A]
    (j : affineTest R A ⟶ T) [IsOpenImmersion j.left] (a : affineTest R K ⟶ T)
    (h : a.left (IsLocalRing.closedPoint K) ∈ Set.range j.left) : ∃ v, v ≫ j = a := by
  have : Subsingleton (affineTest R K).left := inferInstanceAs (Subsingleton (Spec (.of K)))
  let v := IsOpenImmersion.lift j.left a.left (fun y ⟨z,hz⟩ => hz ▸ Subsingleton.elim z (IsLocalRing.closedPoint K) ▸ h)
  have hv : v ≫ j.left = a.left := IsOpenImmersion.lift_fac ..
  exact ⟨Over.homMk v (by rw [← j.w,← Category.assoc,hv,a.w]),Over.OverMorphism.ext hv⟩
theorem familyNonspecial_spec {K : Type u} [Field K] [Algebra R K] (a : affineTest R K ⟶ T)
    (l : Picard.Group (C ⊗ T).left) (m : ℕ) :
    a.left (IsLocalRing.closedPoint K) ∈ familyNonspecial P T l m ↔ fiberGood P a l m := by
  constructor
  · intro ha
    obtain ⟨U,y,hy,he⟩ := Opens.mem_iSup.mp ha
    let := openScalars T.hom U.1
    let j := chartTest T U
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
    obtain ⟨v,rfl⟩ := fieldPoint_lift j a ⟨y,he⟩
    have hv : v.left (IsLocalRing.closedPoint K) = y := j.left.isOpenEmbedding.injective he.symm
    apply (fiberGood_comp P j v l m).mp
    apply (affineNonspecial_spec P v _ _).mp
    rwa [hv]
  · intro ha
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.left (IsLocalRing.closedPoint K)))
    let := openScalars T.hom U
    let j := chartTest T ⟨U,hU⟩
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
    obtain ⟨v,rfl⟩ := fieldPoint_lift j a (hU.range_fromSpec.symm ▸ hx)
    exact Opens.mem_iSup.mpr ⟨⟨U,hU⟩,v.left (IsLocalRing.closedPoint K),
      (affineNonspecial_spec P v _ _).mpr ((fiberGood_comp P j v l m).mpr ha),rfl⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
