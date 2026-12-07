import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialPullback
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GeneratingSection
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TranslatedClass
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ZeroAlgebra
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A T U : Type u} [CommRing R] [CommRing A] [CommRing T] [CommRing U]
    [Algebra R A] [Algebra R T] [Algebra R U]
    {C : Over (Spec (.of R))} (P : PencilCover C.hom)
def testCover (T : Type u) [CommRing T] [Algebra R T] :
    PencilCover (PicardDescent.proj C (affineTest R T)) :=
  P.baseChange (IsPullback.of_hasPullback C.hom (affineTest R T).hom)
theorem nonspecial_test_change (g : T →ₐ[R] U) (e : Frames (C ⊗ affineTest R T).left)
    {d : Frames (C ⊗ affineTest R U).left}
    (hd : QuotientGroup.mk d = Picard.pull (C ◁ testMap g).left (QuotientGroup.mk e))
    (m : ℕ) (x : PrimeSpectrum U) :
    NonspecialAt (testCover P U) d m x ↔ NonspecialAt (testCover P T) e m ((testMap g).left x) := by
  let := g.toRingHom.toAlgebra
  let f := (C ◁ testMap g).left
  let H : IsPullback f (PicardDescent.proj C (affineTest R U)) (PicardDescent.proj C (affineTest R T)) (baseMap T U) :=
    (PicardDescent.whisker_square C (testMap g)).flip
  have ns := nonspecial_baseChange H (testCover P T) e m x
  rw [nonspecial_congr (testCover P U) (d := pullFrames f e) hd m x]
  apply Iff.trans _ ns
  have rangeEq (O : C.left.Opens) :
      f ⁻¹ᵁ (pullback.fst C.hom (affineTest R T).hom ⁻¹ᵁ O) = pullback.fst C.hom (affineTest R U).hom ⁻¹ᵁ O := by
    rw [← Scheme.Hom.comp_preimage,Over.whiskerLeft_left_fst]
  let cond (L M : (C ⊗ affineTest R U).left.Opens) :=
    letI := sectionScalars (PicardDescent.proj C (affineTest R U)) (pullFrames f e) L
    letI := sectionScalars (PicardDescent.proj C (affineTest R U)) (pullFrames f e) M
    letI := sectionScalars (PicardDescent.proj C (affineTest R U)) (pullFrames f e) (L ⊓ M)
    let φ := (sectionDiff (PicardDescent.proj C (affineTest R U)) (pullFrames f e) L M).baseChange x.asIdeal.ResidueField
    Function.Surjective φ ∧ Module.finrank x.asIdeal.ResidueField φ.ker = m
  change cond _ _ ↔ cond _ _
  exact iff_of_eq (congrArg₂ cond (rangeEq P.l.U) (rangeEq P.r.U)).symm
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
    (W : AffineOpen C A) (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
namespace AffineOpen
def dualFrames (p : Point R (powers a n) T) : Frames (C ⊗ affineTest R T).left :=
  (CartierIdeal.presentation (W.ideal p) (W.isCartier hu hf p)).frames⁻¹
def nonspecialOpen (p : Point R (powers a n) T) : (Spec (.of T)).Opens :=
  ⟨_,isOpen_nonspecialAt (testCover P T) (W.dualFrames hu hf p) 1⟩
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem nonspecialOpen_map (p : Point R (powers a n) T) (g : T →ₐ[R] U) :
    W.nonspecialOpen P hu hf (p.map _ g) = (testMap g).left ⁻¹ᵁ W.nonspecialOpen P hu hf p := by
  ext x
  apply nonspecial_test_change
  change (W.lineClass hu hf (p.map _ g))⁻¹ = Picard.pull _ (W.lineClass hu hf p)⁻¹
  rw [← W.pull_lineClass,map_inv]
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem chart_generates (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C) (hm : W.AvoidsMark c)
    (p : Point R (powers a n) T) (h : W.nonspecialOpen P hu hf p = ⊤) :
    SectionIdeal.GeneratesCanonical (W.ideal p) (W.isCartier hu hf p) :=
  SectionIdeal.generatesCanonical_of_nonspecial (testCover P T) (RelativePicard.mark c (affineTest R T)).left
    (PicardDescent.section_proj c (affineTest R T)) _ _ (fun x => show x ∈ W.nonspecialOpen P hu hf p from h.symm ▸ trivial)
    (W.mark_off_support c hm p)
abbrev parameterRing (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (a : A) (n : ℕ) := CoordinateRing R (powers a n)
def parameterSpace : Over (Spec (.of R)) :=
  PicardDescent.openObject (affineTest R (parameterRing R a n))
    (W.nonspecialOpen P hu hf (universal (powers a n)))
def parameterInclusion : W.parameterSpace (n := n) P hu hf ⟶ affineTest R (parameterRing R a n) :=
  PicardDescent.inclusion _ _
omit [GeometricallyIntegral C.hom] in
theorem parameter_smooth : Smooth (W.parameterSpace (n := n) P hu hf).hom := by
  have := W.openImmersion
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have hA : Smooth (affineTest R A).hom := W.over_base ▸ (inferInstance : Smooth (W.j ≫ C.hom))
  have : Algebra.Smooth R A :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hA)
  have hc := smooth_powers (R := R) a n
  have : Smooth (affineTest R (parameterRing R a n)).hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hc)
  change Smooth (_ ≫ (affineTest R (parameterRing R a n)).hom)
  infer_instance
end AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
