import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartUniqueness
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardDescent
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {S : Scheme.{u}} {C : Over S} [GeometricallyIntegral C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
variable (c : Over.mk (𝟙 S) ⟶ C) {n : ℕ}
/-- A twisting reference of arbitrary degree on the constant base test. -/
structure Reference (C : Over S) [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] (n : ℕ) where
  line : Picard.Group (C ⊗ Over.mk (𝟙 S)).left
  degree : DegreeClass.HasDegree (Over.mk (𝟙 S)) n line
namespace Reference
variable (D : Reference C n)
def fromMark (d : Picard.Group (C ⊗ C).left) (hd : IsPointClass C d) (n : ℕ) : Reference C n :=
  ⟨DegreeClass.markedPower c _ d n,DegreeClass.markedPower_degree c _ d hd n⟩
def onTest (T : Over S) := Picard.pull (C ◁ toUnit T).left D.line
theorem onTest_degree (T : Over S) : DegreeClass.HasDegree T n (D.onTest T) :=
  DegreeClass.hasDegree_pull D.degree (toUnit T)
theorem onTest_pull {T U : Over S} (g : U ⟶ T) : Picard.pull (C ◁ g).left (D.onTest T) = D.onTest U := by
  rw [onTest, ← Picard.pull_comp_apply, ← Over.comp_left, ← whiskerLeft_comp,comp_toUnit]
  rfl
def lineOf {T : Over S} (a : RelativePicard.classes c T) : Picard.Group (C ⊗ T).left :=
  a.val * DegreeClass.rigidify c T (D.onTest T)
theorem lineOf_pull {T U : Over S} (a : RelativePicard.classes c T) (g : U ⟶ T) :
    Picard.pull (C ◁ g).left (D.lineOf c a) = D.lineOf c (RelativePicard.pull c g a) := by
  rw [lineOf,map_mul,DegreeClass.rigidify_pull,onTest_pull]
  rfl
private theorem cancel_factor {G : Type*} [CommGroup G] {x y z : G} (h : x * z = y * z) : x = y := mul_right_cancel h
theorem lineOf_injective (T : Over S) : Function.Injective (D.lineOf c (T := T)) := by
  intro a b h
  apply Subtype.ext
  change a.val * _ = b.val * _ at h
  exact cancel_factor h
private theorem cancel_reference {G : Type*} [CommGroup G] (L M N : G) :
    L / M / (1 / N) * (M / N) = L := by rw [div_div_div_comm,div_one,div_mul_cancel]
theorem lineOf_difference {T : Over S} (L : Picard.Group (C ⊗ T).left)
    (h : DegreeClass.HasDegree T n L) (hm : Picard.pull (RelativePicard.mark c T).left L = 1) :
    D.lineOf c (DegreeClass.difference c T L _ h (D.onTest_degree T)) = L := by
  change DegreeClass.rigidify c T (L / _) * DegreeClass.rigidify c T _ = L
  simp only [DegreeClass.rigidify,map_div,hm,map_one]
  exact cancel_reference L (D.onTest T) _
end Reference
namespace HilbertChart.AffineOpen
variable {R A T U : Type u} [CommRing R] [CommRing A] [CommRing T] [CommRing U]
    [Algebra R A] [Algebra R T] [Algebra R U] {C : Over (Spec (.of R))}
    [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
    (W : AffineOpen C A) (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
    (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C) (D : Reference C n)
def translated (p : Point R (powers a n) T) : RelativePicard.classes c (affineTest R T) :=
  DegreeClass.difference c _ _ _ (W.hasDegree hu hf p) (D.onTest_degree _)
theorem lineOf_translated (hm : W.AvoidsMark c) (p : Point R (powers a n) T) :
    D.lineOf c (W.translated hu hf c D p) = W.lineClass hu hf p :=
  D.lineOf_difference c _ _ (W.lineClass_at_mark c hu hf hm p)
theorem pull_translated (p : Point R (powers a n) T) (g : T →ₐ[R] U) :
    RelativePicard.pull c (testMap g) (W.translated hu hf c D p) =
      W.translated hu hf c D (p.map _ g) := by
  apply Subtype.ext
  change Picard.pull (C ◁ testMap g).left (DegreeClass.rigidify c _ (_ / _)) =
    DegreeClass.rigidify c _ (_ / _)
  rw [DegreeClass.rigidify_pull,map_div,W.pull_lineClass,D.onTest_pull]
end HilbertChart.AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
