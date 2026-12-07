import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.LinearSystems
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Lattice
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenSections
import Submission.Lib.AbelianRigidity
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open LinearSystems
noncomputable section
structure System (X : Scheme.{0}) where
  frame : Frames X
  ι : Type
  [finite : Fintype ι]
  sections : ι → Global frame
  generates : GeneratesAtStalks sections
namespace System
attribute [local instance] System.finite
variable {X Y : Scheme.{0}}
abbrev cls (s : System X) : Picard.Group X := QuotientGroup.mk s.frame
def pull (s : System Y) (f : X ⟶ Y) : System X where
  frame := pullFrames f s.frame
  ι := s.ι
  sections i := pullSections f s.frame ⊤ (s.sections i)
  generates x := by
    obtain ⟨i, hi⟩ := s.generates (f x)
    exact ⟨i, hi.map (f.stalkMap x).hom⟩
def mulSection {e e' : Frames X} (s : Global e) (t : Global e') : Global (e * e') :=
  ⟨s.val * t.val, fun x ↦ by
    have h := (regularRing x).mul_mem (s.prop x) (t.prop x)
    refine Eq.mp ?_ h
    congr 1
    funext y
    change _ * _ * (_ * _) = _ * _ * (↑((e.val x.val y.val * e'.val x.val y.val)⁻¹) : X.presheaf.stalk y.val)
    simp only [mul_inv_rev, Units.val_mul, unitValues, Pi.inv_apply]
    ring⟩
def tensor (s t : System X) : System X where
  frame := s.frame * t.frame
  ι := s.ι × t.ι
  sections i := mulSection (s.sections i.1) (t.sections i.2)
  generates x := by
    obtain ⟨i, hi⟩ := s.generates x
    obtain ⟨j, hj⟩ := t.generates x
    exact ⟨(i,j), hi.mul hj⟩
theorem cls_pull (s : System Y) (f : X ⟶ Y) : (s.pull f).cls = Picard.pull f s.cls := rfl
theorem cls_tensor (s t : System X) : (s.tensor t).cls = s.cls * t.cls := rfl
abbrev height (s : System X) (P : Spec (.of ℚ) ⟶ X) : ℝ := sectionHeight s.sections P
theorem values_ne_zero (s : System X) (P : Spec (.of ℚ) ⟶ X) :
    (fun i ↦ evalPoint (s.sections i) P) ≠ 0 := by
  obtain ⟨i, hi⟩ := s.generates (P (IsLocalRing.closedPoint ℚ))
  exact Function.ne_iff.mpr ⟨i, (hi.map (Scheme.stalkClosedPointTo P).hom).ne_zero⟩
def coordinates (s : System X) (P : Spec (.of ℚ) ⟶ X) : Projectivization ℚ (s.ι → ℚ) :=
  Projectivization.mk ℚ _ (s.values_ne_zero P)
theorem height_pull (s : System Y) (f : X ⟶ Y) (P : Spec (.of ℚ) ⟶ X) :
    (s.pull f).height P = s.height (P ≫ f) := by
  apply congrArg Height.logHeight
  funext i
  exact congrArg (fun z => (z : _ ⟶ CommRingCat.of ℚ).hom (atStalk (s.sections i) _))
    (Scheme.stalkClosedPointTo_comp P f).symm
theorem height_tensor (s t : System X) (P : Spec (.of ℚ) ⟶ X) :
    (s.tensor t).height P = s.height P + t.height P := by
  have eq : (fun i ↦ evalPoint ((s.tensor t).sections i) P) =
      fun i : s.ι × t.ι ↦ evalPoint (s.sections i.1) P * evalPoint (t.sections i.2) P :=
    funext fun _ ↦ map_mul (Scheme.stalkClosedPointTo P).hom _ _
  exact (congrArg Height.logHeight eq).trans
    (Height.logHeight_fun_mul_eq (s.values_ne_zero P) (t.values_ne_zero P))
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open CartesianMonoidalCategory MonoidalCategory MonObj
/-- The line bundle identity on the product for the add/subtract and projection pairs. -/
def SquareLaw (A : AbelianScheme baseQ) (L : Picard.Group A.group.X.left) : Prop :=
  let G := A.group.X
  let a := fst G G
  let b := snd G G
  Picard.pull (a * b).left L * Picard.pull (a / b).left L =
    (Picard.pull a.left L * Picard.pull b.left L)^2
theorem height_of_square (A : AbelianScheme baseQ) (s : System A.group.X.left)
    (hs : SquareLaw A s.cls)
    (hf : ∀ v, {x : Over.mk (𝟙 baseQ) ⟶ A.group.X | s.coordinates x.left = v}.Finite) :
    HasHeight (Over.mk (𝟙 baseQ) ⟶ A.group.X) := by
  let G := A.group.X
  let a := fst G G
  let b := snd G G
  have := A.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian A.group.X.hom
  have : IsIntegral (G ⊗ G).left := inferInstanceAs (IsIntegral (pullback G.hom G.hom))
  have : UniversallyClosed (G ⊗ G).hom :=
    inferInstanceAs (UniversallyClosed (CategoryStruct.comp (pullback.fst G.hom G.hom) G.hom))
  let l := (s.pull (a * b).left).tensor (s.pull (a / b).left)
  let r := (s.pull a.left).tensor (s.pull b.left)
  let r₂ := r.tensor r
  obtain ⟨C, hC⟩ := comparison (G ⊗ G).hom (e := l.frame) (e' := r₂.frame)
    (by
      change l.cls = r₂.cls
      simp only [l, r₂, r, cls_tensor, cls_pull]
      simpa only [SquareLaw, pow_two] using hs) l.sections r₂.sections l.generates r₂.generates
  let h (x : Over.mk (𝟙 baseQ) ⟶ G) := s.height x.left
  have : Northcott (Projectivization.logHeight : Projectivization ℚ (s.ι → ℚ) → ℝ) :=
    Submission.Lib.ScalarPointDescent.ProjectiveHeight.northcott
  have : Filter.TendstoCofinite (fun x : Over.mk (𝟙 baseQ) ⟶ G ↦ s.coordinates x.left) :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr hf
  refine ⟨h, Northcott.comp_of_finite_fibers (fun x : Over.mk (𝟙 baseQ) ⟶ G ↦ s.coordinates x.left)
    Projectivization.logHeight, fun x ↦ Height.logHeight_nonneg _, C, fun x y ↦ ?_⟩
  have H := hC (lift x y).left
  change |l.height _ - r₂.height _| ≤ C at H
  have h₁ : lift x y ≫ a = x := CartesianMonoidalCategory.lift_fst x y
  have h₂ : lift x y ≫ b = y := CartesianMonoidalCategory.lift_snd x y
  simp only [l, r₂, r, height_tensor, height_pull, ← Over.comp_left, comp_mul, GrpObj.comp_div,
    h₁, h₂, two_mul, h] at H ⊢
  exact H
end System
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height
