import Mathlib
import Submission.Lib.AbelianTorsionPoints
import Submission.Lib.AbelianHomExtension
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.AbelianTorsionPoints
open Submission.Lib.PointedAlbanese
noncomputable section
universe u
variable {S : Scheme.{u}} {J A : AbelianScheme S}
abbrev mult (B : AbelianScheme S) (n : ℕ) : B.group ⟶ B.group :=
  letI := B.commutative
  (𝟙 B.group : B.group ⟶ B.group) ^ n
variable (f : J.group.X ⟶ A.group.X) (hf : IsMonHom f) (n : ℕ)
abbrev groupHom : J.group ⟶ A.group := Grp.homMk f
/-- The pullback in group schemes, with its group structure. -/
abbrev divisionGroup : Grp (Over S) := pullback (groupHom f hf) (mult A n)
abbrev divisionFst : (divisionGroup f hf n).X ⟶ J.group.X :=
  (pullback.fst (groupHom f hf) (mult A n)).hom.hom
abbrev divisionSnd : (divisionGroup f hf n).X ⟶ A.group.X :=
  (pullback.snd (groupHom f hf) (mult A n)).hom.hom
theorem division_isPullback :
    IsPullback (divisionFst f hf n) (divisionSnd f hf n) f (mult A n).hom.hom :=
  (IsPullback.of_hasPullback (groupHom f hf) (mult A n)).map (Grp.forget (Over S))
abbrev divisionMap : J.group.X ⟶ (divisionGroup f hf n).X :=
  (division_isPullback f hf n).lift (mult J n).hom.hom f (by
    let := J.commutative
    let := A.commutative
    simp [mult, pow_comp, comp_pow])
/-- A flat surjection onto the division group which factors through J. First
divide its first coordinate by n, then correct the second using torsion. -/
theorem division_cover
    (hp : Flat (mult J n).hom.hom.left) (hs : Surjective (mult J n).hom.hom.left)
    (hu : Flat (AbelianSchemeTorsion.map n f hf).hom.hom.left)
    (hv : Surjective (AbelianSchemeTorsion.map n f hf).hom.hom.left) :
    ∃ (W : Over S) (j : W ⟶ J.group.X),
      Flat (j ≫ divisionMap f hf n).left ∧ Surjective (j ≫ divisionMap f hf n).left := by
  let := J.commutative
  let := A.commutative
  let P := divisionGroup f hf n
  let p := (mult J n).hom.hom
  let K := division_isPullback f hf n
  let u := (AbelianSchemeTorsion.map n f hf).hom.hom
  let q := divisionFst f hf n
  let r := divisionSnd f hf n
  let z := pullback.fst q p
  let j := pullback.snd q p
  have hz : z ≫ q = j ^ n := by simpa [z, j, p, mult, comp_pow] using (pullback.condition (f := q) (g := p))
  have hr : (z ≫ r) ^ n = (j ^ n) ≫ f := by
    rw [← hz, Category.assoc, show q ≫ f = r ≫ (mult A n).hom.hom from K.w,
      ← Category.assoc]
    simp [mult, comp_pow]
  let a := (z ≫ r) / (j ≫ f)
  have ha : a ^ n = 1 := by rw [div_pow, hr, pow_comp, div_self']
  let t := (torsionPointsEquiv A n _).symm ⟨a, ha⟩
  have ht : t ≫ torsionInclusion A n = a :=
    congrArg Subtype.val ((torsionPointsEquiv A n _).apply_symm_apply _)
  let v := pullback.fst t u
  let b := pullback.snd t u
  let w := (v ≫ j) * (b ≫ torsionInclusion J n)
  have hw : w ≫ divisionMap f hf n = v ≫ z := by
    apply K.hom_ext
    · rw [Category.assoc, show divisionMap f hf n ≫ q = p from K.lift_fst ..]
      refine (congrArg (w ≫ ·) (show p = (𝟙 J.group.X) ^ n from by simp [p, mult])).trans ?_
      change w ≫ ((𝟙 J.group.X) ^ n) = (v ≫ z) ≫ q
      rw [comp_pow, Category.comp_id, show w = _ * _ from rfl, mul_pow,
        ← comp_pow (torsionInclusion J n), torsionInclusion_pow, comp_one, _root_.mul_one,
        Category.assoc, hz, comp_pow]
    · rw [Category.assoc, show divisionMap f hf n ≫ r = f from K.lift_snd ..]
      have hb : b ≫ torsionInclusion J n ≫ f = v ≫ a := by
        rw [← torsionMap_comp_inclusion n f hf, ← Category.assoc,
          show b ≫ u = v ≫ t from (pullback.condition (f := t) (g := u)).symm, Category.assoc, ht]
      change w ≫ f = (v ≫ z) ≫ r
      simp only [w, mul_comp, Category.assoc, hb, a, GrpObj.comp_div]
      rw [mul_comm, div_mul_cancel]
  refine ⟨_, w, hw.symm ▸ ?_⟩
  let F := Over.forget S
  have H := (IsPullback.of_hasPullback q p).map F
  have H' := (IsPullback.of_hasPullback t u).map F
  have : Flat z.left := MorphismProperty.of_isPullback (P := @Flat) H.flip hp
  have : Surjective z.left := MorphismProperty.of_isPullback (P := @Surjective) H.flip hs
  have : Flat v.left := MorphismProperty.of_isPullback (P := @Flat) H'.flip hu
  have : Surjective v.left := MorphismProperty.of_isPullback (P := @Surjective) H'.flip hv
  exact ⟨inferInstanceAs (Flat (v.left ≫ z.left)), inferInstanceAs (Surjective (v.left ≫ z.left))⟩
end
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
