import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Cube
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PicardNorm
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Square
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SquareIdentity
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (A : AbelianScheme baseQ)
abbrev variety : Cube.Variety ℚ :=
  ⟨A.group.X, η[A.group.X], A.proper, A.smooth,
    Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A⟩
variable (L : Picard.Group A.group.X.left)
abbrev value {T : Over baseQ} (x : T ⟶ A.group.X) := Picard.pull x.left L
private theorem pull_value {T U : Over baseQ} (v : U ⟶ T) (x : T ⟶ A.group.X) :
    Picard.pull v.left (value A L x) = value A L (v ≫ x) := (Picard.pull_comp_apply ..).symm
private theorem value_one (T : Over baseQ) : value A L (1 : T ⟶ A.group.X) = 1 := by
  have : Subsingleton (𝟙_ (Over baseQ)).left := inferInstanceAs (Subsingleton (Spec (.of ℚ)))
  change Picard.pull ((toUnit T).left ≫ η[A.group.X].left) L = 1
  rw [Picard.pull_comp_apply,Picard.eq_one_of_subsingleton (Picard.pull η[A.group.X].left L),map_one]
private theorem faces {G : Type*} [CommGroup G] (a b c : G) :
    c * (1 * a * b) / (a*b*c) = 1 ∧ c * (a*1*b) / (a*c*b) = 1 ∧
    c * (a*b*1) / (c*a*b) = 1 := by
  simp only [div_eq_one,_root_.one_mul,_root_.mul_one]
  exact ⟨by ac_rfl,by ac_rfl,by ac_rfl⟩
def family : Cube.Family (variety A) (variety A) (variety A) where
  val x y z := value A L (x*y*z) * (value A L x * value A L y * value A L z) /
    (value A L (x*y) * value A L (x*z) * value A L (y*z))
  pull _ _ _ _ := by simp only [map_div,map_mul,pull_value,comp_mul]
  face₁ {T} y z := by
    change value A L (1*y*z) * (value A L (1 : T ⟶ _) * value A L y * value A L z) /
      (value A L (1*y) * value A L (1*z) * value A L (y*z)) = 1
    simp only [_root_.one_mul (M := T ⟶ A.group.X),value_one]
    exact (faces (value A L y) (value A L z) (value A L (y*z))).1
  face₂ {T} x z := by
    change value A L (x*1*z) * (value A L x * value A L (1 : T ⟶ _) * value A L z) /
      (value A L (x*1) * value A L (x*z) * value A L (1*z)) = 1
    simp only [_root_.one_mul (M := T ⟶ A.group.X),_root_.mul_one (M := T ⟶ A.group.X),value_one]
    exact (faces (value A L x) (value A L z) (value A L (x*z))).2.1
  face₃ {T} x y := by
    change value A L (x*y*1) * (value A L x * value A L y * value A L (1 : T ⟶ _)) /
      (value A L (x*y) * value A L (x*1) * value A L (y*1)) = 1
    simp only [_root_.mul_one (M := T ⟶ A.group.X),value_one]
    exact (faces (value A L x) (value A L y) (value A L (x*y))).2.2
def Symmetric : Prop := ∀ {T : Over baseQ} (x : T ⟶ A.group.X), value A L x⁻¹ = value A L x
def symmetrize := L * value A L (𝟙 A.group.X)⁻¹
theorem symmetrize_symmetric : Symmetric A (symmetrize A L) := by
  intro T x
  change Picard.pull x⁻¹.left (L * value A L _) = Picard.pull x.left (L * value A L _)
  simp only [map_mul,pull_value,GrpObj.comp_inv,Category.comp_id,inv_inv]
  exact mul_comm (value A L x⁻¹) (value A L x) 
private theorem from_face_aux {G : Type*} [CommGroup G] {x y p m : G}
    (h : x * (x*y*y) / (p*m*1) = 1) : p*m = (x*y)^2 := by
  rw [_root_.mul_one,div_eq_one] at h
  rw [← h,pow_two]
  ac_rfl
private theorem from_face {T : Over baseQ} (hL : Symmetric A L) (x y : T ⟶ A.group.X)
    (h : (family A L).val x y y⁻¹ = 1) :
    value A L (x*y) * value A L (x/y) = (value A L x * value A L y)^2 := by
  change value A L (x*y*y⁻¹) * (value A L x * value A L y * value A L y⁻¹) /
    (value A L (x*y) * value A L (x*y⁻¹) * value A L (y*y⁻¹)) = 1 at h
  rw [mul_inv_cancel_right,mul_inv_cancel,value_one,hL,← div_eq_mul_inv] at h
  exact from_face_aux (G := Picard.Group T.left) (x := value A L x) (y := value A L y)
    (p := value A L (x*y)) (m := value A L (x/y)) h
private theorem power_aux {G : Type*} [CommGroup G] {a b x y : G} {n : ℕ}
    (h : (a*b/(x*y)^2)^n = 1) : a^n*b^n = (x^n*y^n)^2 := by
  rwa [div_pow,div_eq_one,mul_pow,← pow_mul,Nat.mul_comm 2 n,pow_mul,mul_pow] at h
set_option maxHeartbeats 900000 in
theorem of_dominating (X : Cube.Variety ℚ) (hX : Cube.Property X) (i : X.X ⟶ A.group.X)
    (hi : X.point ≫ i = η[A.group.X]) [Surjective i.left] (hL : Symmetric A L) :
    ∃ n : ℕ, 0 < n ∧ System.SquareLaw A (L^n) := by
  let G : Over baseQ := A.group.X
  let a := fst G G
  let b := snd G G
  let f := i ▷ G
  let Q := value A L (a*b) * value A L (a/b) / (value A L a * value A L b)^2
  have ha : f ≫ a = fst X.X G ≫ i := whiskerRight_fst ..
  have hb : f ≫ b = snd X.X G := whiskerRight_snd ..
  have hq : Picard.pull f.left Q = 1 := by
    simp only [Q,map_div,map_mul,map_pow,pull_value,comp_mul,GrpObj.comp_div,ha,hb,div_eq_one]
    apply from_face A L hL
    exact hX (variety A) (variety A) ((family A L).mapFirst i hi) (fst X.X G) (snd X.X G) (snd X.X G)⁻¹
  have : IsIntegral (X.X ⊗ G).left := Cube.prod_integral X (variety A)
  have : IsIntegral (G ⊗ G).left := Cube.prod_integral (variety A) (variety A)
  let V := (variety A).prod (variety A)
  have : IsProper (G ⊗ G).hom := V.proper
  have : Smooth (G ⊗ G).hom := V.smooth
  have : IsProper (f.left ≫ (G ⊗ G).hom) := f.w ▸ (X.prod (variety A)).proper
  have := IsProper.of_comp f.left (G ⊗ G).hom
  have : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Surjective.{0}) :=
    ⟨fun _ _ hu hv ↦ ⟨hv.1.comp hu.1⟩⟩
  have : Surjective f.left := by
    change Surjective (i ▷ G).left
    rw [← tensorHom_id,Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @AlgebraicGeometry.Surjective.{0}) inferInstance
      (show Surjective (𝟙 G : G ⟶ G).left from inferInstanceAs (Surjective (𝟙 G.left))) i.w.symm (𝟙 G : G ⟶ G).w.symm
  obtain ⟨n,hn,h⟩ := PicardNorm.torsion_kernel_smooth f.left (G ⊗ G).hom Q hq
  refine ⟨n,hn,?_⟩
  change (Picard.pull (a*b).left) (L^n) * (Picard.pull (a/b).left) (L^n) =
    ((Picard.pull a.left) (L^n) * (Picard.pull b.left) (L^n))^2
  simp only [map_pow]
  exact power_aux (G := Picard.Group (G ⊗ G).left) (a := value A L (a*b)) (b := value A L (a/b))
    (x := value A L a) (y := value A L b) (n := n) h
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SquareIdentity
