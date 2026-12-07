-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ColoredJoin.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PlainAssembly

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier
open scoped Classical Kronecker
noncomputable section
attribute [local instance] finiteGen fiberFinite Wiring.finiteLift
local infixr:75 " ≫ₘ " => comp

namespace Charts
variable {B C E : Type} {G : Wiring B C E} (F : Charts G)
variable {X X' : ColorBundle B} {Y Y' : ColorBundle C}

/-- When every circle is in the Lee character basis, sewing only renames
the seam assignment. -/
def splitColors (X : ColorBundle B) (Y : ColorBundle C) (φ : E → Bool) :
    (joined F X Y).Fiber φ ≃ Joint G X Y φ :=
  (groupJoined F X Y φ).trans (groupJoint F X Y φ).symm

/-- Sewing in the character basis on the newly closed circles. -/
def colorGlue (X : ColorBundle B) (Y : ColorBundle C) : Join G X Y where
  obj := joined F X Y
  read φ := (1 : Matrix (Joint G X Y φ) (Joint G X Y φ) ℂ).submatrix (splitColors F X Y φ) id
  write φ := (1 : Matrix (Joint G X Y φ) (Joint G X Y φ) ℂ).submatrix id (splitColors F X Y φ)
  read_write φ := by
    change ((1 : Matrix (Joint G X Y φ) (Joint G X Y φ) ℂ) * 1).submatrix
      (splitColors F X Y φ) (splitColors F X Y φ) = 1
    rw [Matrix.mul_one,Matrix.submatrix_one_equiv]
  write_read φ := by
    rw [Matrix.submatrix_mul_equiv,Matrix.mul_one,Matrix.submatrix_id_id]

theorem color_map (f : X.Hom X') (g : Y.Hom Y') (φ : E → Bool) :
    Join.map (colorGlue F X Y) (colorGlue F X' Y') f g φ =
      (jointMap G f g φ).submatrix (splitColors F X' Y' φ) (splitColors F X Y φ) := by
  ext z a
  change (((1 : Matrix (Joint G X' Y' φ) (Joint G X' Y' φ) ℂ) * jointMap G f g φ) * (1 : Matrix (Joint G X Y φ) (Joint G X Y φ) ℂ)) (splitColors F X' Y' φ z) (splitColors F X Y φ a) = _
  rw [Matrix.one_mul,Matrix.mul_one]
  rfl

theorem color_entry (f : X.Hom X') (g : Y.Hom Y') {φ : E → Bool}
    (z : Pair F X' Y' φ) (a : Pair F X Y φ)
    (y : Labels (Loop F X' Y' z.val)) (x : Labels (Loop F X Y a.val)) :
    Join.map (colorGlue F X Y) (colorGlue F X' Y') f g φ
      ((groupJoined F X' Y' φ).symm ⟨z,y⟩) ((groupJoined F X Y φ).symm ⟨a,x⟩) =
      coloredBlock F f g z a y x := by
  rw [color_map]
  simp [splitColors,Matrix.submatrix, coloredBlock]

/-- A product of two maps from wholly colored inputs to standard circle
labels adds a single Fourier matrix on the output seam. -/
theorem mixed_entry (f : X.Hom X') (g : Y.Hom Y') {φ : E → Bool}
    (z : Pair F X' Y' φ) (a : Pair F X Y φ)
    (y : Labels (Loop F X' Y' z.val)) (x : Labels (Loop F X Y a.val)) :
    Join.map (colorGlue F X Y) (glue F X' Y') f g φ
      ((groupJoined F X' Y' φ).symm ⟨z,y⟩) ((groupJoined F X Y φ).symm ⟨a,x⟩) =
      (basis (Loop F X' Y' z.val) * coloredBlock F f g z a) y x := by
  let J := jointMap G f g φ
  let A := toStandard F X' Y' φ
  let e := groupJoint F X' Y' φ
  let a' := (groupJoint F X Y φ).symm ⟨a,x⟩
  have ha : splitColors F X Y φ ((groupJoined F X Y φ).symm ⟨a,x⟩) = a' := by
    simp [a',splitColors]
  let c := (groupJoined F X' Y' φ).symm ⟨z,y⟩
  change (((A.submatrix (groupJoined F X' Y' φ) e * J) * (1 : Matrix (Joint G X Y φ) (Joint G X Y φ) ℂ))
    c (splitColors F X Y φ ((groupJoined F X Y φ).symm ⟨a,x⟩))) = _
  rw [Matrix.mul_one,ha]
  have hj : (J.submatrix e.symm id).submatrix e id = J := by
    ext i j
    simp [Matrix.submatrix]
  have hh := Matrix.submatrix_mul_equiv A (J.submatrix e.symm id) (groupJoined F X' Y' φ) e id
  rw [hj] at hh
  rw [hh,Matrix.submatrix_apply,show groupJoined F X' Y' φ c = ⟨z,y⟩ from
    (groupJoined F X' Y' φ).apply_symm_apply _]
  have hrow := leftBlock (fun p : Pair F X' Y' φ => basis (Loop F X' Y' p.val))
    (J.submatrix e.symm id) z y a'
  rw [Matrix.mul_apply]
  exact hrow

end Charts

/-- Two square maps changing all hidden circle labels to characters and back. -/
structure Frame {B : Type} (X : ColorBundle B) where
  std : X.Hom X
  color : X.Hom X
  right_inv : std ≫ₘ color = ident X
  left_inv : color ≫ₘ std = ident X
  comm_parity : ColorBundle.parity X ≫ₘ std = std ≫ₘ ColorBundle.parity X

namespace Frame
variable {B C E : Type} {G : Wiring B C E} (F : Charts G)
  {X : ColorBundle B} {Y : ColorBundle C}

def trivial (X : ColorBundle B) : Frame X where
  std := ident X
  color := ident X
  right_inv := ident_comp _
  left_inv := ident_comp _
  comm_parity := by simp

private theorem colorParity : parity (F.joined X Y) =
    Join.map (F.colorGlue X Y) (F.colorGlue X Y) (parity X) (parity Y) := by
  funext φ z a
  rw [F.color_map]
  let e := F.splitColors X Y φ
  change Matrix.diagonal _ z a = jointMap G (parity X) (parity Y) φ (e z) (e a)
  have val (i : (F.joined X Y).Fiber φ) :
      (F.joined X Y).h i.val = X.h (e i).2.1.val + Y.h (e i).2.2.val := rfl
  have diag : jointMap G (parity X) (parity Y) φ =
      Matrix.diagonal (fun t : Joint G X Y φ => paritySign (X.h t.2.1.val + Y.h t.2.2.val)) := by
    unfold jointMap parity
    simp_rw [Matrix.diagonal_kronecker_diagonal,← paritySign_mul]
    exact Matrix.blockDiagonal'_diagonal _ 
  by_cases h : z = a
  · subst a
    rw [diag,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,val]
  · simp [diag,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (mt e.injective.eq_iff.mp h)]

/-- The partial character bases tensor together and acquire the transform
on precisely the newly internal circles. -/
def sew (x : Frame X) (y : Frame Y) : Frame (F.joined X Y) where
  std := Join.map (F.colorGlue X Y) (F.glue X Y) x.std y.std
  color := Join.map (F.glue X Y) (F.colorGlue X Y) x.color y.color
  right_inv := (Join.map_comp (F.glue X Y) (F.colorGlue X Y) (F.glue X Y)
    x.std x.color y.std y.color).symm.trans (by rw [x.right_inv,y.right_inv,Join.map_ident]; rfl)
  left_inv := (Join.map_comp (F.colorGlue X Y) (F.glue X Y) (F.colorGlue X Y)
    x.color x.std y.color y.std).symm.trans (by rw [x.left_inv,y.left_inv,Join.map_ident]; rfl)
  comm_parity := by
    conv_lhs => rw [F.parity_join]
    conv_rhs => rw [colorParity F]
    refine (Join.map_comp (F.colorGlue X Y) (F.glue X Y) (F.glue X Y)
      (parity X) x.std (parity Y) y.std).symm.trans ?_
    rw [x.comm_parity,y.comm_parity]
    exact Join.map_comp (F.colorGlue X Y) (F.colorGlue X Y) (F.glue X Y)
      x.std (parity X) y.std (parity Y)

def sewColor (d : X.Hom X) (v : Y.Hom Y) : (F.joined X Y).Hom (F.joined X Y) :=
  Join.map (F.colorGlue X Y) (F.colorGlue X Y) d (ident Y) +
    Join.map (F.colorGlue X Y) (F.colorGlue X Y) (parity X) v

/-- Intertwining of the full Lee differential and the fixed-color cube is
preserved by the signed tensor differential. -/
theorem assemble_differential (x : Frame X) (y : Frame Y) (d c : X.Hom X) (v w : Y.Hom Y)
    (hd : d ≫ₘ x.std = x.std ≫ₘ c) (hv : v ≫ₘ y.std = y.std ≫ₘ w) :
    (Join.map (F.glue X Y) (F.glue X Y) d (ident Y) +
      Join.map (F.glue X Y) (F.glue X Y) (parity X) v) ≫ₘ (sew F x y).std =
      (sew F x y).std ≫ₘ sewColor F c w := by
  change (_ + _) ≫ₘ Join.map (F.colorGlue X Y) (F.glue X Y) x.std y.std =
    Join.map (F.colorGlue X Y) (F.glue X Y) x.std y.std ≫ₘ (_ + _)
  rw [add_comp,comp_add]
  simp only [← Join.map_comp,ident_comp,comp_ident,hd,hv,x.comm_parity]

end Frame
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
