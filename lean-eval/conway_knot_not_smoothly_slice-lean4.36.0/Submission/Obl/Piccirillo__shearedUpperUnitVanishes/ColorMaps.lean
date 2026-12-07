-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ColorMaps.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open scoped Classical Kronecker
noncomputable section

attribute [local instance] finiteGen Wiring.finiteLift
local instance fiberFinite {B : Type} (X : ColorBundle B) (c : B → Bool) : Fintype (X.Fiber c) :=
  @Subtype.fintype _ _ _ X.finiteGen

variable {B C E : Type} {X Y Z T : ColorBundle B}

local infixr:75 " ≫ₘ " => comp

theorem comp_assoc (h : Z.Hom T) (g : Y.Hom Z) (f : X.Hom Y) :
    (h ≫ₘ g) ≫ₘ f = h ≫ₘ g ≫ₘ f := funext fun _ => Matrix.mul_assoc _ _ _

@[simp] theorem ident_comp (f : X.Hom Y) : ident Y ≫ₘ f = f :=
  funext fun _ => Matrix.one_mul _

@[simp] theorem comp_ident (f : X.Hom Y) : f ≫ₘ ident X = f :=
  funext fun _ => Matrix.mul_one _

@[simp] theorem zero_comp (f : X.Hom Y) : (0 : Y.Hom Z) ≫ₘ f = 0 :=
  funext fun _ => Matrix.zero_mul _

@[simp] theorem comp_zero (g : Y.Hom Z) : g ≫ₘ (0 : X.Hom Y) = 0 :=
  funext fun _ => Matrix.mul_zero _

theorem comp_add (g : Y.Hom Z) (f k : X.Hom Y) :
    g ≫ₘ (f+k) = (g ≫ₘ f) + (g ≫ₘ k) := funext fun _ => Matrix.mul_add _ _ _

theorem add_comp (g h : Y.Hom Z) (f : X.Hom Y) :
    (g+h) ≫ₘ f = (g ≫ₘ f) + (h ≫ₘ f) := funext fun _ => Matrix.add_mul _ _ _

theorem comp_sub (g : Y.Hom Z) (f k : X.Hom Y) :
    g ≫ₘ (f-k) = (g ≫ₘ f) - (g ≫ₘ k) := funext fun _ => Matrix.mul_sub _ _ _

theorem sub_comp (g h : Y.Hom Z) (f : X.Hom Y) :
    (g-h) ≫ₘ f = (g ≫ₘ f) - (h ≫ₘ f) := funext fun _ => Matrix.sub_mul _ _ _

def paritySign (h : ℤ) : ℂ := if h % 2 = 0 then 1 else -1

theorem paritySign_mul (x y : ℤ) : paritySign (x+y) = paritySign x * paritySign y := by
  unfold paritySign
  split_ifs <;> norm_num <;> omega

/-- Sign for the differential of the right tensor factor. -/
def parity (X : ColorBundle B) : X.Hom X :=
  fun _ => Matrix.diagonal (fun i => paritySign (X.h i.val))

theorem parity_sq (X : ColorBundle B) : parity X ≫ₘ parity X = ident X := by
  funext c
  change (diagonal _ * diagonal _) = 1
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simp [paritySign]
    split <;> norm_num
  · simp [he]

namespace Join
variable {G : Wiring B C E} {X X' : ColorBundle B} {Y Y' : ColorBundle C}
  (A : Join G X Y) (Z : Join G X' Y')

theorem add_left (f k : X.Hom X') (g : Y.Hom Y') :
    map A Z (f+k) g = map A Z f g + map A Z k g := by
  funext φ
  have hl : jointMap G (f+k) g φ = jointMap G f g φ + jointMap G k g φ := by
    unfold jointMap
    rw [← Matrix.blockDiagonal'_add]
    congr 1
    funext θ
    exact Matrix.add_kronecker _ _ _
  simp only [map, hl, Matrix.mul_add, Matrix.add_mul, Pi.add_apply]

theorem add_right (f : X.Hom X') (g k : Y.Hom Y') :
    map A Z f (g+k) = map A Z f g + map A Z f k := by
  funext φ
  have hl : jointMap G f (g+k) φ = jointMap G f g φ + jointMap G f k φ := by
    unfold jointMap
    rw [← Matrix.blockDiagonal'_add]
    congr 1
    funext θ
    exact Matrix.kronecker_add _ _ _
  simp only [map, hl, Matrix.mul_add, Matrix.add_mul, Pi.add_apply]

@[simp] theorem zero_left (g : Y.Hom Y') : map A Z (0 : X.Hom X') g = 0 := by
  have h := add_left A Z (0 : X.Hom X') 0 g
  simpa using h

@[simp] theorem zero_right (f : X.Hom X') : map A Z f (0 : Y.Hom Y') = 0 := by
  have h := add_right A Z f (0 : Y.Hom Y') 0
  simpa using h

theorem sub_left (f k : X.Hom X') (g : Y.Hom Y') :
    map A Z (f-k) g = map A Z f g - map A Z k g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← add_left, sub_add_cancel]

theorem sub_right (f : X.Hom X') (g k : Y.Hom Y') :
    map A Z f (g-k) = map A Z f g - map A Z f k := by
  apply eq_sub_iff_add_eq.mpr
  rw [← add_right, sub_add_cancel]

end Join
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
