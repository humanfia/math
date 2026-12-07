-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ColorBundle.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Matrix
open scoped Classical Kronecker
noncomputable section

/-- For each boundary coloring the generators compatible with that coloring
are a finite basis. The same partial resolution can occur in several fibers. -/
structure ColorBundle (B : Type) where
  Gen : Type
  finiteGen : Fintype Gen
  mate : Gen → B → B
  h : Gen → ℤ
  q : Gen → ℤ

attribute [local instance] ColorBundle.finiteGen

namespace ColorBundle

def valid {B : Type} (X : ColorBundle B) (i : X.Gen) (c : B → Bool) : Prop :=
  ∀ b, c (X.mate i b) = c b

def Fiber {B : Type} (X : ColorBundle B) (c : B → Bool) := {i : X.Gen // X.valid i c}

local instance {B : Type} (X : ColorBundle B) (c : B → Bool) : Fintype (X.Fiber c) :=
  @Subtype.fintype _ _ _ X.finiteGen

abbrev Hom {B : Type} (X Y : ColorBundle B) :=
  (c : B → Bool) → Matrix (Y.Fiber c) (X.Fiber c) ℂ

def ident {B : Type} (X : ColorBundle B) : X.Hom X := fun _ => 1

def comp {B : Type} {X Y Z : ColorBundle B} (g : Y.Hom Z) (f : X.Hom Y) : X.Hom Z :=
  fun c => g c * f c

/-- A wiring specifies exactly the color choices on its two input boundaries
which extend a given coloring of the new exposed boundary. -/
structure Wiring (B C E : Type) where
  Lift : (E → Bool) → Type
  finiteLift : ∀ φ, Fintype (Lift φ)
  left : ∀ {φ}, Lift φ → (B → Bool)
  right : ∀ {φ}, Lift φ → (C → Bool)

attribute [local instance] Wiring.finiteLift

variable {B C E : Type} (G : Wiring B C E)

abbrev Joint (X : ColorBundle B) (Y : ColorBundle C) (φ : E → Bool) :=
  (θ : G.Lift φ) × (X.Fiber (G.left θ) × Y.Fiber (G.right θ))

/-- Gluing before converting newly closed circle colors to standard labels is
a direct sum of tensor products, one for each common boundary coloring. -/
def jointMap {X X' : ColorBundle B} {Y Y' : ColorBundle C} (f : X.Hom X') (g : Y.Hom Y')
    (φ : E → Bool) : Matrix (Joint G X' Y' φ) (Joint G X Y φ) ℂ :=
  Matrix.blockDiagonal' (fun θ => f (G.left θ) ⊗ₖ g (G.right θ))

theorem jointMap_comp {X₀ X₁ X₂ : ColorBundle B} {Y₀ Y₁ Y₂ : ColorBundle C}
    (f : X₁.Hom X₂) (g : X₀.Hom X₁) (a : Y₁.Hom Y₂) (b : Y₀.Hom Y₁) (φ : E → Bool) :
    jointMap G (comp f g) (comp a b) φ = jointMap G f a φ * jointMap G g b φ := by
  rw [jointMap,jointMap,jointMap, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext θ
  exact Matrix.mul_kronecker_mul _ _ _ _

theorem jointMap_ident (X : ColorBundle B) (Y : ColorBundle C) (φ : E → Bool) :
    jointMap G (ident X) (ident Y) φ = 1 := by
  simp only [jointMap, ident, Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

/-- The two bases for a glued tangle. `read` absorbs internal colors into
ordinary labels and `write` expands them again. -/
structure Join (X : ColorBundle B) (Y : ColorBundle C) where
  obj : ColorBundle E
  read : ∀ φ, Matrix (obj.Fiber φ) (Joint G X Y φ) ℂ
  write : ∀ φ, Matrix (Joint G X Y φ) (obj.Fiber φ) ℂ
  read_write : ∀ φ, read φ * write φ = 1
  write_read : ∀ φ, write φ * read φ = 1

namespace Join
variable {G} {X X' X'' : ColorBundle B} {Y Y' Y'' : ColorBundle C}

def map (A : Join G X Y) (Z : Join G X' Y') (f : X.Hom X') (g : Y.Hom Y') :
    A.obj.Hom Z.obj :=
  fun φ => Z.read φ * jointMap G f g φ * A.write φ

theorem map_comp (A : Join G X Y) (M : Join G X' Y') (Z : Join G X'' Y'')
    (f : X'.Hom X'') (g : X.Hom X') (a : Y'.Hom Y'') (b : Y.Hom Y') :
    map A Z (comp f g) (comp a b) = comp (map M Z f a) (map A M g b) := by
  funext φ
  simp only [map, comp, jointMap_comp]
  have h := M.write_read φ
  calc
    _ = Z.read φ * ((jointMap G f a φ * (M.write φ * M.read φ) * jointMap G g b φ) *
      A.write φ) := by rw [h, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem map_ident (A : Join G X Y) :
    map A A (ident X) (ident Y) = ident A.obj := by
  funext φ
  simp only [map,jointMap_ident,Matrix.mul_one,A.read_write,ident]

end Join
end ColorBundle
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
