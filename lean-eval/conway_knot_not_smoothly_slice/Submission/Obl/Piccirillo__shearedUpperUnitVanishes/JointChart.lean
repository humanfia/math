-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/JointChart.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
import Submission.Lib.LeeSaddles.LocalForm

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier
open scoped Classical
noncomputable section

attribute [local instance] finiteGen Wiring.finiteLift
local instance chartFiberFinite {B : Type} (X : ColorBundle B) (c : B → Bool) : Fintype (X.Fiber c) :=
  @Subtype.fintype _ _ _ X.finiteGen

variable {B C E : Type} {G : Wiring B C E}

/-- A boundary assignment respects a smoothing when both ends of each
matched arc carry the same color. -/
abbrev Fits {V : Type} (m : V → V) (φ : V → Bool) : Prop :=
  ∀ i, φ (m i) = φ i

/-- Color extensions across the seam consist of its exposed matching and one
free color per internal circle, independently of the exterior. -/
structure SeamChart (G : Wiring B C E) (m : B → B) (n : C → C) where
  mate : E → E
  count : ℕ
  colors : ∀ φ : E → Bool,
    {θ : G.Lift φ // Fits m (G.left θ) ∧ Fits n (G.right θ)} ≃
      {_c : Fin count → Bool // Fits mate φ}

abbrev Charts (G : Wiring B C E) := ∀ (m : B → B) (n : C → C), SeamChart G m n

namespace Charts
variable (F : Charts G) (X : ColorBundle B) (Y : ColorBundle C)

def cell (p : X.Gen × Y.Gen) := F (X.mate p.1) (Y.mate p.2)

abbrev Loop (p : X.Gen × Y.Gen) := Fin ((cell F X Y p).count)

def loopDegree {n : ℕ} (l : Fin n → Bool) : ℤ := n - 2 * (Nat.card {i // l i = true} : ℤ)

/-- The new internal circles are stored in the ordinary basis. -/
def joined : ColorBundle E where
  Gen := (p : X.Gen × Y.Gen) × (Loop F X Y p → Bool)
  finiteGen := inferInstance
  mate i := (cell F X Y i.1).mate
  h i := X.h i.1.1 + Y.h i.1.2
  q i := X.q i.1.1 + Y.q i.1.2 + loopDegree i.2

abbrev Pair (φ : E → Bool) := {p : X.Gen × Y.Gen // Fits (cell F X Y p).mate φ}
abbrev Grouped (φ : E → Bool) := (p : Pair F X Y φ) × (Loop F X Y p.val → Bool)

def groupJoined (φ : E → Bool) : (joined F X Y).Fiber φ ≃ Grouped F X Y φ where
  toFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  invFun p := ⟨⟨p.1.val,p.2⟩,p.1.property⟩
  left_inv := by rintro ⟨⟨p,l⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨p,h⟩,l⟩; rfl

def groupJoint (φ : E → Bool) : Joint G X Y φ ≃ Grouped F X Y φ where
  toFun v :=
    let p := (v.2.1.val,v.2.2.val)
    let z := ((cell F X Y p).colors φ) ⟨v.1,v.2.1.property,v.2.2.property⟩
    ⟨⟨p,z.property⟩,z.val⟩
  invFun v :=
    let z := ((cell F X Y v.1.val).colors φ).symm ⟨v.2,v.1.property⟩
    ⟨z.val,⟨v.1.val.1,z.property.1⟩,⟨v.1.val.2,z.property.2⟩⟩
  left_inv := by
    rintro ⟨θ,⟨i,hi⟩,⟨j,hj⟩⟩
    dsimp only
    generalize_proofs
    have h := ((cell F X Y (i,j)).colors φ).symm_apply_apply ⟨θ,hi,hj⟩
    generalize ((cell F X Y (i,j)).colors φ).symm (((cell F X Y (i,j)).colors φ) ⟨θ,hi,hj⟩) = k at *
    cases h
    rfl
  right_inv := by
    rintro ⟨⟨⟨i,j⟩,h⟩,l⟩
    dsimp only
    simp

def toStandard (φ : E → Bool) : Matrix (Grouped F X Y φ) (Grouped F X Y φ) ℂ :=
  Matrix.blockDiagonal' fun p => basis (Loop F X Y p.val)

def toColor (φ : E → Bool) : Matrix (Grouped F X Y φ) (Grouped F X Y φ) ℂ :=
  Matrix.blockDiagonal' fun p => dual (Loop F X Y p.val)

private theorem standard_color (φ : E → Bool) :
    toStandard F X Y φ * toColor F X Y φ = 1 := by
  rw [toStandard,toColor,← Matrix.blockDiagonal'_mul]
  convert Matrix.blockDiagonal'_one using 1
  apply congrArg Matrix.blockDiagonal'
  funext p
  convert! basis_dual (Loop F X Y p.val) using 4

private theorem color_standard (φ : E → Bool) :
    toColor F X Y φ * toStandard F X Y φ = 1 := by
  rw [toStandard,toColor,← Matrix.blockDiagonal'_mul]
  convert Matrix.blockDiagonal'_one using 1
  apply congrArg Matrix.blockDiagonal'
  funext p
  convert! dual_basis (Loop F X Y p.val) using 4

def glue : Join G X Y where
  obj := joined F X Y
  read φ := (toStandard F X Y φ).submatrix (groupJoined F X Y φ) (groupJoint F X Y φ)
  write φ := (toColor F X Y φ).submatrix (groupJoint F X Y φ) (groupJoined F X Y φ)
  read_write φ := by
    rw [Matrix.submatrix_mul_equiv, standard_color]
    exact Matrix.submatrix_one_equiv _
  write_read φ := by
    rw [Matrix.submatrix_mul_equiv, color_standard]
    exact Matrix.submatrix_one_equiv _

end Charts
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
