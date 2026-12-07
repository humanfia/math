-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Renumber.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Coordinates

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open scoped Classical
noncomputable section
attribute [local instance] finiteGen fiberFinite
local infixr:75 " ≫ₘ " => comp

variable {B : Type} {X K O T : ColorBundle B}

/-- The same disk generators in two table numberings. -/
structure Renumber (K X : ColorBundle B) where
  index : K.Gen ≃ X.Gen
  mate : ∀ k, X.mate (index k) = K.mate k
  hom : ∀ k, X.h (index k) = K.h k
  grade : ∀ k, X.q (index k) = K.q k

namespace Renumber
variable (s : Renumber K X)

def fiber (φ : B → Bool) : K.Fiber φ ≃ X.Fiber φ :=
  s.index.subtypeEquiv (fun k => by unfold valid; rw [s.mate])

@[simp] theorem fiber_val (φ : B → Bool) (k : K.Fiber φ) :
    (s.fiber φ k).val = s.index k.val := rfl

def embed : K.Hom X := fun φ => (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix id (s.fiber φ)

def read : X.Hom K := fun φ => (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix (s.fiber φ) id

theorem col (N : X.Hom T) {φ : B → Bool} (z : T.Fiber φ) (k : K.Fiber φ) :
    (N ≫ₘ s.embed) φ z k = N φ z (s.fiber φ k) := by
  change (N φ * (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ)) z (s.fiber φ k) = _
  rw [Matrix.mul_one]

theorem row (N : T.Hom X) {φ : B → Bool} (k : K.Fiber φ) (z : T.Fiber φ) :
    (s.read ≫ₘ N) φ k z = N φ (s.fiber φ k) z := by
  change ((1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) * N φ) (s.fiber φ k) z = _
  rw [Matrix.one_mul]

private theorem embed_plain : Plain s.embed := by
  let v : Matrix X.Gen K.Gen ℚ := fun z a => if z = s.index a then 1 else 0
  refine ⟨v,?_,?_⟩
  · intro z a h
    have eq : z = s.index a := by simpa [v] using h
    subst z
    exact ⟨s.mate _,s.grade _⟩
  · intro φ z a
    change (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) z (s.fiber φ a) = (v z.val a.val : ℂ)
    by_cases h : z = s.fiber φ a
    · subst z; simp [v]
    · have h' : z.val ≠ s.index a.val := fun e => h (Subtype.ext e)
      simp [v,h,h']

private theorem read_plain : Plain s.read := by
  let v : Matrix K.Gen X.Gen ℚ := fun k z => if s.index k = z then 1 else 0
  refine ⟨v,?_,?_⟩
  · intro k z h
    have eq : s.index k = z := by simpa [v] using h
    subst z
    exact ⟨(s.mate _).symm,(s.grade _).symm⟩
  · intro φ k z
    change (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) (s.fiber φ k) z = (v k.val z.val : ℂ)
    by_cases h : s.fiber φ k = z
    · subst z; simp [v]
    · have h' : s.index k.val ≠ z.val := fun e => h (Subtype.ext e)
      simp [v,h,h']

private theorem read_embed : s.read ≫ₘ s.embed = ident K := by
  funext φ
  change (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix (s.fiber φ) id *
    (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix id (s.fiber φ) = 1
  change ((1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) * 1).submatrix (s.fiber φ) (s.fiber φ) = 1
  rw [Matrix.mul_one,Matrix.submatrix_one_equiv]

private theorem embed_read : s.embed ≫ₘ s.read = ident X := by
  funext φ
  change (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix id (s.fiber φ) *
    (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ).submatrix (s.fiber φ) id = 1
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_one,Matrix.submatrix_id_id]

private theorem parity_read : s.read ≫ₘ parity X ≫ₘ s.embed = parity K := by
  funext φ k l
  rw [s.row,s.col]
  by_cases h : k = l
  · subst l
    simp only [parity,Matrix.diagonal_apply_eq]
    exact congrArg paritySign (s.hom k.val)
  · simp [parity, Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (mt (s.fiber φ).injective.eq_iff.mp h)]

/-- Reindex a marked differential, as an edit with zero homotopy. -/
def edit (A : Marked X O) (Z : Marked K O)
    (hd : ∀ φ (z a : K.Fiber φ), Z.D φ z a = A.D φ (s.fiber φ z) (s.fiber φ a))
    (hu : ∀ φ (o : O.Fiber φ) (a : K.Fiber φ), Z.U φ o a = A.U φ o (s.fiber φ a)) :
    Edit A Z where
  e := s.embed
  r := s.read
  H := 0
  V := 0
  L := s.embed
  e_plain := s.embed_plain
  r_plain := s.read_plain
  H_plain := by rw [← coordinates_zero X X]; exact plain_coordinates _ (by simp [Keeps])
  V_plain := by rw [← coordinates_zero X X]; exact plain_coordinates _ (by simp [Keeps])
  re := s.read_embed
  decomp := by simp [s.embed_read]
  rH := by simp
  He := by simp
  HH := by simp
  HDH := by simp
  HGh := by simp
  HGe := by simp
  rGL := s.parity_read
  inclusion := by simp
  differential := by funext φ z a; rw [s.row,s.col,hd]
  evaluation := by funext φ o a; rw [s.col,hu]

end Renumber
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
