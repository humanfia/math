-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Coordinates.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ClosedEdit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open scoped Classical
noncomputable section
attribute [local instance] finiteGen fiberFinite

variable {B : Type} {X Y Z : ColorBundle B}

/-- Restriction of a scalar coordinate matrix to a permitted color fiber. -/
def coordinates (v : Matrix Y.Gen X.Gen ℚ) : X.Hom Y :=
  fun _φ z a => (v z.val a.val : ℂ)

abbrev Keeps (X Y : ColorBundle B) (v : Matrix Y.Gen X.Gen ℚ) :=
  ∀ z a, v z a ≠ 0 → Y.mate z = X.mate a ∧ Y.q z = X.q a

theorem plain_coordinates (v : Matrix Y.Gen X.Gen ℚ) (hv : Keeps X Y v) :
    Plain (coordinates (X := X) (Y := Y) v) := ⟨v,hv,fun _ _ _ => rfl⟩

theorem coordinates_mul (g : Matrix Z.Gen Y.Gen ℚ) (f : Matrix Y.Gen X.Gen ℚ)
    (h : Keeps X Y f) :
    comp (coordinates (X := Y) (Y := Z) g) (coordinates (X := X) (Y := Y) f) =
      coordinates (g*f) := by
  funext φ z a
  simp only [comp, coordinates, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Y.Gen => Y.valid i φ)
    (fun j => (g z.val j : ℂ) * (f j a.val : ℂ))]
  have hz : (∑ j : {i // ¬ Y.valid i φ}, (g z.val j.val : ℂ) * (f j.val a.val : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hf : f j.val a.val = 0 := by
      by_contra hn
      exact j.property (fun b => by rw [(h _ _ hn).1]; exact a.property b)
    simp [hf]
  rw [hz,add_zero]
  rfl

theorem coordinates_add (u v : Matrix Y.Gen X.Gen ℚ) :
    coordinates (X := X) (Y := Y) (u+v) = coordinates u + coordinates v := by
  funext φ z a
  simp [coordinates]

theorem coordinates_sub (u v : Matrix Y.Gen X.Gen ℚ) :
    coordinates (X := X) (Y := Y) (u-v) = coordinates u - coordinates v := by
  funext φ z a
  simp [coordinates]

@[simp] theorem coordinates_zero (X Y : ColorBundle B) :
    coordinates (X := X) (Y := Y) (0 : Matrix Y.Gen X.Gen ℚ) = 0 := by
  funext φ z a
  simp [coordinates]

@[simp] theorem coordinates_one (X : ColorBundle B) :
    coordinates (X := X) (Y := X) (1 : Matrix X.Gen X.Gen ℚ) = ident X := by
  funext φ z a
  by_cases h : z = a
  · subst a; simp [coordinates,ident]
  · have e : z.val ≠ a.val := fun h' => h (Subtype.ext h')
    simp [coordinates,ident,h,e]

/-- Multiplication of scalar coordinate matrices preserves the matching and
the quantum shift on its support. -/
theorem keeps_mul {g : Matrix Z.Gen Y.Gen ℚ} {f : Matrix Y.Gen X.Gen ℚ}
    (hg : Keeps Y Z g) (hf : Keeps X Y f) : Keeps X Z (g*f) := by
  intro z a h
  obtain ⟨y,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hs
  exact ⟨(hg z y h₁).1.trans (hf y a h₂).1,(hg z y h₁).2.trans (hf y a h₂).2⟩

def ratParity (X : ColorBundle B) : Matrix X.Gen X.Gen ℚ :=
  Matrix.diagonal fun i => if X.h i % 2 = 0 then 1 else -1

theorem coordinates_parity (X : ColorBundle B) :
    coordinates (X := X) (Y := X) (ratParity X) = parity X := by
  funext φ z a
  by_cases h : z = a
  · subst a
    simp only [coordinates,ratParity,parity,Matrix.diagonal_apply_eq,paritySign]
    split <;> norm_num
  · have e : z.val ≠ a.val := fun h' => h (Subtype.ext h')
    simp [coordinates,ratParity,parity,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ e]

theorem keeps_parity (X : ColorBundle B) : Keeps X X (ratParity X) := by
  intro z a hn
  by_cases h : z = a
  · subst a; exact ⟨rfl,rfl⟩
  · exact (hn (Matrix.diagonal_apply_ne _ h)).elim

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
