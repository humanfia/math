-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/MixedCoefficients.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColoredJoin

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical Kronecker
noncomputable section
attribute [local instance] finiteGen fiberFinite Wiring.finiteLift

namespace Charts
variable {B C E : Type} {G : Wiring B C E} (F : Charts G)
  {X X' : ColorBundle B} {Y Y' : ColorBundle C}

/-- Evaluation of a matrix with constant complex coordinates on the two
subpieces. The joint color is the sole coordinate identified at the seam. -/
theorem block_entry {f : X.Hom X'} {g : Y.Hom Y'}
    {v : Matrix X'.Gen X.Gen ℂ} {w : Matrix Y'.Gen Y.Gen ℂ}
    (hf : ∀ φ (i : X'.Fiber φ) (j : X.Fiber φ), f φ i j = v i.val j.val)
    (hg : ∀ φ (i : Y'.Fiber φ) (j : Y.Fiber φ), g φ i j = w i.val j.val)
    {φ : E → Bool} (z : Pair F X' Y' φ) (a : Pair F X Y φ) :
    coloredBlock F f g z a = Matrix.of fun y x =>
      if extension F (X'.mate z.val.1) (Y'.mate z.val.2) z.property y =
        extension F (X.mate a.val.1) (Y.mate a.val.2) a.property x then
        v z.val.1 a.val.1 * w z.val.2 a.val.2 else 0 := by
  have row (t : Joint G X' Y' φ) (s : Joint G X Y φ) :
      jointMap G f g φ t s = if t.1 = s.1 then
        v t.2.1.val s.2.1.val * w t.2.2.val s.2.2.val else 0 := by
    obtain ⟨θ,i,j⟩ := t
    obtain ⟨η,a,b⟩ := s
    by_cases h : θ = η
    · subst η
      simp only [jointMap,Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply,hf,hg,ite_true]
    · simp only [jointMap,Matrix.blockDiagonal'_apply_ne _ _ _ h,ite_eq_right h]
  ext y x
  exact row _ _

private theorem mixed_kernel {m m' : B → B} {n n' : C → C}
    (hm : m' = m) (hn : n' = n) {φ : E → Bool} (hy : Fits (F m' n').mate φ)
    (hx : Fits (F m n).mate φ) (y : Fin (F m' n').count → Bool) (x : Fin (F m n).count → Bool)
    (v : ℂ) :
    (basis (Fin (F m' n').count) *
      (Matrix.of fun c d => if extension F m' n' hy c = extension F m n hx d then v else 0)) y x =
      tensorCoeff (fun i => x (Fin.cast (by rw [hm,hn]) i)) y * v := by
  subst m' n'
  have eq : (Matrix.of fun c d => if extension F m n hx c = extension F m n hx d then v else 0) =
      v • (1 : Matrix (Labels (Fin (F m n).count)) (Labels (Fin (F m n).count)) ℂ) := by
    ext c d
    by_cases h : c = d <;> simp [Matrix.of_apply,h,(extension_injective F m n hx).eq_iff]
  rw [eq,Matrix.mul_smul,Matrix.mul_one]
  simp [basis,mul_comm]

theorem mixed_same_mate {f : X.Hom X'} {g : Y.Hom Y'}
    {v : Matrix X'.Gen X.Gen ℂ} {w : Matrix Y'.Gen Y.Gen ℂ}
    (hf : ∀ φ (i : X'.Fiber φ) (j : X.Fiber φ), f φ i j = v i.val j.val)
    (hg : ∀ φ (i : Y'.Fiber φ) (j : Y.Fiber φ), g φ i j = w i.val j.val)
    {φ : E → Bool} (z : Pair F X' Y' φ) (a : Pair F X Y φ)
    (hm : X'.mate z.val.1 = X.mate a.val.1) (hn : Y'.mate z.val.2 = Y.mate a.val.2)
    (y : Labels (Loop F X' Y' z.val)) (x : Labels (Loop F X Y a.val)) :
    Join.map (colorGlue F X Y) (glue F X' Y') f g φ
      ((groupJoined F X' Y' φ).symm ⟨z,y⟩) ((groupJoined F X Y φ).symm ⟨a,x⟩) =
      tensorCoeff (fun i => x (Fin.cast (by unfold cell; rw [hm,hn]) i)) y *
        (v z.val.1 a.val.1 * w z.val.2 a.val.2) := by
  rw [mixed_entry,block_entry F hf hg]
  convert! mixed_kernel F hm hn z.property a.property y x (v z.val.1 a.val.1 * w z.val.2 a.val.2) using 6

theorem mixed_zero {f : X.Hom X'} {g : Y.Hom Y'}
    {v : Matrix X'.Gen X.Gen ℂ} {w : Matrix Y'.Gen Y.Gen ℂ}
    (hf : ∀ φ (i : X'.Fiber φ) (j : X.Fiber φ), f φ i j = v i.val j.val)
    (hg : ∀ φ (i : Y'.Fiber φ) (j : Y.Fiber φ), g φ i j = w i.val j.val)
    {φ : E → Bool} (z : Pair F X' Y' φ) (a : Pair F X Y φ)
    (h : v z.val.1 a.val.1 * w z.val.2 a.val.2 = 0)
    (y : Labels (Loop F X' Y' z.val)) (x : Labels (Loop F X Y a.val)) :
    Join.map (colorGlue F X Y) (glue F X' Y') f g φ
      ((groupJoined F X' Y' φ).symm ⟨z,y⟩) ((groupJoined F X Y φ).symm ⟨a,x⟩) = 0 := by
  rw [mixed_entry,block_entry F hf hg]
  simp only [h,ite_self]
  change (basis (Loop F X' Y' z.val) * (0 : Matrix (Labels (Loop F X' Y' z.val)) (Labels (Loop F X Y a.val)) ℂ)) y x = 0
  simp

end Charts
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
