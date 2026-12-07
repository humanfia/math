-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/JointEntries.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.TangleEdit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier
open scoped Classical Kronecker
noncomputable section
attribute [local instance] finiteGen fiberFinite Wiring.finiteLift

variable {B C E : Type} {G : Wiring B C E} (F : Charts G)
  {X X' : ColorBundle B} {Y Y' : ColorBundle C}

theorem leftBlock {A L : Type*} [Fintype A] [DecidableEq A] {I J : A → Type*} [∀ a, Fintype (J a)]
    (d : ∀ a, Matrix (I a) (J a) ℂ) (M : Matrix ((a : A) × J a) L ℂ)
    (a : A) (i : I a) (l : L) :
    (Matrix.blockDiagonal' d * M) ⟨a,i⟩ l = ∑ j, d a i j * M ⟨a,j⟩ l := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single a (fun k hk => Finset.sum_eq_zero (fun j _ => by
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm,zero_mul]))]
  simp only [Matrix.blockDiagonal'_apply_eq]

private theorem rightBlock {A L : Type*} [Fintype A] [DecidableEq A] {I J : A → Type*} [∀ a, Fintype (I a)]
    (M : Matrix L ((a : A) × I a) ℂ) (d : ∀ a, Matrix (I a) (J a) ℂ)
    (l : L) (a : A) (j : J a) :
    (M * Matrix.blockDiagonal' d) l ⟨a,j⟩ = ∑ i, M l ⟨a,i⟩ * d a i j := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single a (fun k hk => Finset.sum_eq_zero (fun i _ => by
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk,mul_zero]))]
  simp only [Matrix.blockDiagonal'_apply_eq]

private theorem sandwich {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {U : I → Type*} {V : J → Type*}
    [∀ i,Fintype (U i)] [∀ j,Fintype (V j)]
    (h : Matrix ((j : J) × V j) ((i : I) × U i) ℂ)
    (A : ∀ j, Matrix (V j) (V j) ℂ) (B' : ∀ i, Matrix (U i) (U i) ℂ)
    (j : J) (i : I) (y : V j) (x : U i) :
    (Matrix.blockDiagonal' A * h * Matrix.blockDiagonal' B') ⟨j,y⟩ ⟨i,x⟩ =
      (A j * h.submatrix (Sigma.mk j) (Sigma.mk i) * B' i) y x := by
  rw [rightBlock, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [leftBlock,Matrix.mul_apply]
  rfl

namespace Charts

def coloredBlock (f : X.Hom X') (g : Y.Hom Y') {φ : E → Bool}
    (z : Pair F X' Y' φ) (a : Pair F X Y φ) :
    Matrix (Labels (Loop F X' Y' z.val)) (Labels (Loop F X Y a.val)) ℂ :=
  fun c d => jointMap G f g φ ((groupJoint F X' Y' φ).symm ⟨z,c⟩)
    ((groupJoint F X Y φ).symm ⟨a,d⟩)

private theorem gluedGrouped (f : X.Hom X') (g : Y.Hom Y') (φ : E → Bool) :
    Join.map (glue F X Y) (glue F X' Y') f g φ =
      (toStandard F X' Y' φ *
          (jointMap G f g φ).submatrix (groupJoint F X' Y' φ).symm (groupJoint F X Y φ).symm *
          toColor F X Y φ).submatrix (groupJoined F X' Y' φ) (groupJoined F X Y φ) := by
  let h := jointMap G f g φ
  have mid :
      (h.submatrix (groupJoint F X' Y' φ).symm (groupJoint F X Y φ).symm).submatrix
        (groupJoint F X' Y' φ) (groupJoint F X Y φ) = h := by
    ext i j
    simp [Matrix.submatrix]
  change (toStandard F X' Y' φ).submatrix _ _ * h * (toColor F X Y φ).submatrix _ _ = _
  conv_lhs => rw [← mid]
  erw [Matrix.submatrix_mul_equiv _ _ _ (groupJoint F X' Y' φ) _,
    Matrix.submatrix_mul_equiv _ _ _ (groupJoint F X Y φ) _]
  rfl

/-- The entry of a sewn colored morphism is an ordinary Fourier conversion
over exactly the circles internal to the two input matchings. -/
theorem glued_entry (f : X.Hom X') (g : Y.Hom Y') {φ : E → Bool}
    (z : Pair F X' Y' φ) (a : Pair F X Y φ)
    (y : Labels (Loop F X' Y' z.val)) (x : Labels (Loop F X Y a.val)) :
    Join.map (glue F X Y) (glue F X' Y') f g φ
      ((groupJoined F X' Y' φ).symm ⟨z,y⟩) ((groupJoined F X Y φ).symm ⟨a,x⟩) =
      (basis (Loop F X' Y' z.val) * coloredBlock F f g z a * dual (Loop F X Y a.val)) y x := by
  rw [gluedGrouped]
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  let core := (jointMap G f g φ).submatrix (groupJoint F X' Y' φ).symm (groupJoint F X Y φ).symm
  have sub : core.submatrix (Sigma.mk z) (Sigma.mk a) = coloredBlock F f g z a := rfl
  have h := sandwich (I := Pair F X Y φ) (J := Pair F X' Y' φ)
    (U := fun k => Labels (Loop F X Y k.val)) (V := fun k => Labels (Loop F X' Y' k.val))
    core (fun p : Pair F X' Y' φ => basis (Loop F X' Y' p.val))
    (fun p : Pair F X Y φ => dual (Loop F X Y p.val)) z a y x
  rw [sub] at h
  exact h

/-- The joint extension selected by an internal circle coloring. -/
def extension (m : B → B) (n : C → C) {φ : E → Bool} (h : Fits (F m n).mate φ)
    (c : Fin (F m n).count → Bool) : G.Lift φ :=
  (((F m n).colors φ).symm ⟨c,h⟩).val

theorem extension_injective (m : B → B) (n : C → C) {φ : E → Bool} (h : Fits (F m n).mate φ) :
    Function.Injective (extension F m n h) := fun _ _ eq =>
  congrArg Subtype.val (((F m n).colors φ).symm.injective (Subtype.ext eq))

private theorem joint_plain {f : X.Hom X'} {g : Y.Hom Y'} (hf : Plain f) (hg : Plain g)
    {φ : E → Bool} (t : Joint G X' Y' φ) (s : Joint G X Y φ) :
    jointMap G f g φ t s = if t.1 = s.1 then
      ((hf.choose t.2.1.val s.2.1.val * hg.choose t.2.2.val s.2.2.val : ℚ) : ℂ) else 0 := by
  obtain ⟨u,i,j⟩ := t
  obtain ⟨v,a,b⟩ := s
  by_cases h : u = v
  · subst v
    simp only [jointMap,Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply,ite_true,
      hf.choose_spec.2,hg.choose_spec.2,Rat.cast_mul]
  · simp only [jointMap,Matrix.blockDiagonal'_apply_ne _ _ _ h,ite_eq_right h]

theorem coloredBlock_plain {f : X.Hom X'} {g : Y.Hom Y'} (hf : Plain f) (hg : Plain g)
    {φ : E → Bool} (z : Pair F X' Y' φ) (a : Pair F X Y φ) :
    coloredBlock F f g z a = fun c d =>
      if extension F (X'.mate z.val.1) (Y'.mate z.val.2) z.property c =
        extension F (X.mate a.val.1) (Y.mate a.val.2) a.property d then
        ((hf.choose z.val.1 a.val.1 * hg.choose z.val.2 a.val.2 : ℚ) : ℂ)
      else 0 := by
  ext c d
  exact joint_plain hf hg _ _

end Charts
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
