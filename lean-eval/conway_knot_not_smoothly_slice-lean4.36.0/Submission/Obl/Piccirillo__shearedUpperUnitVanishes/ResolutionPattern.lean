-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ResolutionPattern.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Renumber
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColoredJoin

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Matrix Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Fourier
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical
noncomputable section

/-- A partial cube with its full set of resolutions. Each internal circle has
an ordinary label, while the external matching is fixed by the resolution. -/
structure Pattern (B : Type) where
  State : Type
  finiteState : Fintype State
  Inside : State → Type
  finiteInside : ∀ s, Fintype (Inside s)
  mate : State → B → B
  hom : State → ℤ
  shift : State → ℤ

namespace Pattern
open ColorBundle
attribute [local instance] finiteState finiteInside finiteGen fiberFinite Wiring.finiteLift

variable {B C E : Type}

def labelDegree {I : Type} [Fintype I] (x : I → Bool) : ℤ := ∑ i, if x i then -1 else 1

theorem labelDegree_sum {I J : Type} [Fintype I] [Fintype J] (x : I ⊕ J → Bool) :
    labelDegree x = labelDegree (fun i => x (.inl i)) + labelDegree (fun j => x (.inr j)) :=
  Fintype.sum_sum_type _

theorem labelDegree_count {I : Type} [Fintype I] (x : I → Bool) :
    labelDegree x = (Fintype.card I : ℤ) - 2 * (Nat.card {i // x i = true} : ℤ) := by
  have ht (i : I) : (if x i then -1 else 1 : ℤ) = 1 - 2 * (if x i then 1 else 0) := by
    cases x i <;> norm_num
  simp only [labelDegree,ht,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem labelDegree_loop {n : ℕ} (x : Fin n → Bool) : labelDegree x = Charts.loopDegree x := by
  rw [labelDegree_count, Charts.loopDegree, Fintype.card_fin]

def bundle (P : Pattern B) : ColorBundle B where
  Gen := (s : P.State) × (P.Inside s → Bool)
  finiteGen := inferInstance
  mate i := P.mate i.1
  h i := P.hom i.1
  q i := P.shift i.1 + labelDegree i.2

/-- In either interpretation of the labels, a fiber is indexed by the same
ordinary set of enhanced partial resolutions. The following entries convert
the character basis to the standard basis. -/
def coefficient (P : Pattern B) : Matrix P.bundle.Gen P.bundle.Gen ℂ :=
  Matrix.blockDiagonal' fun s => basis (P.Inside s)

theorem coefficient_same (P : Pattern B) (s : P.State) (y x : P.Inside s → Bool) :
    P.coefficient ⟨s,y⟩ ⟨s,x⟩ = tensorCoeff x y :=
  Matrix.blockDiagonal'_apply_eq (fun t => basis (P.Inside t)) s y x

theorem coefficient_diff (P : Pattern B) {s t : P.State} (h : s ≠ t)
    (y : P.Inside s → Bool) (x : P.Inside t → Bool) :
    P.coefficient ⟨s,y⟩ ⟨t,x⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun t => basis (P.Inside t)) y x h

def characters (P : Pattern B) : P.bundle.Hom P.bundle :=
  fun _φ z a => P.coefficient z.val a.val

variable {G : Wiring B C E} (F : Charts G) (P : Pattern B) (Q : Pattern C)

abbrev Seam (s : P.State) (t : Q.State) := Fin (F (P.mate s) (Q.mate t)).count

/-- Joining keeps both resolution choices. Its internal circles are the old
ones from the two pieces and the circles which close along the seam. -/
def sew : Pattern E where
  State := P.State × Q.State
  finiteState := inferInstance
  Inside u := (P.Inside u.1 ⊕ Q.Inside u.2) ⊕ Seam F P Q u.1 u.2
  finiteInside _ := inferInstance
  mate u := (F (P.mate u.1) (Q.mate u.2)).mate
  hom u := P.hom u.1 + Q.hom u.2
  shift u := P.shift u.1 + Q.shift u.2

/-- Group all labels of the same resolution in one tensor. -/
def index : (sew F P Q).bundle.Gen ≃ (F.joined P.bundle Q.bundle).Gen where
  toFun a := ⟨(⟨a.1.1,fun i => a.2 (.inl (.inl i))⟩,⟨a.1.2,fun i => a.2 (.inl (.inr i))⟩),
    fun i => a.2 (.inr i)⟩
  invFun a := ⟨(a.1.1.1,a.1.2.1),Sum.elim (Sum.elim a.1.1.2 a.1.2.2) a.2⟩
  left_inv := by
    rintro ⟨⟨s,t⟩,x⟩
    apply congrArg (fun l : (sew F P Q).Inside (s,t) → Bool =>
      (⟨(s,t),l⟩ : (sew F P Q).bundle.Gen))
    funext i
    rcases i with (i | j) | k <;> rfl
  right_inv := by rintro ⟨⟨⟨s,x⟩,⟨t,y⟩⟩,z⟩; rfl

def renumber : Renumber (sew F P Q).bundle (F.joined P.bundle Q.bundle) where
  index := index F P Q
  mate _ := rfl
  hom _ := rfl
  grade := by
    rintro ⟨⟨s,t⟩,x⟩
    change (P.shift s + labelDegree (fun i => x (.inl (.inl i)))) +
      (Q.shift t + labelDegree (fun i => x (.inl (.inr i)))) +
      Charts.loopDegree (fun i => x (.inr i)) = P.shift s + Q.shift t + _
    change _ = P.shift s + Q.shift t + labelDegree
      (I := (P.Inside s ⊕ Q.Inside t) ⊕ Seam F P Q s t) x
    rw [labelDegree_sum x,labelDegree_sum (fun i => x (.inl i)),← labelDegree_loop]
    abel

/-- The unreduced character matrix has full resolution blocks, including the
free loop tensor of each new seam. -/
theorem coefficient_sew (p : P.State × Q.State)
    (x y : (sew F P Q).Inside p → Bool) :
    (sew F P Q).coefficient ⟨p,y⟩ ⟨p,x⟩ =
      tensorCoeff (fun i : Seam F P Q p.1 p.2 => x (.inr i)) (fun i => y (.inr i)) *
        (P.coefficient ⟨p.1,fun i => y (.inl (.inl i))⟩ ⟨p.1,fun i => x (.inl (.inl i))⟩ *
         Q.coefficient ⟨p.2,fun i => y (.inl (.inr i))⟩ ⟨p.2,fun i => x (.inl (.inr i))⟩) := by
  refine ((sew F P Q).coefficient_same p y x).trans ?_
  rw [P.coefficient_same,Q.coefficient_same]
  unfold tensorCoeff
  change (∏ i : (P.Inside p.1 ⊕ Q.Inside p.2) ⊕ Seam F P Q p.1 p.2, eigenCoeff (x i) (y i)) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  ring

end Pattern
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
