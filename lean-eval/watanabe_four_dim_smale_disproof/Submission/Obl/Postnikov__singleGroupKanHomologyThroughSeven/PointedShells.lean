import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.Shells

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.KanPostnikovSection Submission.Lib.SimplicialConnectedCover

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
universe u
noncomputable section

variable {X : SSet.{u}} {x : X _⦋0⦌} {n : ℕ}

/-- This tuple of based simplices is the boundary of a simplex. -/
def Fills (a : Fin (n+2) → X.PtSimplex n x) : Prop :=
  ∃ f : Δ[n+1] ⟶ X, ∀ i, SSet.stdSimplex.δ i ≫ f = (a i).map

theorem homotopy_face_const {a b : X.PtSimplex (n+1) x} (H : a.Homotopy b) (i : Fin (n+2)) :
    SSet.stdSimplex.δ i ▷ Δ[1] ≫ H.h = SSet.const x := by
  rw [← boundary.ι_ι i, comp_whiskerRight_assoc, H.rel]
  simp

theorem fills_of_homotopies [KanComplex X] {a b : Fin (n+3) → X.PtSimplex (n+1) x}
    (H : ∀ i, (a i).Homotopy (b i)) : Fills a ↔ Fills b := by
  obtain ⟨g,hg⟩ := glueFaceHomotopies (fun i ↦ (H i).h) (by
    intro i j h
    rw [homotopy_face_const, homotopy_face_const])
  have h₀ (i : Fin (n+3)) : boundary.ι i ≫ ι₀ ≫ g = (a i).map := by
    rw [← ι₀_comp_assoc, hg, (H i).h₀]
  have h₁ (i : Fin (n+3)) : boundary.ι i ≫ ι₁ ≫ g = (b i).map := by
    rw [← ι₁_comp_assoc, hg, (H i).h₁]
  constructor <;> rintro ⟨f,hf⟩
  · obtain ⟨t,ht,hs,_⟩ := extendHomotopy (boundary (n+2)).ι (terminal.from X) 0 f g
      (terminal.from _) (boundary.hom_ext (fun i ↦ by simpa [hf] using (h₀ i).symm))
      (Subsingleton.elim ..) (Subsingleton.elim ..)
    refine ⟨ι₁ ≫ t, fun i ↦ ?_⟩
    rw [← boundary.ι_ι, Category.assoc, ← ι₁_comp_assoc, hs, h₁]
  · obtain ⟨t,ht,hs,_⟩ := extendHomotopy (boundary (n+2)).ι (terminal.from X) 1 f g
      (terminal.from _) (boundary.hom_ext (fun i ↦ by simpa [hf] using (h₁ i).symm))
      (Subsingleton.elim ..) (Subsingleton.elim ..)
    refine ⟨ι₀ ≫ t, fun i ↦ ?_⟩
    rw [← boundary.ι_ι, Category.assoc, ← ι₀_comp_assoc, hs, h₀]

/-- On a finite product, invariance under changing any coordinate descends to the
product of the quotients, even for a generating relation. -/
theorem finite_quot_congr {I S : Type*} [Fintype I] {r : S → S → Prop}
    (P : (I → S) → Prop) (h : ∀ a b, (∀ i, r (a i) (b i) ∨ a i = b i) → (P a ↔ P b))
    {a b : I → S} (hab : ∀ i, Quot.mk r (a i) = Quot.mk r (b i)) : P a ↔ P b := by
  classical
  have one (f : I → S) (i : I) (s t : S) (hst : Quot.mk r s = Quot.mk r t) :
      P (Function.update f i s) ↔ P (Function.update f i t) := by
    let p : Quot r → Prop := Quot.lift (fun v ↦ P (Function.update f i v)) (by
      intro u v huv
      apply propext (h _ _ ?_)
      intro j
      by_cases hj : j = i
      · subst j
        exact Or.inl (by simpa using huv)
      · exact Or.inr (by simp [Function.update_of_ne hj]))
    exact Iff.of_eq (congrArg p hst)
  have hs (s : Finset I) : P a ↔ P (fun i ↦ if i ∈ s then b i else a i) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      convert one (fun j ↦ if j ∈ s then b j else a j) i (a i) (b i) (hab i) using 2 <;>
        funext j <;> by_cases hj : j = i <;> simp [hj, hi, Function.update]
  simpa using hs Finset.univ

theorem fills_congr [KanComplex X] {a b : Fin (n+3) → X.PtSimplex (n+1) x}
    (h : ∀ i, (a i).homotopyClass = (b i).homotopyClass) : Fills a ↔ Fills b :=
  finite_quot_congr Fills (fun _ _ hab ↦ fills_of_homotopies (fun i ↦
    ((hab i).elim id fun he ↦ ⟨RelativeMorphism.Homotopy.ofEq he⟩).some)) h

end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
