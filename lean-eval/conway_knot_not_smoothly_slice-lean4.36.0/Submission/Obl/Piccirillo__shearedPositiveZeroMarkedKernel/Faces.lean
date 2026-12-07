import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Diagram

/-! Filter the marked kernel by the first positive crossing with bit one.
Each new layer is an ordinary resolution face of the original cube. -/

namespace Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedDoubleZeroExact

def vertical : Resolution braid := fun j => decide (word[j] < 0)
def Raised (s : Resolution braid) := ∃ j, vertical j = false ∧ s j = true

def selected : List (Crossing braid) := [3, 4, 5, 14, 15, 50]

def base : Face braid := ⟨selected.map (fun j => (j,false)), []⟩
def lowFace := (base.fix 51 false).fix 58 true
def highFace := base.fix 51 true

def Region (a : Enhancement braid) :=
  (¬ (a.1 51 = false ∧ a.1 58 = false)) ∧
  ∀ k : Crossing braid, k.val ∈ selected.map Fin.val → a.1 k = false

def Upper (a : Enhancement braid) := Region a ∧ Raised a.1

private theorem base_iff (a : Enhancement braid) :
    base.Mem a ↔ ∀ k : Crossing braid, k.val ∈ selected.map Fin.val → a.1 k = false := by
  constructor
  · intro h k hk
    obtain ⟨j,hj,hjk⟩ := List.mem_map.mp hk
    obtain rfl : j = k := Fin.ext hjk
    exact h.1 _ (List.mem_map_of_mem hj)
  · intro h
    refine ⟨?_, by simp [base, Face.Pinned]⟩
    rintro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact h j (List.mem_map_of_mem hj)

def EnoughRaised (F : Face braid) :=
  F.Clean → (cube braid).Enough (fun a => F.Mem a ∧ Raised a.1)

theorem split_positive (F : Face braid) (j : Crossing braid) (pos : vertical j = false)
    (lo : EnoughRaised (F.fix j false)) (hi : (F.fix j true).Good) : EnoughRaised F := by
  intro hc
  apply GradedMatrix.cut (L := fun a => (F.fix j false).Mem a ∧ Raised a.1)
    (H := (F.fix j true).Mem)
  · intro a
    simp only [Face.mem_fix]
    cases hb : a.1 j with
    | false => simp
    | true => simp [show Raised a.1 from ⟨j,pos,hb⟩]
  · intro x y hx hy
    exact Face.noBack ((F.mem_fix ..).mp hx).1 ((F.mem_fix ..).mp hy.1).1
  · exact lo (F.clean_fix hc ..)
  · exact hi (F.clean_fix hc ..)

theorem end_positive (F : Face braid)
    (h : ∀ j, vertical j = false → F.upper j = false) : EnoughRaised F := by
  intro _
  apply (cube braid).empty
  rintro a ⟨⟨hm,j,hj,hv⟩,_,_⟩
  have he := F.le_upper hm.1 j hv
  simp [h j hj] at he

theorem join_faces (lo : EnoughRaised lowFace) (hi : EnoughRaised highFace) :
    (cube braid).Enough Upper := by
  have hc : base.Clean := ⟨by simp [base], by simp [base]⟩
  apply GradedMatrix.cut (L := fun a => lowFace.Mem a ∧ Raised a.1)
    (H := fun a => highFace.Mem a ∧ Raised a.1)
  · intro a
    simp only [Upper, Region, lowFace, highFace, Face.mem_fix, base_iff]
    cases a.1 51 <;> cases a.1 58 <;> simp
  · intro x y hx hy
    exact Face.noBack ((base.mem_fix ..).mp hx.1).1
      ((base.mem_fix ..).mp (((base.fix 51 false).mem_fix ..).mp hy.1).2).1
  · exact lo ((base.fix 51 false).clean_fix (base.clean_fix hc ..) ..)
  · exact hi (base.clean_fix hc ..)

end Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel
