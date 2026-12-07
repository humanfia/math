import Mathlib

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Set Function Topology
open scoped unitInterval

noncomputable section

abbrev Box (J : Type*) := J → I
abbrev Face (J : Type*) := J → Option Bool

variable {J : Type*}

def tip (b : Bool) : I := if b then 1 else 0

def cell (f : Face J) : Set (Box J) := {x | ∀ j b, f j = some b → x j = tip b}

def clamp (f : Face J) : C(Box J, Box J) where
  toFun x j := match f j with
    | none => x j
    | some b => tip b
  continuous_toFun := continuous_pi fun j ↦ by
    cases f j <;> first | exact continuous_const | exact continuous_apply j

theorem clamp_mem (f : Face J) (x : Box J) : clamp f x ∈ cell f := by
  intro j b h
  simp [clamp,h]

theorem clamp_eq {f : Face J} {x : Box J} (h : x ∈ cell f) : clamp f x = x := by
  funext j
  cases hj : f j with
  | none => simp [clamp,hj]
  | some b => simp [clamp,hj,h j b hj]

variable [Fintype J]

def faceWeight (f : Face J) (x : Box J) : I :=
  ∏ j, match f j with
    | none => 1
    | some true => x j
    | some false => σ (x j)

theorem continuous_faceWeight (f : Face J) : Continuous (faceWeight f) := by
  apply continuous_finsetProd
  intro j _
  cases f j with
  | none => exact continuous_const
  | some b => cases b
              · exact unitInterval.continuous_symm.comp (continuous_apply j)
              · exact continuous_apply j

theorem faceWeight_mem {f : Face J} {x : Box J} (h : x ∈ cell f) : faceWeight f x = 1 := by
  apply Finset.prod_eq_one
  intro j _
  cases hj : f j with
  | none => rfl
  | some b => cases b <;> simp [h j _ hj, tip]

def freeCoords (f : Face J) : Finset J := Finset.univ.filter (fun j ↦ f j = none)

def dimFace (f : Face J) : ℕ := (freeCoords f).card

def walls (f : Face J) : Set (Box J) :=
  {x | ∃ j b, f j = none ∧ x j = tip b}

theorem wall_lower_cell [DecidableEq J] (f : Face J) {x : Box J} (hx : x ∈ cell f) (hb : x ∈ walls f) :
    ∃ e : Face J, dimFace e < dimFace f ∧ x ∈ cell e := by
  obtain ⟨j,b,hj,hxj⟩ := hb
  let e := Function.update f j (some b)
  refine ⟨e, Finset.card_lt_card ?_, ?_⟩
  · refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
    · intro i hi
      simp only [freeCoords,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      by_cases he : i = j
      · simp [e,he] at hi
      · simpa [e,Function.update_of_ne he] using hi
    · exact ⟨j, by simp [freeCoords,hj], by simp [freeCoords,e]⟩
  · intro i c h
    by_cases he : i = j
    · subst i
      have hc : b = c := by simpa [e] using h
      exact hc ▸ hxj
    · exact hx i c (by simpa [e,Function.update_of_ne he] using h)

/-- Outside a face containing the whole projected cell, a correction supported
away from its walls either has weight zero or is evaluated on a wall. -/
theorem clamp_other {f e : Face J} (hne : ¬ cell f ⊆ cell e) {x : Box J} (hx : x ∈ cell e) :
    faceWeight f x = 0 ∨ clamp f x ∈ walls f := by
  classical
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hne
  change ¬ ∀ i b, e i = some b → y i = tip b at hy'
  push Not at hy'
  obtain ⟨j,b,hj,hb⟩ := hy'
  cases h : f j with
  | none =>
    right
    exact ⟨j,b,h, by simpa [clamp,h] using hx j b hj⟩
  | some c =>
    have hne' : c ≠ b := by rintro rfl; exact hb (hy j c h)
    left
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [h,hx j b hj]
    cases b <;> cases c <;> simp_all [tip]

end
end Submission.Obl.Configuration__existsPoweredPairDirection
