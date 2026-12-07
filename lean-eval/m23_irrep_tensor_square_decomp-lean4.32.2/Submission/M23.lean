import Mathlib

namespace Submission.M23

abbrev Point := Fin 23

def generatorA : Equiv.Perm Point where
  toFun :=
    ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0]
  invFun :=
    ![22, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  left_inv := by decide
  right_inv := by decide

def generatorB : Equiv.Perm Point where
  toFun :=
    ![0, 1, 16, 12, 3, 5, 8, 17, 2, 6, 11, 22, 13, 18, 19, 14, 9, 10, 4, 21, 15, 20, 7]
  invFun :=
    ![0, 1, 8, 4, 18, 5, 9, 22, 6, 16, 17, 10, 3, 12, 15, 20, 2, 7, 13, 14, 21, 19, 11]
  left_inv := by decide
  right_inv := by decide

def group : Subgroup (Equiv.Perm Point) :=
  Subgroup.closure {generatorA, generatorB}

abbrev GroupType := group

def stabilizerGenerator1 : Equiv.Perm Point where
  toFun :=
    ![0, 1, 17, 21, 3, 20, 13, 19, 11, 6, 9, 22, 10, 5, 16, 4, 2, 8, 7, 15, 12, 18, 14]
  invFun :=
    ![0, 1, 16, 4, 15, 13, 9, 18, 17, 10, 12, 8, 20, 6, 22, 19, 14, 2, 21, 7, 5, 3, 11]
  left_inv := by decide
  right_inv := by decide

def stabilizerGenerator2 : Equiv.Perm Point where
  toFun :=
    ![0, 1, 6, 11, 12, 16, 3, 10, 19, 22, 20, 2, 21, 4, 14, 5, 17, 15, 7, 8, 18, 13, 9]
  invFun :=
    ![0, 1, 11, 6, 13, 15, 2, 18, 19, 22, 7, 3, 4, 21, 14, 17, 5, 16, 20, 8, 10, 12, 9]
  left_inv := by decide
  right_inv := by decide

def stabilizerGroup : Subgroup (Equiv.Perm Point) :=
  Subgroup.closure {stabilizerGenerator1, stabilizerGenerator2}

def firstStabilizerWord : List Int :=
  [1, -2, 1, 1, 1, -2, 1, 1, 1, -1, -1, -1, -1, -2, 1, 1, 1,
    1, 2, -1, -1, 2, 1, -2, -1, 1, 1, 2, 1, -2, -2, 1, 1, 1]

def secondStabilizerWord : List Int :=
  [-1, -1, -1, 2, 1, 1, 1, 1, 1, 1, 2, 1, -2, -2, 1, 1, 1, 1,
    2, -1, -1, 2, 1, -2, -1, 1, 1, 2, 1, -2, -2, 1, 1, 1]

def letter : Int → Equiv.Perm Point
  | 1 => generatorA
  | -1 => generatorA⁻¹
  | 2 => generatorB
  | -2 => generatorB⁻¹
  | _ => 1

def evaluateWord (w : List Int) : Equiv.Perm Point :=
  (w.map letter).prod

theorem evaluate_firstStabilizerWord :
    evaluateWord firstStabilizerWord = stabilizerGenerator1 := by
  set_option maxRecDepth 100000 in
    decide

theorem evaluate_secondStabilizerWord :
    evaluateWord secondStabilizerWord = stabilizerGenerator2 := by
  set_option maxRecDepth 100000 in
    decide

theorem letter_mem_group (i : Int) : letter i ∈ group := by
  rcases i with n | n
  · rcases n with _ | n
    · exact group.one_mem
    · rcases n with _ | n
      · exact Subgroup.subset_closure (by simp [letter])
      · rcases n with _ | n
        · exact Subgroup.subset_closure (by simp [letter])
        · exact group.one_mem
  · rcases n with _ | n
    · exact group.inv_mem (Subgroup.subset_closure (by simp))
    · rcases n with _ | n
      · exact group.inv_mem (Subgroup.subset_closure (by simp))
      · exact group.one_mem

theorem evaluateWord_mem_group (w : List Int) : evaluateWord w ∈ group := by
  induction w with
  | nil => exact group.one_mem
  | cons i w ih =>
      simpa [evaluateWord] using group.mul_mem (letter_mem_group i) ih

theorem stabilizerGenerator1_mem_group : stabilizerGenerator1 ∈ group := by
  rw [← evaluate_firstStabilizerWord]
  exact evaluateWord_mem_group _

theorem stabilizerGenerator2_mem_group : stabilizerGenerator2 ∈ group := by
  rw [← evaluate_secondStabilizerWord]
  exact evaluateWord_mem_group _

theorem stabilizerGroup_le_group : stabilizerGroup ≤ group := by
  rw [stabilizerGroup, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact stabilizerGenerator1_mem_group
  · exact stabilizerGenerator2_mem_group

theorem stabilizerGroup_fixes_zero_one (g : stabilizerGroup) :
    (g : Equiv.Perm Point) 0 = 0 ∧ (g : Equiv.Perm Point) 1 = 1 := by
  refine Subgroup.closure_induction
    (p := fun g : Equiv.Perm Point => fun _ => g 0 = 0 ∧ g 1 = 1) ?_ ?_ ?_ ?_ g.property
  · rintro g (rfl | rfl) <;> decide
  · simp
  · rintro x y hx hy hxp hyp
    simp [hxp.1, hxp.2, hyp.1, hyp.2]
  · rintro x hx hxp
    constructor
    · rw [Equiv.Perm.coe_inv, Equiv.symm_apply_eq]
      exact hxp.1.symm
    · rw [Equiv.Perm.coe_inv, Equiv.symm_apply_eq]
      exact hxp.2.symm

end Submission.M23
