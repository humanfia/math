import Submission.P2M.Context_9936c6e1c64841b2a4e02c8f91282a73
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_relation_serial
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_history_compact
import Mathlib.Logic.Function.Iterate
                                                                             
                                                                             
                                     

open Geometry.Equichordal Function Topology

private theorem finite_serial_history {X : Type*} (R : X → X → Prop)
    (hnext : ∀ x, ∃ y, R x y) (hprev : ∀ y, ∃ x, R x y)
    (n : ℕ) (i : Fin (n + 1)) (p : X) :
    ∃ h : Fin (n + 1) → X, h i = p ∧ ∀ j : Fin n, R (h j.castSucc) (h j.succ) := by
  classical
  choose f hf using hnext
  choose g hg using hprev
  let h : Fin (n + 1) → X := fun j =>
    if j.val ≤ i.val then g^[i.val-j.val] p else f^[j.val-i.val] p
  refine ⟨h,by simp [h],?_⟩
  intro j
  dsimp only [h,Fin.val_castSucc,Fin.val_succ]
  by_cases hj : j.val + 1 ≤ i.val
  · have hj' : j.val ≤ i.val := by omega
    have he : i.val - j.val = (i.val - (j.val + 1)) + 1 := by omega
    rw [if_pos hj',if_pos hj,he,Function.iterate_succ_apply']
    exact hg (g^[i.val-(j.val+1)] p)
  · by_cases hj' : j.val ≤ i.val
    · have he : j.val = i.val := by omega
      rw [if_pos hj',if_neg hj]
      simpa [he] using hf p
    · have he : j.val + 1 - i.val = (j.val - i.val) + 1 := by omega
      rw [if_neg hj',if_neg hj,he,Function.iterate_succ_apply']
      exact hf (f^[j.val-i.val] p)

theorem _root_.P2M_Sol_aa59970f76af491bbf0a33cd8fa6cfcf.solution (b : ℂ) (n : ℕ) (i : Fin (n + 1)) :
    IsProperMap (fun h : CartesianProjectiveHistory b n => h.val i) ∧
    Function.Surjective (fun h : CartesianProjectiveHistory b n => h.val i) := by
  refine ⟨(cartesian_projective_history_compact b n).2.2.2.1 i, ?_⟩
  intro p
  obtain ⟨hn,hp⟩ := cartesian_projective_relation_serial b
  obtain ⟨h,hi,hr⟩ := finite_serial_history (CartesianProjectiveRelation b) hn hp n i p
  exact ⟨⟨h,hr⟩,hi⟩

