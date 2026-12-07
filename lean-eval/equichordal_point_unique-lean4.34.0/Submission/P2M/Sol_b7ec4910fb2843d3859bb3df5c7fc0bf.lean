import Submission.P2M.Context_57053cbd90a3427f9a7955d60f6e4f0a
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_source_fiber_eq_pair
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_inverse
import Submission.Theorems.Thm_Geometry_Equichordal_affine_source_fiber_ncard_two
import Mathlib.Data.Set.Card
import Mathlib.Tactic
                                                                              
                                                                 
                                                                      
                            
                     

open Geometry.Equichordal Set

private lemma source_degree (b : ℂ) (p : ℂ × ℂ)
    (hp : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0) :
    {q : ℂ × ℂ | CartesianAffineRelation b p q}.ncard = 2 := by
  have hc := affine_source_fiber_ncard_two b p hp
  obtain ⟨z, hz⟩ : {z : ℂ × ℂˣ | (affineRelationParam b z).1 = p}.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    omega
  let q := (affineRelationParam b z).2
  have hrel : CartesianAffineRelation b p q := by
    have h := ((affine_parameter_inverse b).1 (z.1, (z.2 : ℂ)) z.2.ne_zero).1
    change CartesianAffineRelation b (affineRelationParam b z).1
      (affineRelationParam b z).2 at h
    rwa [hz] at h
  have hp0 : p ≠ (b, 0) := by
    rintro rfl
    norm_num at hp
  obtain ⟨hne, hfiber⟩ := cartesian_affine_source_fiber_eq_pair b p q hrel hp0
  apply Set.ncard_eq_two.mpr
  exact ⟨q, - (2 : ℂ) • p - q, hne, Set.ext hfiber⟩

theorem _root_.P2M_Sol_b7ec4910fb2843d3859bb3df5c7fc0bf.solution (b : ℂ) :
    (∀ p : ℂ × ℂ, (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0 →
      {q : ℂ × ℂ | CartesianAffineRelation b p q}.ncard = 2) ∧
    (∀ q : ℂ × ℂ, (q.1 + b) ^ 2 + q.2 ^ 2 ≠ 0 →
      {p : ℂ × ℂ | CartesianAffineRelation b p q}.ncard = 2) := by
  refine ⟨source_degree b, ?_⟩
  intro q hq
  have he : {p : ℂ × ℂ | CartesianAffineRelation b p q} =
      {p : ℂ × ℂ | CartesianAffineRelation (-b) q p} := by
    ext p
    constructor <;> rintro ⟨hc, hx⟩ <;> constructor
    · simpa [add_comm] using hc
    · linear_combination -hx
    · simpa [add_comm] using hc
    · linear_combination -hx
  rw [he]
  exact source_degree (-b) q (by simpa using hq)

