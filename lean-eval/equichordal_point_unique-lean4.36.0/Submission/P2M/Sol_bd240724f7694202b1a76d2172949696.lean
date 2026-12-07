import Submission.P2M.Context_d825d1dda05e4db68b376da35e0a3a9e
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_analytic_identities
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_fiber_ncard_two
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_reversal_iff
import Mathlib.Tactic
                                                                      
                                                                                 
                                                                                    
                                                                          
                                                                           
                     

open Geometry.Equichordal Set

private theorem reverse_relation (b : ℂ) (p q : CP2) :
    CartesianProjectiveRelation b p q ↔ CartesianProjectiveRelation (-b) q p := by
  constructor
  · rintro ⟨u, v, rfl, rfl, h⟩
    exact ⟨v, u, rfl, rfl, (cartesian_homogeneous_reversal_iff b u.val v.val).mp h⟩
  · rintro ⟨v, u, rfl, rfl, h⟩
    exact ⟨u, v, rfl, rfl, (cartesian_homogeneous_reversal_iff b u.val v.val).mpr h⟩

theorem _root_.P2M_Sol_bd240724f7694202b1a76d2172949696.solution (b : ℂ) (q : ℂ × ℂ) (hq : q ∈ fanPredecessorDomain b) :
    (∀ s : Bool, CartesianProjectiveRelation b
      (affineToCP2 (semiProjectivePoint b
        (fanPredecessor b s q).1 (fanPredecessor b s q).2))
      (affineToCP2 (semiProjectivePoint b q.1 q.2))) ∧
    Function.Injective (fun s : Bool => affineToCP2
      (semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2)) ∧
    ∀ p : CP2,
      CartesianProjectiveRelation b p (affineToCP2 (semiProjectivePoint b q.1 q.2)) ↔
        ∃! s : Bool, p = affineToCP2 (semiProjectivePoint b
          (fanPredecessor b s q).1 (fanPredecessor b s q).2) := by
  let w := fanSlopeTransfer b q.1 * q.2
  have hw : fanDirectionFunction w ^ 2 * (1 + w ^ 2) = 1 :=
    fanDirectionFunction_analytic_identities.2.2.2.2 w hq.2
  have hwne : 1 + w ^ 2 ≠ 0 := by
    intro he
    simp [he] at hw
  have hqy : (q.1 - b) * q.2 = (q.1 + b) * w := by
    dsimp [w, fanSlopeTransfer]
    field_simp [hq.1]
  have hd : ((semiProjectivePoint b q.1 q.2).1 - (-b)) ^ 2 +
      (semiProjectivePoint b q.1 q.2).2 ^ 2 ≠ 0 := by
    change (q.1 - -b) ^ 2 + ((q.1 - b) * q.2) ^ 2 ≠ 0
    rw [hqy, sub_neg_eq_add]
    have he : (q.1 + b) ^ 2 + ((q.1 + b) * w) ^ 2 =
        (q.1 + b) ^ 2 * (1 + w ^ 2) := by ring
    rw [he]
    exact mul_ne_zero (pow_ne_zero 2 hq.1) hwne
  have hfull := (cartesian_projective_affine_fiber_ncard_two (-b)
    (semiProjectivePoint b q.1 q.2) hd).1
  have hc := cartesian_projective_affine_chart b
  have hf := fanPredecessor_complete_fiber b q hq
  have hi := hc.1.injective.comp hf.2.1
  refine ⟨fun s => (hc.2.2 _ _).mpr (hf.1 s), hi, ?_⟩
  intro p
  constructor
  · intro hp
    have hm : p ∈ {p : CP2 | CartesianProjectiveRelation (-b)
        (affineToCP2 (semiProjectivePoint b q.1 q.2)) p} :=
      (reverse_relation b _ _).mp hp
    rw [hfull] at hm
    obtain ⟨a, _, rfl⟩ := hm
    obtain ⟨s, hs, _⟩ := (hf.2.2 a).mp ((hc.2.2 _ _).mp hp)
    refine ⟨s, congrArg affineToCP2 hs, ?_⟩
    intro t ht
    exact hi (ht.symm.trans (congrArg affineToCP2 hs))
  · rintro ⟨s, rfl, _⟩
    exact (hc.2.2 _ _).mpr (hf.1 s)

