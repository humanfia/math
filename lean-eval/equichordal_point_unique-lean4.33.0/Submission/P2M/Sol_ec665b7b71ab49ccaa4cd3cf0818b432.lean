import Submission.P2M.Context_7509babbc71e4ec2bbf44f431776b066
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_analytic_identities
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_fiber_ncard_two
import Mathlib.Tactic
                                                                                 
                                                                         
                     

open Geometry.Equichordal Set

private theorem direction_relation (b x w a : ℂ) (ha : a ^ 2 * (1 + w ^ 2) = 1) :
    CartesianAffineRelation b (-x + a, (-x + a - b) * w) (x, (x + b) * w) := by
  constructor
  · change (-x + a + x) ^ 2 + ((-x + a - b) * w + (x + b) * w) ^ 2 = 1
    calc
      _ = a ^ 2 * (1 + w ^ 2) := by ring
      _ = 1 := ha
  · change (-x + a) * ((x + b) * w) - ((-x + a - b) * w) * x =
      b * ((-x + a - b) * w + (x + b) * w)
    ring

theorem _root_.P2M_Sol_ec665b7b71ab49ccaa4cd3cf0818b432.solution (b : ℂ) (q : ℂ × ℂ) (hq : q ∈ fanPredecessorDomain b) :
    (∀ s : Bool, CartesianAffineRelation b
      (semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2)
      (semiProjectivePoint b q.1 q.2)) ∧
    Function.Injective (fun s : Bool ↦
      semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2) ∧
    ∀ p : ℂ × ℂ,
      CartesianAffineRelation b p (semiProjectivePoint b q.1 q.2) ↔
        ∃! s : Bool, p = semiProjectivePoint b (fanPredecessor b s q).1
          (fanPredecessor b s q).2 := by
  let w := fanSlopeTransfer b q.1 * q.2
  let a := fanDirectionFunction w
  have hx : q.1 + b ≠ 0 := hq.1
  have hw : ‖w‖ < 1 := hq.2
  have ha : a ^ 2 * (1 + w ^ 2) = 1 :=
    fanDirectionFunction_analytic_identities.2.2.2.2 w hw
  have hane : a ≠ 0 := by
    intro h
    simpa [h] using ha
  have hwne : 1 + w ^ 2 ≠ 0 := by
    intro h
    simpa [h] using ha
  have hqy : (q.1 - b) * q.2 = (q.1 + b) * w := by
    dsimp [w, fanSlopeTransfer]
    field_simp
  have hphase : semiProjectivePoint b q.1 q.2 = (q.1, (q.1 + b) * w) :=
    Prod.ext rfl hqy
  let f : Bool → ℂ × ℂ := fun s ↦
    semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2
  have hf (s : Bool) : CartesianAffineRelation b (f s) (semiProjectivePoint b q.1 q.2) := by
    rw [hphase]
    change CartesianAffineRelation b
      (-q.1 + (if s then 1 else -1) * a,
        (-q.1 + (if s then 1 else -1) * a - b) * w) (q.1, (q.1 + b) * w)
    apply direction_relation
    cases s <;> simpa using ha
  have hne : f true ≠ f false := by
    intro h
    have H := congrArg Prod.fst h
    change -q.1 + 1 * a = -q.1 + (-1) * a at H
    apply hane
    linear_combination (1 / 2 : ℂ) * H
  have hinj : Function.Injective f := by
    intro s t h
    cases s <;> cases t
    · rfl
    · exact False.elim (hne h.symm)
    · exact False.elim (hne h)
    · rfl
  have hdisc : ((semiProjectivePoint b q.1 q.2).1 + b) ^ 2 +
      (semiProjectivePoint b q.1 q.2).2 ^ 2 ≠ 0 := by
    rw [hphase]
    change (q.1 + b) ^ 2 + ((q.1 + b) * w) ^ 2 ≠ 0
    have H : (q.1 + b) ^ 2 + ((q.1 + b) * w) ^ 2 =
        (q.1 + b) ^ 2 * (1 + w ^ 2) := by ring
    rw [H]
    exact mul_ne_zero (pow_ne_zero 2 hx) hwne
  let S : Set (ℂ × ℂ) := {p | CartesianAffineRelation b p (semiProjectivePoint b q.1 q.2)}
  have hcard : S.ncard = 2 :=
    (cartesian_affine_fiber_ncard_two b).2 (semiProjectivePoint b q.1 q.2) hdisc
  have hfinite : S.Finite := finite_of_ncard_ne_zero (by omega)
  have hsub : {f true, f false} ⊆ S := by
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact hf true
    · exact hf false
  have hset : S = {f true, f false} :=
    (eq_of_subset_of_ncard_le hsub (by rw [hcard, ncard_pair hne]) hfinite).symm
  refine ⟨hf, hinj, ?_⟩
  intro p
  constructor
  · intro hp
    have hpS : p ∈ S := hp
    rw [hset] at hpS
    obtain ⟨s, hs⟩ : ∃ s : Bool, p = f s := by
      simp only [mem_insert_iff, mem_singleton_iff] at hpS
      rcases hpS with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    exact ⟨s, hs, fun t ht ↦ hinj (ht.symm.trans hs)⟩
  · rintro ⟨s, hs, _⟩
    rw [hs]
    exact hf s

