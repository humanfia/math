import Submission.Obl.RankRibbonCutBoundary.Model

namespace Submission.Obl.RankRibbonCutBoundary

theorem mk_inverseWord {n : ℕ} (C : List (Fin n × Bool)) :
    FreeGroup.mk (inverseWord C) = (FreeGroup.mk C)⁻¹ := by
  rw [FreeGroup.inv_mk]
  simp [inverseWord, FreeGroup.invRev, List.map_reverse]

theorem exists_nonempty_spelling {n : ℕ} (z : Fin n × Bool)
    (a : FreeGroup (Fin n)) :
    ∃ C : List (Fin n × Bool), C ≠ [] ∧ FreeGroup.mk C = a := by
  refine ⟨[z] ++ inverseWord [z] ++ a.toWord, by simp, ?_⟩
  simp only [← FreeGroup.mul_mk, mk_inverseWord, FreeGroup.mk_toWord]
  group

theorem mk_reverse_blocks {n K : ℕ}
    (B : Option (Fin K) → List (Fin n × Bool))
    (C : Fin K → List (Fin n × Bool)) (a : Fin K → FreeGroup (Fin n))
    (hC : ∀ i, FreeGroup.mk (C i) = a i) (I : List (Fin K)) :
    FreeGroup.mk (I.reverse.flatMap (fun i =>
      C i ++ B (some i) ++ inverseWord (C i))) =
      ((I.map (fun i => a i * (FreeGroup.mk (B (some i)))⁻¹ * (a i)⁻¹)).prod)⁻¹ := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_cons, List.prod_cons]
    rw [← FreeGroup.mul_mk, ih]
    simp only [← FreeGroup.mul_mk, mk_inverseWord, hC, mul_inv_rev, inv_inv]
    group

theorem cutWord_null {n K : ℕ}
    (B : Option (Fin K) → List (Fin n × Bool))
    (C : Fin K → List (Fin n × Bool)) (a : Fin K → FreeGroup (Fin n))
    (hC : ∀ i, FreeGroup.mk (C i) = a i)
    (h : (List.ofFn (fun i =>
      a i * (FreeGroup.mk (B (some i)))⁻¹ * (a i)⁻¹)).prod = FreeGroup.mk (B none)) :
    FreeGroup.mk (cutWord B C) = 1 := by
  unfold cutWord
  rw [← FreeGroup.mul_mk, mk_reverse_blocks B C a hC]
  simp only [← List.ofFn_eq_map, h, mul_inv_cancel]

end Submission.Obl.RankRibbonCutBoundary
