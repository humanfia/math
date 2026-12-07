import Mathlib

namespace Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie

open Set

/-- Cross isolated heights in descending order and fill the gaps by regular transport. -/
theorem descend_finite {P : ℝ → Prop} (S : Finset ℝ) {a b : ℝ}
    (hab : a < b) (inside : ∀ c ∈ S, c ∈ Ioo a b)
    (regular : ∀ u v, a ≤ u → v ≤ b → u < v →
      (∀ c ∈ S, c ∉ Icc u v) → P v → P u)
    (cross : ∀ c ∈ S, ∀ ε : ℝ, 0 < ε →
      ∃ r ∈ Ioo (0 : ℝ) ε, P (c+r) → P (c-r)) :
    P b → P a := by
  classical
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    exact regular a b le_rfl le_rfl hab (by simp)
  | insert c S lower ih =>
    have cMem := Finset.mem_insert_self c S
    obtain ⟨ac, cb⟩ := inside c cMem
    -- The previously crossed height and the greatest lower event leave room on both sides.
    let below := insert a S
    have ne : below.Nonempty := Finset.insert_nonempty _ _
    let m := below.max' ne
    have am : a ≤ m := Finset.le_max' _ _ (Finset.mem_insert_self a S)
    have mc : m < c := by
      rcases Finset.mem_insert.mp (below.max'_mem ne) with e | h
      · exact e.trans_lt ac
      · exact lower _ h
    obtain ⟨r, hr, step⟩ := cross c cMem (min (b-c) (c-m))
      (lt_min (sub_pos.mpr cb) (sub_pos.mpr mc))
    have left : m < c-r := by linarith [lt_of_lt_of_le hr.2 (min_le_right (b-c) (c-m))]
    have right : c+r < b := by linarith [lt_of_lt_of_le hr.2 (min_le_left (b-c) (c-m))]
    have near : P b → P (c+r) := by
      apply regular (c+r) b (by linarith [hr.1]) le_rfl right
      intro k hk hgap
      rcases Finset.mem_insert.mp hk with rfl | hk
      · linarith [hgap.1, hr.1]
      · linarith [lower k hk, hgap.1, hr.1]
    have farther : P (c-r) → P a := by
      apply ih (am.trans_lt left)
      · intro k hk
        exact ⟨(inside k (Finset.mem_insert_of_mem hk)).1,
          (Finset.le_max' below k (Finset.mem_insert_of_mem hk)).trans_lt left⟩
      · intro u v hu hv huv hdis
        apply regular u v hu (by linarith [hr.1]) huv
        intro k hk hgap
        rcases Finset.mem_insert.mp hk with rfl | hk
        · linarith [hgap.2, hr.1]
        · exact hdis k hk hgap
      · exact fun k hk => cross k (Finset.mem_insert_of_mem hk)
    exact fun h => farther (step (near h))

end Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie
