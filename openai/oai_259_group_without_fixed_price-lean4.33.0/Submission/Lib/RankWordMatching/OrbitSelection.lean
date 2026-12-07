/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.CycleLists

/-! Selecting a cyclic match which avoids the distinguished last port. -/

namespace Submission.Lib.RankWordMatching

variable {D : Type*}

def orbitList (ρ : Equiv.Perm D) (a : D) (count : ℕ) : List D :=
  List.ofFn (fun i : Fin count => (ρ ^ i.val) a)

theorem orbitList_eq_take (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) (a : D) (ha : R.head? = some a)
    (count : ℕ) (hcount : count ≤ R.length) :
    orbitList ρ a count = R.take count := by
  apply List.ext_getElem
  · simp [orbitList, hcount]
  · intro i hi hj
    have hiCount : i < count := by simpa [orbitList] using hi
    simp only [orbitList, List.getElem_ofFn, List.getElem_take]
    exact (getElem_eq_port_pow R ρ hρ a ha i (by omega)).symm

theorem orbitList_eq_rotated_take (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) (a : D) (ha : a ∈ R)
    (count : ℕ) (hcount : count ≤ R.length) :
    ∃ start : ℕ, start < R.length ∧
      orbitList ρ a count = (R.rotate start).take count := by
  obtain ⟨pre, post, hR⟩ := List.mem_iff_append.mp ha
  have hrot : R.rotate pre.length = a :: (post ++ pre) := by
    rw [hR, List.rotate_append_length_eq]
    rfl
  refine ⟨pre.length, ?_, ?_⟩
  · rw [hR, List.length_append, List.length_cons]
    omega
  · exact orbitList_eq_take (R.rotate pre.length) ρ
      (rotate_preserves_port_order R ρ hρ pre.length) a (by rw [hrot]; rfl) count
      (by simpa using hcount)

/-- Avoiding the last port prevents both wrapping around the linear cut
and reaching its last exterior occurrence. -/
theorem orbit_avoids_last_linear (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) (a : D) (ha : a ∈ R)
    (count : ℕ) (hcount : count ≤ R.length)
    (havoid : R.getLast (List.ne_nil_of_mem ha) ∉ orbitList ρ a count) :
    ∃ start : ℕ, start + count < R.length ∧
      orbitList ρ a count = (R.drop start).take count := by
  obtain ⟨pre, post, hR⟩ := List.mem_iff_append.mp ha
  have hrot : R.rotate pre.length = a :: (post ++ pre) := by
    rw [hR, List.rotate_append_length_eq]
    rfl
  have horbit : orbitList ρ a count = (R.rotate pre.length).take count :=
    orbitList_eq_take _ ρ (rotate_preserves_port_order R ρ hρ pre.length) a
      (by rw [hrot]; rfl) count (by simpa using hcount)
  have hlast : R.getLast (List.ne_nil_of_mem ha) ∈ a :: post := by
    have hlast' := List.getLast_mem (l := a :: post) (by simp)
    simpa [hR, List.getLast_append_of_ne_nil] using hlast'
  have hshort : count < (a :: post).length := by
    by_contra hn
    apply havoid
    rw [horbit, hrot]
    change R.getLast _ ∈ ((a :: post) ++ pre).take count
    rw [List.take_append, List.take_of_length_le (by omega)]
    exact List.mem_append_left _ hlast
  refine ⟨pre.length, ?_, ?_⟩
  · rw [hR, List.length_append]
    omega
  · rw [horbit, hrot, hR]
    simp only [List.drop_left]
    exact List.take_append_of_le_length hshort.le

/-- Two exterior-disjoint matches cannot both contain the port at the
distinguished cut. -/
theorem two_disjoint_orbits_one_linear (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) (a b : D) (ha : a ∈ R) (hb : b ∈ R)
    (k l : ℕ) (hk : k ≤ R.length) (hl : l ≤ R.length)
    (hdisjoint : ∀ i j : ℕ, i < k → j < l → (ρ ^ i) a ≠ (ρ ^ j) b) :
    (∃ start : ℕ, start + k < R.length ∧ orbitList ρ a k = (R.drop start).take k) ∨
      ∃ start : ℕ, start + l < R.length ∧ orbitList ρ b l = (R.drop start).take l := by
  classical
  let last := R.getLast (List.ne_nil_of_mem ha)
  by_cases hlast : last ∈ orbitList ρ a k
  · right
    apply orbit_avoids_last_linear R ρ hρ b hb l hl
    intro hlast'
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hlast
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hlast'
    exact hdisjoint i.val j.val i.isLt j.isLt (hi.trans hj.symm)
  · exact Or.inl (orbit_avoids_last_linear R ρ hρ a ha k hk hlast)

end Submission.Lib.RankWordMatching
