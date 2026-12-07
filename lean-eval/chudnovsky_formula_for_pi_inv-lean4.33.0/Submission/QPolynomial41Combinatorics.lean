import Submission.QPolynomial41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

lemma mem_digitScale_le {c a z : Nat} {xs : List Nat}
    (hxs : ∀ x ∈ xs, x ≤ a) (hz : z ∈ digitScale c xs) :
    z ≤ c * a := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact Nat.mul_le_mul_left c (hxs x hx)

lemma mem_digitShift_le {s a z : Nat} {xs : List Nat}
    (hxs : ∀ x ∈ xs, x ≤ a) (hz : z ∈ digitShift s xs) :
    z ≤ a := by
  simp only [digitShift, List.mem_append, List.mem_replicate] at hz
  rcases hz with ⟨_, rfl⟩ | hz
  · exact Nat.zero_le a
  · exact hxs z hz

lemma mem_digitExpand_le {p a z : Nat} {xs : List Nat}
    (hxs : ∀ x ∈ xs, x ≤ a) (hz : z ∈ digitExpand p xs) :
    z ≤ a := by
  induction xs with
  | nil => simp [digitExpand] at hz
  | cons x xs ih =>
      simp only [digitExpand, List.mem_cons, List.mem_append,
        List.mem_replicate] at hz
      rcases hz with hzx | ⟨_, hzero⟩ | hz
      · subst z
        exact hxs _ (by simp)
      · subst z
        exact Nat.zero_le a
      · exact ih (fun u hu => hxs u (by simp [hu])) hz

lemma length_digitAdd_le (xs ys : List Nat) :
    (digitAdd xs ys).length ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [digitAdd]
  | cons x xs ih =>
      cases ys with
      | nil => simp [digitAdd]
      | cons y ys =>
          simp only [digitAdd, List.length_cons]
          have htail := ih ys
          omega

lemma fold_range_digitAdd_le (m bound : Nat) (term : Nat → List Nat)
    (hterm : ∀ i, i < m → ∀ z ∈ term i, z ≤ bound) {z : Nat}
    (hz : z ∈ (Array.range m).foldl
      (fun total i => digitAdd total (term i)) []) :
    z ≤ m * bound := by
  have h := Array.foldl_induction (as := Array.range m)
    (motive := fun i total ↦ ∀ z ∈ total, z ≤ i * bound)
    (init := ([] : List Nat)) (by simp)
    (f := fun total i => digitAdd total (term i)) (by
      intro i total htotal z hz
      have hi : i.1 < m := by simpa using i.2
      have hget : (Array.range m)[i.1] = i.1 :=
        Array.getElem_range i.2
      change z ∈ digitAdd total (term ((Array.range m)[i.1])) at hz
      rw [hget] at hz
      have hsum := mem_digitAdd_le htotal (hterm i.1 hi)
        hz
      simpa [Nat.add_mul] using hsum)
  simpa using h z hz

lemma fold_range_digitAdd_length_le (m bound : Nat)
    (term : Nat → List Nat)
    (hterm : ∀ i, i < m → (term i).length ≤ bound) :
    ((Array.range m).foldl
      (fun total i => digitAdd total (term i)) []).length ≤ m * bound := by
  have h := Array.foldl_induction (as := Array.range m)
    (motive := fun i total ↦ total.length ≤ i * bound)
    (init := ([] : List Nat)) (by simp)
    (f := fun total i => digitAdd total (term i)) (by
      intro i total htotal
      have hi : i.1 < m := by simpa using i.2
      have hget : (Array.range m)[i.1] = i.1 :=
        Array.getElem_range i.2
      change (digitAdd total
        (term ((Array.range m)[i.1]))).length ≤ (i.1 + 1) * bound
      rw [hget]
      calc
        (digitAdd total (term i.1)).length
            ≤ total.length + (term i.1).length :=
          length_digitAdd_le _ _
        _ ≤ i.1 * bound + bound :=
          Nat.add_le_add htotal (hterm i.1 hi)
        _ = (i.1 + 1) * bound := by ring)
  simpa using h

end Submission.Helpers
