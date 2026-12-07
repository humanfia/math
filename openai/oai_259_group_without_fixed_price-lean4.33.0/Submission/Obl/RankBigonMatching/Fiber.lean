import Submission.Obl.RankBigonMatching.Ports

namespace Submission.Obl.RankBigonMatching.PortCycle

variable {D : Type*} {ρ : Equiv.Perm D} {s : List D}

/-- Restrict a vertex rotation to the finite cycle listed by its ports. -/
def onList (h : PortCycle ρ s) : Equiv.Perm {i : D // i ∈ s} :=
  ρ.subtypePerm h.mem_apply_iff

theorem onList_val (h : PortCycle ρ s) (i : {i : D // i ∈ s}) :
    (h.onList i).val = ρ i.val := rfl

theorem onList_inv_val (h : PortCycle ρ s) (i : {i : D // i ∈ s}) :
    (h.onList⁻¹ i).val = ρ⁻¹ i.val := rfl

theorem onList_pow_val (h : PortCycle ρ s) (k : ℕ) (i : {i : D // i ∈ s}) :
    ((h.onList ^ k) i).val = (ρ ^ k) i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, onList_val, ih]

theorem onList_inv_pow_val (h : PortCycle ρ s) (k : ℕ) (i : {i : D // i ∈ s}) :
    ((h.onList⁻¹ ^ k) i).val = (ρ⁻¹ ^ k) i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, onList_inv_val, ih]

theorem onList_transitive (h : PortCycle ρ s) (a b : {i : D // i ∈ s}) :
    ∃ k : ℕ, (h.onList ^ k) a = b := by
  obtain ⟨k, hk, he⟩ := h.exists_pow_eq a.property b.property
  exact ⟨k, Subtype.ext ((h.onList_pow_val k a).trans he)⟩

theorem onList_sameCycle (h : PortCycle ρ s) (a b : {i : D // i ∈ s}) :
    h.onList.SameCycle a b := by
  obtain ⟨k, hk⟩ := h.onList_transitive a b
  exact ⟨(k : ℤ), by simpa only [zpow_natCast] using hk⟩

variable [DecidableEq D]

theorem onList_card (h : PortCycle ρ s) :
    Fintype.card {i : D // i ∈ s} = s.length := by
  rw [Fintype.card_of_subtype s.toFinset (fun i => List.mem_toFinset)]
  exact List.toFinset_card_of_nodup h.nodup

theorem onList_sum (h : PortCycle ρ s) {R : Type*} [AddCommMonoid R] (f : D → R) :
    (∑ i : {i : D // i ∈ s}, f i.val) = (s.map f).sum := by
  rw [← Finset.sum_subtype s.toFinset (fun i => List.mem_toFinset)]
  exact List.sum_toFinset f h.nodup

end Submission.Obl.RankBigonMatching.PortCycle
