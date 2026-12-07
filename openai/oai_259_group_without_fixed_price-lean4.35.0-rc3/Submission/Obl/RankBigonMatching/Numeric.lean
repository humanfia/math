import Mathlib

namespace Submission.Obl.RankBigonMatching

namespace Numeric

noncomputable section

variable {X : Type*} [Fintype X]

def weight (r : Equiv.Perm X) (O B : X → Bool) (i : X) : ℝ :=
  if B i = true then 0 else if O i = true then
    (if O (r i) = true then 1 else 1 / 2)
  else if O (r i) = true then 1 / 2 else 1 / 3

def inner (O : X → Bool) : Finset X := Finset.univ.filter (fun i => O i ≠ true)

def exits (r : Equiv.Perm X) (O : X → Bool) : Finset X :=
  Finset.univ.filter (fun i => O i = true ∧ O (r i) ≠ true)

def bad (r : Equiv.Perm X) (O B : X → Bool) : Finset X :=
  Finset.univ.filter (fun i => O i = true ∧ O (r i) = true ∧ B i ≠ true)

theorem count_identity (r : Equiv.Perm X) (O B : X → Bool)
    (valid : ∀ i, B i = true → O i = true ∧ O (r i) = true) :
    6 * (∑ i, weight r O B i) = 2 * ((inner O).card : ℝ) +
      4 * ((exits r O).card : ℝ) + 6 * ((bad r O B).card : ℝ) := by
  have pointwise (i : X) :
      6 * weight r O B i = 2 * (if O i ≠ true then (1 : ℝ) else 0) +
        4 * (if O i = true ∧ O (r i) ≠ true then (1 : ℝ) else 0) +
        6 * (if O i = true ∧ O (r i) = true ∧ B i ≠ true then (1 : ℝ) else 0) +
        (if O (r i) = true then (1 : ℝ) else 0) -
        (if O i = true then (1 : ℝ) else 0) := by
    by_cases hb : B i = true
    · obtain ⟨ho, hn⟩ := valid i hb
      simp [weight, hb, ho, hn]
    · by_cases ho : O i = true <;> by_cases hn : O (r i) = true <;>
        norm_num [weight, hb, ho, hn]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => pointwise i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  have hr : (∑ i, if O (r i) = true then (1 : ℝ) else 0) =
      ∑ i, if O i = true then (1 : ℝ) else 0 :=
    Equiv.sum_comp r (fun i => if O i = true then (1 : ℝ) else 0)
  rw [hr] at hs
  have hi : (∑ i, if O i ≠ true then (1 : ℝ) else 0) = ((inner O).card : ℝ) := by
    simp [inner]
  have he : (∑ i, if O i = true ∧ O (r i) ≠ true then (1 : ℝ) else 0) =
      ((exits r O).card : ℝ) := by simp [exits]
  have hb : (∑ i, if O i = true ∧ O (r i) = true ∧ B i ≠ true then (1 : ℝ) else 0) =
      ((bad r O B).card : ℝ) := by simp [bad]
  rw [hi, he, hb] at hs
  linarith

theorem exits_le_inner (r : Equiv.Perm X) (O : X → Bool) :
    (exits r O).card ≤ (inner O).card := by
  exact Finset.card_le_card_of_injOn r
    (by
      intro i hi
      change r i ∈ inner O
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).2⟩)
    r.injective.injOn

/-- Every proper nonempty subset of a rotation cycle has an exit. -/
theorem exits_nonempty (r : Equiv.Perm X) (O : X → Bool)
    (trans : ∀ a b : X, ∃ k : ℕ, (r ^ k) a = b)
    (ho : ∃ a, O a = true) (hi : (inner O).Nonempty) :
    (exits r O).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := hi
  have hb' : O b ≠ true := (Finset.mem_filter.mp hb).2
  obtain ⟨j, hj⟩ := trans a b
  have hex : ∃ k : ℕ, O ((r ^ k) a) ≠ true := ⟨j, by rwa [hj]⟩
  let k := Nat.find hex
  have hk : O ((r ^ k) a) ≠ true := Nat.find_spec hex
  have hkp : 0 < k := by
    by_contra hn
    have hz : k = 0 := by omega
    exact hk (by simp only [hz, pow_zero, Equiv.Perm.one_apply, ha])
  have hm : O ((r ^ (k - 1)) a) = true := by
    by_contra hnot
    exact Nat.find_min hex (by change k - 1 < k; omega) hnot
  refine ⟨(r ^ (k - 1)) a, ?_⟩
  simp only [exits, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hm, ?_⟩
  have he : r ((r ^ (k - 1)) a) = (r ^ k) a := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hkp]
  rwa [he]

theorem outer_exists (r : Equiv.Perm X) (O B : X → Bool)
    (large : 7 ≤ Fintype.card X)
    (valid : ∀ i, B i = true → O i = true ∧ O (r i) = true)
    (positive : (∑ i, weight r O B i) < 2) : ∃ i, O i = true := by
  by_contra hn
  have ho : ∀ i, O i ≠ true := by simpa only [not_exists] using hn
  have hb : ∀ i, B i ≠ true := fun i hi => ho i (valid i hi).1
  have hs : (∑ i, weight r O B i) = (Fintype.card X : ℝ) / 3 := by
    simp [weight, ho, hb, div_eq_mul_inv]
  have hl : (7 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast large
  rw [hs] at positive
  linarith

/-- The numerical classification of a positive vertex, expressed as flags. -/
theorem positive_pattern (r : Equiv.Perm X) (O B : X → Bool)
    (trans : ∀ a b : X, ∃ k : ℕ, (r ^ k) a = b)
    (large : 7 ≤ Fintype.card X)
    (valid : ∀ i, B i = true → O i = true ∧ O (r i) = true)
    (positive : (∑ i, weight r O B i) < 2) :
    (∀ i, B i = true) ∨
      (1 ≤ (∑ i, weight r O B i) ∧ (inner O).card ≤ 3 ∧
        (((∀ i, O i = true) ∧ ∃ b, ∀ i, B i ≠ true → i = b) ∨
          ((exits r O).card = 1 ∧ (bad r O B).card = 0))) := by
  classical
  have hcount := count_identity r O B valid
  have hsmall : 2 * (inner O).card + 4 * (exits r O).card + 6 * (bad r O B).card < 12 := by
    have hreal : 2 * ((inner O).card : ℝ) + 4 * ((exits r O).card : ℝ) +
        6 * ((bad r O B).card : ℝ) < 12 := by linarith
    exact_mod_cast hreal
  by_cases hi : (inner O).Nonempty
  · have ho := outer_exists r O B large valid positive
    have he := exits_nonempty r O trans ho hi
    have hile := Finset.one_le_card.mpr hi
    have hele := Finset.one_le_card.mpr he
    have hbound := exits_le_inner r O
    have hbad : (bad r O B).card = 0 := by omega
    have hexit : (exits r O).card = 1 := by omega
    have hinner : (inner O).card ≤ 3 := by omega
    have hone : (1 : ℝ) ≤ ∑ i, weight r O B i := by
      have hinnerR : (1 : ℝ) ≤ ((inner O).card : ℝ) := by exact_mod_cast hile
      rw [hexit, hbad] at hcount
      norm_num at hcount
      linarith
    exact Or.inr ⟨hone, hinner, Or.inr ⟨hexit, hbad⟩⟩
  · have hi0 : (inner O).card = 0 := Finset.card_eq_zero.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hi)
    have ho : ∀ i, O i = true := by
      intro i
      by_contra hn
      have hm : i ∈ inner O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      exact hi ⟨i, hm⟩
    have he0 : (exits r O).card = 0 := by simp [exits, ho]
    have hb1 : (bad r O B).card ≤ 1 := by omega
    by_cases hb0 : (bad r O B).card = 0
    · left
      intro i
      by_contra hn
      have hm : i ∈ bad r O B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho i, ho (r i), hn⟩
      have := Finset.card_pos.mpr ⟨i, hm⟩
      omega
    · have hb : (bad r O B).card = 1 := by omega
      obtain ⟨b, hbad⟩ := Finset.card_eq_one.mp hb
      have hone : (1 : ℝ) ≤ ∑ i, weight r O B i := by
        rw [hi0, he0, hb] at hcount
        norm_num at hcount
        linarith
      refine Or.inr ⟨hone, by omega, Or.inl ⟨ho, b, ?_⟩⟩
      intro i hi
      have hm : i ∈ bad r O B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho i, ho (r i), hi⟩
      simpa only [hbad, Finset.mem_singleton] using hm

end

end Numeric

end Submission.Obl.RankBigonMatching
