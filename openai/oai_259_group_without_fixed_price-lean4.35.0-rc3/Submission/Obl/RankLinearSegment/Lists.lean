import Mathlib

namespace Submission.Obl.RankLinearSegment

/-- The last letter of an append decomposition lies either in its final piece,
    or is the displayed letter immediately preceding that piece. -/
theorem last_letter_split {α : Type*} {W U V : List α} {t a : α}
    (h : W ++ [t] = U ++ [a] ++ V) :
    (∃ V', W = U ++ [a] ++ V' ∧ V = V' ++ [t]) ∨
      (V = [] ∧ a = t ∧ W = U) := by
  rcases List.eq_nil_or_concat V with rfl | ⟨V', b, rfl⟩
  · simp only [List.append_nil] at h
    obtain ⟨hW, hat⟩ := List.append_inj' h (by simp)
    exact Or.inr ⟨rfl, (List.singleton_inj.mp hat).symm, hW⟩
  · have h' : W ++ [t] = (U ++ [a] ++ V') ++ [b] := by
      simpa only [List.concat_eq_append, List.append_assoc] using h
    obtain ⟨hW, hbt⟩ := List.append_inj' h' (by simp)
    have hb : b = t := (List.singleton_inj.mp hbt).symm
    exact Or.inl ⟨V', hW, by simp [hb, List.concat_eq_append]⟩

/-- Two marked letters in a rotation either occur in the same order in the
original list, or straddle its seam; the latter case retains the entire gap. -/
theorem pair_across_rotation {α : Type*}
    {pre post before inside after : List α} {a b : α}
    (h : post ++ pre = before ++ [a] ++ inside ++ [b] ++ after) :
    (∃ L R, pre ++ post = L ++ [a] ++ inside ++ [b] ++ R) ∨
    (∃ L M R, pre ++ post = L ++ [b] ++ M ++ [a] ++ R ∧ inside = R ++ L) := by
  have h' : post ++ pre = before ++ (a :: (inside ++ b :: after)) := by
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  rcases List.append_eq_append_iff.mp h' with ⟨D, hbefore, hpre⟩ | ⟨D, hpost, hD⟩
  · exact Or.inl ⟨D, after ++ post, by simp [hpre, List.append_assoc]⟩
  · rcases List.cons_eq_append_iff.mp hD with ⟨rfl, hpre⟩ | ⟨D', rfl, hrest⟩
    · exact Or.inl ⟨[], after ++ before, by simp [hpre, hpost, List.append_assoc]⟩
    · rcases List.append_eq_append_iff.mp hrest.symm with
        ⟨I, hinside, hpre⟩ | ⟨E, hD', hE⟩
      · exact Or.inr ⟨I, after ++ before, D',
          by simp [hpre, hpost, List.append_assoc], hinside⟩
      · rcases List.cons_eq_append_iff.mp hE with ⟨rfl, hpre⟩ | ⟨E', rfl, hafter⟩
        · exact Or.inr ⟨[], after ++ before, inside,
            by simp [hpre, hpost, hD', List.append_assoc], by simp⟩
        · exact Or.inl ⟨pre ++ before, E',
            by simp [hpost, hD', hafter, List.append_assoc]⟩

end Submission.Obl.RankLinearSegment
