import Mathlib

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

variable {α : Type*}

/-- Each whole block either has no selected letters or has more than the threshold. -/
def SaturatedBlocks (p : α → Bool) (k : ℕ) (B : List (List α)) : Prop :=
  ∀ b ∈ B, (b.filter p).length ≤ k → b.filter p = []

/-- A long prefix must already have a long overlap with one complete block. -/
theorem prefix_long_block_overlap (p : α → Bool) (k : ℕ)
    {B : List (List α)} (hs : SaturatedBlocks p k B)
    {Q : List α} (hq : Q <+: B.flatten) (hc : k < (Q.filter p).length) :
    ∃ b ∈ B, ∃ I : List α, I <:+: b ∧ I <:+: Q ∧ k < (I.filter p).length := by
  induction B generalizing Q with
  | nil =>
      have : Q = [] := List.eq_nil_of_prefix_nil hq
      simp [this] at hc
  | cons b B ih =>
      have hq' : Q <+: b ++ B.flatten := hq
      rcases List.prefix_or_prefix_of_prefix hq' (List.prefix_append b B.flatten) with hqb | hbq
      · exact ⟨b, by simp, Q, hqb.isInfix, List.infix_refl Q, hc⟩
      · obtain ⟨R, hr⟩ := hbq
        subst Q
        have hrq : R <+: B.flatten := (List.prefix_append_right_inj b).mp hq'
        by_cases hbc : k < (b.filter p).length
        · exact ⟨b, by simp, b, List.infix_refl b, List.infix_append_left, hbc⟩
        · have hb0 := hs b (by simp) (Nat.le_of_not_gt hbc)
          have hrc : k < (R.filter p).length := by
            simpa [List.filter_append, hb0] using hc
          obtain ⟨c, hcB, I, hIc, hIR, hI⟩ :=
            ih (fun c hc => hs c (by simp [hc])) hrq hrc
          exact ⟨c, by simp [hcB], I, hIc, hIR.trans List.infix_append_right, hI⟩

/-- Only the two end overlaps may be short nonzero pieces. -/
theorem infix_long_block_overlap (p : α → Bool) (k : ℕ)
    {B : List (List α)} (hs : SaturatedBlocks p k B)
    {Q : List α} (hq : Q <:+: B.flatten) (hc : 2 * k < (Q.filter p).length) :
    ∃ b ∈ B, ∃ I : List α, I <:+: b ∧ I <:+: Q ∧ k < (I.filter p).length := by
  induction B generalizing Q with
  | nil =>
      have : Q = [] := List.eq_nil_of_infix_nil hq
      simp [this] at hc
  | cons b B ih =>
      have hq' : Q <:+: b ++ B.flatten := hq
      have hsB : SaturatedBlocks p k B := fun c hc => hs c (by simp [hc])
      rcases List.infix_append_iff.mp hq' with hqb | hqB | ⟨L, R, rfl, hL, hR⟩
      · exact ⟨b, by simp, Q, hqb, List.infix_refl Q, by omega⟩
      · obtain ⟨c, hcB, I, hIc, hIQ, hI⟩ := ih hsB hqB hc
        exact ⟨c, by simp [hcB], I, hIc, hIQ, hI⟩
      · by_cases hLc : k < (L.filter p).length
        · exact ⟨b, by simp, L, hL.isInfix, List.infix_append_left, hLc⟩
        · have hRc : k < (R.filter p).length := by
            simp only [List.filter_append, List.length_append] at hc
            omega
          obtain ⟨c, hcB, I, hIc, hIR, hI⟩ := prefix_long_block_overlap p k hsB hR hRc
          exact ⟨c, by simp [hcB], I, hIc, hIR.trans List.infix_append_right, hI⟩

/-- A short concatenation of saturated blocks has no selected letters. -/
theorem filter_flatten_eq_nil_of_le (p : α → Bool) (k : ℕ)
    {B : List (List α)} (hs : SaturatedBlocks p k B)
    (hc : (B.flatten.filter p).length ≤ k) : B.flatten.filter p = [] := by
  induction B with
  | nil => rfl
  | cons b B ih =>
      have hc' : (b.filter p).length + (B.flatten.filter p).length ≤ k := by
        simpa only [List.flatten_cons, List.filter_append, List.length_append] using hc
      have hb0 := hs b (by simp) (by omega)
      have hB0 := ih (fun c hc => hs c (by simp [hc])) (by omega)
      simp [List.filter_append, hb0, hB0]

/-- Trim all unselected letters before the first and after the last selected letter. -/
theorem exists_trimmed_filter (p : α → Bool) (L : List α)
    (hc : 0 < (L.filter p).length) :
    ∃ pre I post : List α, L = pre ++ I ++ post ∧ I.filter p = L.filter p ∧
      (∀ x, I.head? = some x → p x = true) ∧
      (∀ x, I.getLast? = some x → p x = true) ∧
      pre.filter p = [] ∧ post.filter p = [] := by
  induction L with
  | nil => simp at hc
  | cons x L ih =>
      by_cases hx : p x = true
      · by_cases hL : L.filter p = []
        · refine ⟨[], [x], L, by simp, ?_, ?_, ?_, rfl, hL⟩
          · simp [hx, hL]
          · intro y hy
            have hxy : x = y := by simpa using hy
            simpa [← hxy] using hx
          · intro y hy
            have hxy : x = y := by simpa using hy
            simpa [← hxy] using hx
        · have hLc : 0 < (L.filter p).length := List.length_pos_iff.mpr hL
          obtain ⟨pre, I, post, heq, hfilter, hhead, hlast, hpre, hpost⟩ := ih hLc
          have hI : I ≠ [] := by
            intro hi
            have hnil : ([] : List α) = L.filter p := by
              simpa only [hi, List.filter_nil] using hfilter
            exact hL hnil.symm
          have htail : pre ++ I ≠ [] := by simp [hI]
          refine ⟨[], x :: (pre ++ I), post, ?_, ?_, ?_, ?_, rfl, hpost⟩
          · simpa using congrArg (List.cons x) heq
          · simp [hx, List.filter_append, hpre, hfilter]
          · intro y hy
            have : x = y := Option.some.inj hy
            simpa [← this] using hx
          · intro y hy
            apply hlast y
            rw [List.getLast?_cons_of_ne_nil htail] at hy
            cases I with
            | nil => contradiction
            | cons a I => simpa using hy
      · have hLc : 0 < (L.filter p).length := by simpa [hx] using hc
        obtain ⟨pre, I, post, heq, hfilter, hhead, hlast, hpre, hpost⟩ := ih hLc
        refine ⟨x :: pre, I, post, ?_, ?_, hhead, hlast, ?_, hpost⟩
        · simpa using congrArg (List.cons x) heq
        · simpa [hx] using hfilter
        · simp [hx, hpre]

end Submission.Obl.RankGraphPrivateSegment
