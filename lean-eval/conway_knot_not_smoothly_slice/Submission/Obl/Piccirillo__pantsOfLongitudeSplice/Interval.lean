import Mathlib

/-! Oriented endpoints of the intersection of a rational line with a simplex product. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

/-- The coordinates along the line have constant sum. At every contact with a coordinate
face exactly one coordinate vanishes. The two endpoint signs cancel. -/
theorem sum_endpoint_signs {I : Type*} [Fintype I] (a d : I → ℚ) (v : I → ℤ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∑ i, d i = 0) (hn : ∃ i, d i ≠ 0)
    (realize : ∀ i, v i ≠ 0 → ∃ t : ℚ, (∀ j, 0 ≤ a j + t*d j) ∧ a i + t*d i = 0)
    (regular : ∀ t : ℚ, (∀ j, 0 ≤ a j + t*d j) → ∀ i, a i + t*d i = 0 →
      d i ≠ 0 ∧ v i = (if 0 < d i then 1 else -1) ∧
        ∀ j, j ≠ i → 0 < a j + t*d j) : ∑ i, v i = 0 := by
  classical
  let P := Finset.univ.filter fun i => 0 < d i
  let N := Finset.univ.filter fun i => d i < 0
  have hn' : ∃ i ∈ Finset.univ, d i ≠ 0 := by simpa using hn
  obtain ⟨p,_,hp⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero d hd hn'
  obtain ⟨n,_,hn⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero d hd hn'
  let root (i : I) := -a i / d i
  obtain ⟨i,hi,hmax⟩ := P.exists_max_image root ⟨p,by simpa [P] using hp⟩
  obtain ⟨j,hj,hmin⟩ := N.exists_min_image root ⟨n,by simpa [N] using hn⟩
  have hpos : 0 < d i := (Finset.mem_filter.mp hi).2
  have hneg : d j < 0 := (Finset.mem_filter.mp hj).2
  have hij : i ≠ j := fun h => (not_lt_of_gt hpos) (h ▸ hneg)
  have order : root i ≤ root j :=
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha i)) hpos.le).trans
      ((le_div_iff_of_neg hneg).mpr (by simpa using ha j))
  have hit (k : I) (hk : d k ≠ 0) : a k + root k * d k = 0 := by simp [root,hk]
  have feasible (s : ℚ) (hl : root i ≤ s) (hu : s ≤ root j) (k : I) : 0 ≤ a k + s*d k := by
    rcases lt_trichotomy (d k) 0 with h | h | h
    · have hk := hu.trans (hmin k (by simp [N,h]))
      have he := (le_div_iff_of_neg h).mp hk
      linarith
    · simp [h, ha]
    · have hk := (hmax k (by simp [P,h])).trans hl
      have he := (div_le_iff₀ h).mp hk
      linarith
  have L := regular (root i) (feasible _ le_rfl order) i (hit i hpos.ne')
  have U := regular (root j) (feasible _ order le_rfl) j (hit j hneg.ne)
  have vzero (k : I) (hki : k ≠ i) (hkj : k ≠ j) : v k = 0 := by
    by_contra hk
    obtain ⟨s,hs,he⟩ := realize k hk
    have hlo : root i ≤ s := (div_le_iff₀ hpos).mpr (by linarith [hs i])
    have hhi : s ≤ root j := (le_div_iff_of_neg hneg).mpr (by linarith [hs j])
    have h₁ := L.2.2 k hki
    have h₂ := U.2.2 k hkj
    rcases le_total 0 (d k) with h | h
    · nlinarith only [he,h₁,mul_le_mul_of_nonneg_right hlo h]
    · nlinarith only [he,h₂,mul_le_mul_of_nonpos_right hhi h]
  have eq (k : I) : v k = (if k = i then 1 else 0) + (if k = j then -1 else 0) := by
    by_cases hi' : k = i
    · subst k
      simp [L.2.1,hpos,hij]
    by_cases hj' : k = j
    · subst k
      simp [U.2.1,not_lt_of_gt hneg,hij.symm]
    simp [hi',hj',vzero k hi' hj']
  simp_rw [eq]
  simp [Finset.sum_add_distrib]

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
