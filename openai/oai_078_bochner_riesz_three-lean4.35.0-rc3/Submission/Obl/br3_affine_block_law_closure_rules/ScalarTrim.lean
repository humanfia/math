import Submission.Obl.br3_affine_block_law_closure_rules.OriginalBinCaps
import Submission.Lib.BR3FiniteCore.Floor

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Remove finitely many heavy scalar atoms and floor the full-pair
marginals. The density is bounded by two, with all original atoms kept
as the references for the subsequent scalar Frostman estimate. -/
theorem exists_scalar_trim {R B I C : Type*} [Fintype R] [Fintype B]
    [DecidableEq C] (p : R → B → ℝ) (hp : ∀ r b, 0 ≤ p r b)
    (hp1 : ∑ r, ∑ b, p r b = 1) (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hw1 : ∑ b, w b = 1) (J : Finset I) (F : I → B → R → C) (U : I → ℝ)
    (hbad : (∑ j ∈ J, ∑ r, ∑ b,
      if U j * w b < fiberIn (fun r => p r b) univ (F j b) (F j b r)
      then p r b else 0) ≤ 1 / 4) :
    ∃ f : R → B → ℝ,
      (∀ r b, 0 ≤ f r b ∧ f r b ≤ 2) ∧ (∑ r, ∑ b, p r b * f r b = 1) ∧
      (∀ j ∈ J, ∀ r b, 0 < p r b * f r b →
        fiberIn (fun r => p r b) univ (F j b) (F j b r) ≤ U j * w b) ∧
      ∀ b, 0 < ∑ r, p r b * f r b → w b ≤ 8 * ∑ r, p r b * f r b := by
  classical
  let p₀ := fun u : R × B => p u.1 u.2
  have hp₀ (u : R × B) : 0 ≤ p₀ u := hp u.1 u.2
  let A := univ.filter (fun u : R × B => ∀ j ∈ J,
    fiberIn (fun r => p r u.2) univ (F j u.2) (F j u.2 u.1) ≤ U j * w u.2)
  have hbadpoint (u : R × B) :
      (if u ∉ A then p₀ u else 0) ≤ ∑ j ∈ J,
        if U j * w u.2 < fiberIn (fun r => p r u.2) univ (F j u.2) (F j u.2 u.1)
        then p₀ u else 0 := by
    by_cases hu : u ∈ A
    · simp only [hu, not_true_eq_false, ite_false]
      exact sum_nonneg (fun j _ => by split_ifs <;> first | exact hp₀ u | exact le_rfl)
    · have hex : ∃ j ∈ J, U j * w u.2 <
          fiberIn (fun r => p r u.2) univ (F j u.2) (F j u.2 u.1) := by
        have hn : ¬ ∀ j ∈ J, fiberIn (fun r => p r u.2) univ (F j u.2) (F j u.2 u.1) ≤ U j * w u.2 :=
          fun h => hu (mem_filter.mpr ⟨mem_univ u, h⟩)
        push_neg at hn
        exact hn
      obtain ⟨j, hj, hju⟩ := hex
      rw [if_pos hu]
      calc
        _ = (if U j * w u.2 < fiberIn (fun r => p r u.2) univ (F j u.2) (F j u.2 u.1)
            then p₀ u else 0) := (if_pos hju).symm
        _ ≤ _ := by
          apply single_le_sum (a := j) (s := J) ?_ hj
          intro i _
          split_ifs
          · exact hp₀ u
          · exact le_rfl
  have hbadmass : ∑ u ∈ univ.filter (fun u => u ∉ A), p₀ u ≤ 1 / 4 := by
    rw [sum_filter]
    apply (sum_le_sum (fun u _ => hbadpoint u)).trans
    rw [sum_comm]
    simpa only [Fintype.sum_prod_type, p₀] using hbad
  have hmassA : 3 / 4 ≤ setMass p₀ A := by
    have hsplit := sum_filter_add_sum_filter_not univ (fun u : R × B => u ∈ A) p₀
    have hfilter : univ.filter (fun u : R × B => u ∈ A) = A := by ext u; simp
    rw [hfilter, Fintype.sum_prod_type] at hsplit
    change setMass p₀ A + _ = ∑ r, ∑ b, p r b at hsplit
    rw [hp1] at hsplit
    linarith
  obtain ⟨T, hTA, hfloor, hloss⟩ := exists_floor_restriction p₀ hp₀
    (fun _ : Unit => fun u : R × B => u.2) (fun _ : Unit => w)
    (fun _ b => hw b) (fun _ S => by
      rw [← hw1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun b _ _ => hw b))
    (by norm_num : (0 : ℝ) ≤ 1 / 8) A
  let M := setMass p₀ T
  have hMlower : 5 / 8 ≤ M := by simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using
    (show 5 / 8 ≤ setMass p₀ T by
      norm_num only [Fintype.card_unit, Nat.cast_one, mul_one] at hloss
      linarith)
  have hM : 0 < M := by linarith
  have hM1 : M ≤ 1 := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun u _ _ => hp₀ u)).trans
    exact le_of_eq (by simpa only [Fintype.sum_prod_type, p₀] using hp1)
  let f := fun r b => if (r, b) ∈ T then 1 / M else 0
  have hf (r : R) (b : B) : 0 ≤ f r b ∧ f r b ≤ 2 := by
    dsimp [f]
    split_ifs
    · exact ⟨by positivity, (div_le_iff₀ hM).mpr (by linarith)⟩
    · norm_num
  have hnorm : ∑ r, ∑ b, p r b * f r b = 1 := by
    have heq : (∑ r, ∑ b, p r b * f r b) = M / M := by
      rw [← Fintype.sum_prod_type (f := fun u : R × B => p u.1 u.2 * f u.1 u.2)]
      simp only [f, mul_ite, mul_one_div, mul_zero, ← sum_filter, ← sum_div]
      have he : univ.filter (fun u : R × B => (u.1, u.2) ∈ T) = T := by ext u; simp
      rw [he]
      rfl
    rw [heq, div_self hM.ne']
  have hsupp {r : R} {b : B} (h : 0 < p r b * f r b) : (r, b) ∈ T := by
    by_contra hn
    simp only [f, if_neg hn, mul_zero, lt_self_iff_false] at h
  refine ⟨f, hf, hnorm, ?_, ?_⟩
  · intro j hj r b hrb
    exact (mem_filter.mp (hTA (hsupp hrb))).2 j hj
  · intro b hb
    have hcol : ∑ r, p r b * f r b = fiberIn p₀ T Prod.snd b / M := by
      have heq : fiberIn p₀ T Prod.snd b = ∑ r, if (r, b) ∈ T then p r b else 0 := by
        unfold fiberIn
        rw [sum_filter, ← sum_filter, sum_filter]
        have heq' : (∑ u ∈ T, if u.2 = b then p₀ u else 0) =
            ∑ u : R × B, if u ∈ T ∧ u.2 = b then p₀ u else 0 := by
          rw [← sum_filter, ← sum_filter]
          congr 1
          ext u
          simp
        rw [heq', Fintype.sum_prod_type]
        apply sum_congr rfl
        intro r _
        dsimp [p₀]
        calc
          _ = ∑ x, if x = b then (if (r, x) ∈ T then p r x else 0) else 0 := by
            apply sum_congr rfl
            intro x _
            by_cases hx : x = b <;> simp [hx]
          _ = _ := by simp
      rw [heq, sum_div]
      apply sum_congr rfl
      intro r _
      by_cases hr : (r, b) ∈ T <;> simp [f, hr, div_eq_mul_inv]
    have hraw : 0 < fiberIn p₀ T Prod.snd b := by
      rw [hcol] at hb
      exact (div_pos_iff_of_pos_right hM).mp hb
    have hh := (hfloor () b).resolve_left hraw.ne'
    have hquot : fiberIn p₀ T Prod.snd b ≤ fiberIn p₀ T Prod.snd b / M :=
      (le_div_iff₀ hM).mpr (mul_le_of_le_one_right hraw.le hM1)
    rw [hcol]
    linarith

end Submission.Obl.br3_affine_block_law_closure_rules
