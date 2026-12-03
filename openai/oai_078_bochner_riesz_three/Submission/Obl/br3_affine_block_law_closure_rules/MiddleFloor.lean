import Submission.Obl.br3_affine_block_law_closure_rules.TripleBounds

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

theorem fiber_restrict_weight {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq C]
    (p : Ω → ℝ) (T : Finset Ω) (M : ℝ) (F : Ω → C) (c : C) :
    fiberIn (fun a => p a * (if a ∈ T then 1 / M else 0)) univ F c = fiberIn p T F c / M := by
  classical
  unfold fiberIn
  simp only [mul_ite, mul_one_div, mul_zero]
  rw [← sum_filter, ← sum_div]
  have heq : (univ.filter (fun a => F a = c)).filter (fun a => a ∈ T) =
      T.filter (fun a => F a = c) := by ext a; simp [and_comm]
  rw [heq]

/-- One point-only restriction replaces the middle reference in both
coordinate products by its actual retained marginal. -/
theorem exists_middle_floor_weight {Ω C E Z : Type*} [Fintype Ω]
    [DecidableEq C] [DecidableEq E] [DecidableEq Z]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (F : Fin 2 → Ω → C) (G : Fin 2 → Ω → E) (H : Fin 2 → Ω → Z)
    (w : Fin 2 → C → ℝ) (v : Fin 2 → E → ℝ) (u : Fin 2 → Z → ℝ)
    (hw : ∀ i c, 0 ≤ w i c) (hv : ∀ i e, 0 ≤ v i e) (hu : ∀ i z, 0 ≤ u i z)
    (hv1 : ∀ i (T : Finset E), ∑ e ∈ T, v i e ≤ 1)
    (K : Fin 2 → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hprod : ∀ i, TripleBound p (F i) (G i) (H i) (w i) (v i) (u i) (K i)) :
    ∃ f : Ω → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 2) ∧ (∑ a, p a * f a = 1) ∧
      ∀ i, TripleBound (fun a => p a * f a) (F i) (G i) (H i)
        (w i) (fiberIn (fun a => p a * f a) univ (G i)) (u i) (8 * K i) := by
  classical
  obtain ⟨T, _, hfloor, hloss⟩ := exists_floor_restriction p hp G v hv hv1
    (by norm_num : (0 : ℝ) ≤ 1 / 8) univ
  let M := setMass p T
  have hMlower : 3 / 4 ≤ M := by
    norm_num only [Fintype.card_fin, Nat.cast_ofNat, mul_one_div] at hloss
    change (∑ a, p a) - M ≤ _ at hloss
    rw [hp1] at hloss
    linarith
  have hM : 0 < M := by linarith
  let f := fun a => if a ∈ T then 1 / M else 0
  have hf (a : Ω) : 0 ≤ f a ∧ f a ≤ 2 := by
    dsimp [f]
    split_ifs
    · exact ⟨by positivity, (div_le_iff₀ hM).mpr (by linarith)⟩
    · norm_num
  have hnorm : ∑ a, p a * f a = 1 := by
    calc
      _ = M / M := by
        simp only [f, mul_ite, mul_one_div, mul_zero, ← sum_filter, ← sum_div]
        have hfilter : univ.filter (fun a => a ∈ T) = T := by ext a; simp
        rw [hfilter]
        rfl
      _ = 1 := div_self hM.ne'
  refine ⟨f, hf, hnorm, ?_⟩
  intro i c e z
  rw [fiber_restrict_weight, fiber_restrict_weight]
  apply (div_le_iff₀ hM).mpr
  let A := fun a => (F i a, G i a, H i a)
  have hsub : T.filter (fun a => A a = (c, e, z)) ⊆ T.filter (fun a => G i a = e) := by
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, congrArg (fun t : C × E × Z => t.2.1) (mem_filter.mp ha).2⟩
  have hcell : fiberIn p T A (c, e, z) ≤ K i * w i c * v i e * u i z :=
    (fiberIn_mono hp (subset_univ T) A (c, e, z)).trans (hprod i c e z)
  rcases hfloor i e with hzero | hpos
  · have hle := sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hp a)
    change fiberIn p T A (c, e, z) ≤ fiberIn p T (G i) e at hle
    rw [hzero] at hle ⊢
    simpa only [zero_div, mul_zero, zero_mul] using hle
  · have hh := mul_le_mul_of_nonneg_left hpos
      (mul_nonneg (mul_nonneg (hK i) (hw i c)) (hu i z))
    have hcell' : fiberIn p T A (c, e, z) ≤
        (8 * K i) * w i c * fiberIn p T (G i) e * u i z := by
      nlinarith only [hcell, hh]
    convert hcell' using 1 <;> field_simp <;> ring

end Submission.Obl.br3_affine_block_law_closure_rules
