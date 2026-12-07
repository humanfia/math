import Mathlib
import ChallengeDeps
import Submission.Obl.many_cut_one.Gen

set_option linter.unusedVariables false

open Submission.Obl.many_cut_one Submission.Obl.push_step_two

/-!
# `Submission.many_cut_one`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.many_cut_one`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/many_cut_one/`
belong to this obligation.
-/

theorem Submission.many_cut_one : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hNle h3 hcut hLsum h4 hIH
  -- the unit of the geometric bins
  set c : ℝ := 1 / ((2 : ℝ) ^ m - 1) with hcdef
  have h2m : (1 : ℝ) < (2 : ℝ) ^ m := by
    calc (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
      _ < (2 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hden : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
  have hc : 0 < c := by rw [hcdef]; exact one_div_pos.mpr hden
  -- bin sums are `2^j * c`
  have hsumc : ∀ j : Fin m, (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
    intro j
    rw [hsum j, hcdef]
    ring
  -- the caps
  have hcaps : CapsOK c (List.ofFn G) := by
    intro i b hi
    rw [List.getElem?_ofFn] at hi
    by_cases hlt : i < m
    · rw [dif_pos hlt] at hi
      have hb : b = G ⟨i, hlt⟩ := (Option.some_inj.mp hi).symm
      rw [hb, hsumc ⟨i, hlt⟩]
    · rw [dif_neg hlt] at hi
      exact absurd hi (by simp)
  -- nonempty bins
  have hne : ∀ b ∈ List.ofFn G, b ≠ [] := by
    intro b hb hbempty
    rw [List.mem_ofFn] at hb
    obtain ⟨j, rfl⟩ := hb
    have h := hsum j
    rw [hbempty] at h
    simp only [List.sum_nil] at h
    have hp : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1) := by positivity
    linarith
  -- positivity
  have hpos' : ∀ b ∈ List.ofFn G, ∀ x ∈ b, 0 < x := by
    intro b hb x hx
    rw [List.mem_ofFn] at hb
    obtain ⟨j, rfl⟩ := hb
    exact hpos j x hx
  -- the total is one
  have hsum1 : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    simp only [hsumc]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef]
    field_simp
  -- the slack vanishes
  have hdelta : delta c (List.ofFn G) = 0 := by
    have h2 : ((List.ofFn G).map List.sum).sum = 1 := by
      rw [← List.sum_flatten]
      exact hsum1
    unfold delta
    rw [List.length_ofFn, h2, hcdef]
    field_simp
    ring
  -- the generalised bound
  have hgen := gen m (by omega) (List.ofFn G).flatten.length (by omega) c hc (List.ofFn G)
    List.length_ofFn hcaps hne hpos' (by rw [List.length_flatten])
  rw [hdelta, sub_zero] at hgen
  -- convert to the first player share
  have h2fps := two_mul_firstPlayerShare (List.ofFn G).flatten
  rw [hsum1] at h2fps
  -- arithmetic: `F t * c` is the frozen numerator
  have hsign : (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length + 1)
      = (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1) := by
    have ht1 : 1 ≤ 2 * m - (List.ofFn G).flatten.length := by omega
    have e : 2 * m - (List.ofFn G).flatten.length + 1
        = (2 * m - (List.ofFn G).flatten.length - 1) + 2 := by omega
    rw [e, pow_add]
    norm_num
  have hFc : F (2 * m - (List.ofFn G).flatten.length) * c
      = ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length)
          + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1))
        / (3 * ((2 : ℝ) ^ m - 1)) := by
    have h1 : 3 * F (2 * m - (List.ofFn G).flatten.length)
        = (2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length)
          + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length + 1) :=
      F_closed _
    rw [hsign] at h1
    rw [hcdef]
    field_simp
    linarith
  rw [← hFc] at *
  linarith
