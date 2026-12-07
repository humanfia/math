import Mathlib
import ChallengeDeps
import Submission.Obl.toponly_low_many.Gen

set_option linter.unusedVariables false

/-!
# `Submission.toponly_low_many`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.toponly_low_many`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/toponly_low_many/`
belong to this obligation.
-/

open Submission.Obl.toponly_low_many
open Submission.Obl.geom_core_top
open Submission.Obl.push_step_two

theorem Submission.toponly_low_many : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) < m - 1 → (G j).length = 1) → (∃ (j : Fin m) (x : ℝ), x ∈ G j ∧ x < 1 / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsumG hposG hlen h3 hsingle hex h4 IH
  set c : ℝ := 1 / ((2:ℝ)^m - 1) with hc_def
  have hpow_gt : (1:ℝ) < (2:ℝ)^m := one_lt_pow₀ (by norm_num) (by omega)
  have hne : ((2:ℝ)^m - 1) ≠ 0 := by linarith
  have hcpos : 0 < c := by
    rw [hc_def]
    have h : (0:ℝ) < (2:ℝ)^m - 1 := by linarith
    positivity
  have hsingle' : ∀ j : Fin m, (j:ℕ) < m - 1 → G j = [((2:ℝ)^(j:ℕ)) * c] := by
    intro j hj
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hsingle j hj)
    rw [hx]
    have hs := hsumG j
    rw [hx] at hs
    simp only [List.sum_singleton] at hs
    simp only [List.singleton_inj]
    rw [hs, hc_def]
    ring
  have hflat : (List.ofFn G).flatten = sing m c ++ G ⟨m - 1, by omega⟩ :=
    ofFn_flatten_sing m (by omega) c G ⟨m - 1, by omega⟩ rfl hsingle'
  set T := G ⟨m - 1, by omega⟩ with hT_def
  have hflatT : (List.ofFn G).flatten = sing m c ++ T := by
    rw [hflat, hT_def]
  have hTval : T.sum = (2:ℝ)^(m-1) / ((2:ℝ)^m - 1) := by
    have hs := hsumG ⟨m - 1, by omega⟩
    rw [hT_def]
    exact hs
  have hTne : T ≠ [] := by
    have h4' : 4 ≤ T.length := h4 ⟨m - 1, by omega⟩ rfl
    intro h
    rw [h] at h4'
    simp at h4'
  have hTpos : ∀ x ∈ T, 0 < x := by
    intro x hx
    exact hposG ⟨m - 1, by omega⟩ x hx
  have hTsum : T.sum ≤ (2:ℝ)^(m-1) * c := by
    rw [hTval, hc_def]
    exact le_of_eq (by ring)
  have hlenT : (m - 1) + T.length ≤ 2 * m := by
    have h1 := hlen
    rw [hflatT, List.length_append, sing_length] at h1
    omega
  have hP := alt_sing_append_aux ((m - 1) + T.length) m c T rfl (by omega) hcpos hTne hTpos hTsum hlenT
  have hdelta : (2:ℝ)^(m-1) * c - T.sum = 0 := by
    rw [hTval, hc_def]
    ring
  have halt : F (2 * m - ((m - 1) + T.length)) * c ≤ alt (List.ofFn G).flatten := by
    rw [hflatT]
    linarith [hP, hdelta]
  have hsumflat : (List.ofFn G).flatten.sum = 1 := by
    rw [List.sum_flatten, List.map_ofFn, List.sum_ofFn]
    have h1 : ∀ j : Fin m, (G j).sum = (2:ℝ)^(j:ℕ) * c := by
      intro j
      rw [hsumG j, hc_def]
      ring
    simp only [Function.comp_apply, h1]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
    have hgeom : (∑ i ∈ Finset.range m, (2:ℝ)^i) = (2:ℝ)^m - 1 := by
      rw [geom_sum_eq (x := (2:ℝ)) (by norm_num)]
      norm_num
    rw [hgeom, hc_def]
    field_simp
  have ht1 : 1 ≤ 2 * m - ((m - 1) + T.length) := by
    have h1 := hlen
    rw [hflatT, List.length_append, sing_length] at h1
    omega
  have hconv : F (2 * m - ((m - 1) + T.length)) * c =
      ((2:ℝ)^(2 * m - ((m - 1) + T.length)) + (-1:ℝ)^(2 * m - ((m - 1) + T.length) - 1)) /
        (3 * ((2:ℝ)^m - 1)) := by
    rw [F_eq_formula ht1, hc_def]
    field_simp
  have hNlen : (List.ofFn G).flatten.length = (m - 1) + T.length := by
    rw [hflatT, List.length_append, sing_length]
  have hmain := firstPlayerShare_ge_of_alt halt hsumflat
  have hgoal_eq : (1 + ((2:ℝ)^(2*m - (List.ofFn G).flatten.length) + (-1:ℝ)^(2*m - (List.ofFn G).flatten.length - 1)) / (3 * ((2:ℝ)^m - 1))) / 2
      = (1 + F (2*m - ((m-1)+T.length)) * c) / 2 := by
    rw [hNlen, hconv]
  rw [hgoal_eq]
  exact hmain
