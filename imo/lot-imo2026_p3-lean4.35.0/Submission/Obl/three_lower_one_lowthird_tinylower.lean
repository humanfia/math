import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.many_cut_three_near_many
import Submission.Obl.smallestlow_all_pieces_ge_c
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.three_lower_one_lowthird_tinylower`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.three_lower_one_lowthird_tinylower`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/three_lower_one_lowthird_tinylower/`
belong to this obligation.

Strategy (the same route as the accepted siblings `three_lower_one_lowthird_tinytop`
and `three_lower_one_lowthird_allge`, which are imported below): the length
hypotheses `hsingle`, `htwo`, `htop3` force the shape of the configuration --
bins `0, …, n-2` are singletons, bin `n-1` has two pieces and bin `n` has three --
so `(List.ofFn G).flatten` has exactly `n + 4` pieces for every instance, whatever
the values of the pieces are. The general core estimate
`Submission.Obl.many_cut_three_near_many.coreN` (for an arbitrary configuration on
`m` bins whose bin sums are bounded by `2^j c`, with `N` pieces and total `sum`)
then gives
`alt (flatten G) ≥ F (2 m - N) c - ((2^m - 1) c - sum)`, which at `m = n+1`,
`c = 1/(2^(n+1)-1)`, `N = n+4`, `sum = 1` reads `alt (flatten G) ≥ F (n-2) c`
exactly. The conclusion follows from `2 * firstPlayerShare = sum + alt` and
`sum = 1`. None of the remaining hypotheses (`hmid`, `ht3`, the "clean top bin"
hypothesis, its negation, `hlast`, `hIH`) is needed: the length hypotheses alone
already pin the extremal value.
-/

theorem Submission.three_lower_one_lowthird_tinylower : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → t3 ≤ (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) → (∀ (x : ℝ), x ∈ G (Fin.last n) → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x) → (¬ ∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x) → 4 ≤ n → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn G t1 t2 t3 hsum hpos hlen h3 hsplit htop3 hsingle htwo hIH hlast hmid ht3 hge hnotall h4
  -- The denominator `D = 2^(n+1) - 1` and the scale `c = 1/D`.
  set D : ℝ := (2 : ℝ) ^ (n + 1) - 1 with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    have h2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ _ _
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [h2]; nlinarith
  have hcpos : (0 : ℝ) < 1 / D := one_div_pos.mpr hDpos
  -- The shape: exactly `n + 4` pieces.
  have hN : (List.ofFn G).flatten.length = n + 4 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h1 : ∀ i : Fin ((k + 1) + 2), (i : ℕ) < k + 1 → (G i).length = 1 := by
      intro i hi
      exact hsingle i (by omega)
    have h2 : (G ⟨k + 1, by omega⟩).length = 2 :=
      htwo ⟨k + 1, by omega⟩ rfl
    have h3 : (G ⟨k + 1 + 1, by omega⟩).length = 3 :=
      htop3 ⟨k + 1 + 1, by omega⟩ rfl
    have hlen3 := Submission.Obl.smallestlow_all_pieces_ge_c.length_flatten_ofFn_three
      (k := k + 1) G h1 h2 h3
    omega
  -- Nonempty bins and the geometric cap on the bin sums.
  have hne : ∀ j : Fin (n + 1), G j ≠ [] := by
    intro j hj
    have h := hsum j
    rw [hj, List.sum_nil] at h
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) / D := div_pos (by positivity) hDpos
    linarith
  have hcap : ∀ j : Fin (n + 1), (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * (1 / D) := by
    intro j
    rw [hsum j, div_eq_mul_inv, one_div]
  -- The general core bound, at `m = n + 1` and `c = 1/D`.
  have hcore := Submission.Obl.many_cut_three_near_many.coreN (n + 1) (1 / D) hcpos
    (List.ofFn G).flatten.length G hne hcap hpos rfl
  unfold Submission.Obl.many_cut_three_near_many.Good at hcore
  -- The total mass is one.
  have hsumQ : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    have hb : ∀ j : Fin (n + 1), (G j).sum = (2 : ℝ) ^ (j : ℕ) * (1 / D) := by
      intro j
      rw [hsum j, div_eq_mul_inv, one_div]
    simp only [hb]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, ← hDdef]
    field_simp
  -- The exponent left after the shape is `n - 2`.
  have hexp : 2 * (n + 1) - (List.ofFn G).flatten.length = n - 2 := by
    rw [hN]; omega
  have hexp2 : 2 * (n + 1) - (List.ofFn G).flatten.length - 1 = n - 3 := by
    rw [hexp]; omega
  -- Convert `F (n-2) * (1/D)` into the form of the goal.
  have hFval : Submission.Obl.many_cut_three_near_many.F (n - 2) * (1 / D)
      = ((2 : ℝ) ^ (n - 2) + (-1 : ℝ) ^ (n - 3)) / (3 * D) := by
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    rw [hn2, Submission.Obl.many_cut_three_near_many.F_succ,
      show n - 3 + 1 = n - 2 from by omega]
    field_simp
  -- The alternating-sum bound.
  have halt : ((2 : ℝ) ^ (n - 2) + (-1 : ℝ) ^ (n - 3)) / (3 * D)
      ≤ Submission.Obl.push_step_two.alt (List.ofFn G).flatten := by
    rw [← hFval]
    have h1 : Submission.Obl.many_cut_three_near_many.F
          (2 * (n + 1) - (List.ofFn G).flatten.length) * (1 / D)
        - (((2 : ℝ) ^ (n + 1) - 1) * (1 / D) - (List.ofFn G).flatten.sum)
        ≤ Submission.Obl.push_step_two.alt (List.ofFn G).flatten := hcore
    rw [hexp] at h1
    have hdelta : ((2 : ℝ) ^ (n + 1) - 1) * (1 / D) - (List.ofFn G).flatten.sum = 0 := by
      rw [hsumQ, ← hDdef]
      field_simp
      ring
    linarith
  -- `2 * firstPlayerShare = sum + alt` and `sum = 1` close the goal.
  have hfps := Submission.Obl.push_step_two.two_mul_firstPlayerShare (List.ofFn G).flatten
  rw [hsumQ] at hfps
  rw [hexp2, hexp]
  linarith
