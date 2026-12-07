import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-
# `Submission.IMO2026P2.circumcentre_noncollinear`

If O is the circumcentre of A, K, L and the three points are pairwise distinct, then
A, K, L are not collinear (no point is equidistant from three distinct collinear points).

Strategy: suppose they were collinear. By `collinear_iff_of_mem` (with A as the base
point) there are a vector `v` and scalars `r1, r2` with `K - A = r1 • v` and
`L - A = r2 • v`; the pairwise distinctness of A, K, L forces `v ≠ 0`, `r1 ≠ 0`
and `r2 ≠ 0`. Squaring the two equalities `dist O A = dist O K` and
`dist O A = dist O L` and expanding with `norm_sub_sq_real` gives
`2 * ⟪O - A, K - A⟫ = ‖K - A‖^2` and the same with `L`. Substituting
`K - A = r1 • v`, `L - A = r2 • v` and cancelling `r1` resp. `r2` yields
`2 * x = r1 * y = r2 * y` with `x = ⟪O - A, v⟫` and `y = ⟪v, v⟫`; hence
`(r1 - r2) * y = 0`, so either `r1 = r2` (then `K = L`) or `y = 0` (then
`‖v‖ = 0`, hence `v = 0`) -- both contradict what distinctness gave us.
-/

theorem Submission.IMO2026P2.circumcentre_noncollinear : ∀ (A K L O : IMO2026P2.Plane) (hO : IMO2026P2.IsCircumcentre A K L O) (hne : A ≠ K ∧ A ≠ L ∧ K ≠ L), ¬ Collinear ℝ ({A, K, L} : Set IMO2026P2.Plane) := by
  intro A K L O hO hne hcol
  have hneAK : A ≠ K := hne.1
  have hneAL : A ≠ L := hne.2.1
  have hneKL : K ≠ L := hne.2.2

  -- The collinear points all lie on one line through A: K - A = r1 • v, L - A = r2 • v.
  have hA : A ∈ ({A, K, L} : Set IMO2026P2.Plane) := by simp
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ) (h := hA)).mp hcol
  obtain ⟨r1, hrK⟩ := hv K (by simp)
  obtain ⟨r2, hrL⟩ := hv L (by simp)
  -- `+ᵥ` is definitionally `+` on the plane; rewrite the equalities in plain group form.
  have hKline : K = r1 • v + A := hrK
  have hLline : L = r2 • v + A := hrL
  have hr1v : K - A = r1 • v := by rw [hKline]; abel
  have hr2v : L - A = r2 • v := by rw [hLline]; abel

  -- The pairwise distinctness forces v, r1, r2 nonzero.
  have hv0 : v ≠ 0 := by
    by_contra h
    have hKA : K = A := by rw [hKline, h, smul_zero]; abel
    exact hneAK hKA.symm
  have hr10 : r1 ≠ 0 := by
    by_contra h
    have hKA : K = A := by rw [hKline, h, zero_smul]; abel
    exact hneAK hKA.symm
  have hr20 : r2 ≠ 0 := by
    by_contra h
    have hLA : L = A := by rw [hLline, h, zero_smul]; abel
    exact hneAL hLA.symm

  -- O is equidistant from A, K, L; square the equalities and expand.
  have hOKd : dist O A = dist O K := hO.1
  have hOLd : dist O A = dist O L := hO.2
  have hdA : dist O A = ‖O - A‖ := dist_eq_norm O A
  have hdK : dist O K = ‖O - K‖ := dist_eq_norm O K
  have hdL : dist O L = ‖O - L‖ := dist_eq_norm O L
  have hOK : O - K = (O - A) - (K - A) := by abel
  have hOL : O - L = (O - A) - (L - A) := by abel
  have hexpK : ‖O - K‖ ^ 2 = ‖O - A‖ ^ 2 - 2 * inner ℝ (O - A) (K - A) + ‖K - A‖ ^ 2 := by
    rw [hOK, norm_sub_sq_real]
  have hsqK : ‖O - K‖ ^ 2 = ‖O - A‖ ^ 2 := by
    rw [← hdK, ← hdA]
    exact congrArg (· ^ 2) hOKd.symm
  have h1 : 2 * inner ℝ (O - A) (K - A) = ‖K - A‖ ^ 2 := by
    calc 2 * inner ℝ (O - A) (K - A)
        = ‖O - A‖ ^ 2 - (‖O - A‖ ^ 2 - 2 * inner ℝ (O - A) (K - A) + ‖K - A‖ ^ 2) + ‖K - A‖ ^ 2 := by ring
      _ = ‖O - A‖ ^ 2 - ‖O - K‖ ^ 2 + ‖K - A‖ ^ 2 := by rw [hexpK]
      _ = ‖K - A‖ ^ 2 := by rw [hsqK]; abel
  have hexpL : ‖O - L‖ ^ 2 = ‖O - A‖ ^ 2 - 2 * inner ℝ (O - A) (L - A) + ‖L - A‖ ^ 2 := by
    rw [hOL, norm_sub_sq_real]
  have hsqL : ‖O - L‖ ^ 2 = ‖O - A‖ ^ 2 := by
    rw [← hdL, ← hdA]
    exact congrArg (· ^ 2) hOLd.symm
  have h2 : 2 * inner ℝ (O - A) (L - A) = ‖L - A‖ ^ 2 := by
    calc 2 * inner ℝ (O - A) (L - A)
        = ‖O - A‖ ^ 2 - (‖O - A‖ ^ 2 - 2 * inner ℝ (O - A) (L - A) + ‖L - A‖ ^ 2) + ‖L - A‖ ^ 2 := by ring
      _ = ‖O - A‖ ^ 2 - ‖O - L‖ ^ 2 + ‖L - A‖ ^ 2 := by rw [hexpL]
      _ = ‖L - A‖ ^ 2 := by rw [hsqL]; abel

  -- Substitute K - A = r1 • v and L - A = r2 • v, then cancel r1 resp. r2.
  set x : ℝ := inner ℝ (O - A) v
  set y : ℝ := inner ℝ v v
  have h1s : 2 * (r1 * x) = r1 * (r1 * y) := by
    rw [hr1v] at h1
    rw [real_inner_smul_right, ← real_inner_self_eq_norm_sq,
        real_inner_smul_left, real_inner_smul_right] at h1
    exact h1
  have h1c : 2 * x = r1 * y := by
    apply (mul_left_cancel₀ hr10)
    have htmp : r1 * (2 * x) = 2 * (r1 * x) := by ring
    rw [htmp]
    exact h1s
  have h2s : 2 * (r2 * x) = r2 * (r2 * y) := by
    rw [hr2v] at h2
    rw [real_inner_smul_right, ← real_inner_self_eq_norm_sq,
        real_inner_smul_left, real_inner_smul_right] at h2
    exact h2
  have h2c : 2 * x = r2 * y := by
    apply (mul_left_cancel₀ hr20)
    have htmp : r2 * (2 * x) = 2 * (r2 * x) := by ring
    rw [htmp]
    exact h2s

  -- From r1 * y = r2 * y: (r1 - r2) * y = 0.
  have heq : r1 * y = r2 * y := h1c.symm.trans h2c
  have hsub : r1 * y - r2 * y = 0 := by rw [heq, sub_self]
  have hfact : (r1 - r2) * y = r1 * y - r2 * y := by ring
  have hdiff : (r1 - r2) * y = 0 := by rw [hfact, hsub]
  rcases (mul_eq_zero.mp hdiff) with (h | hy)
  · -- r1 - r2 = 0: then K = L.
    have h12 : r1 = r2 := sub_eq_zero.mp h
    have hKL : K = L := by
      calc K = r1 • v + A := by rw [hKline]
        _ = r2 • v + A := by rw [h12]
        _ = L := by rw [← hLline]
    exact hneKL hKL
  · -- y = 0: then ‖v‖ = 0, hence v = 0.
    have hsq : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hy
    have h0 : ‖v‖ = 0 := by
      rw [sq_eq_zero_iff] at hsq
      exact hsq
    have hv0' : v = 0 := by
      rw [norm_eq_zero] at h0
      exact h0
    exact hv0 hv0'
