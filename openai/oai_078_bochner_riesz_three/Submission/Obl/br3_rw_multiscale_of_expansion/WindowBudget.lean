import Submission.Obl.br3_rw_multiscale_of_expansion.ProfileWindows

namespace Submission.Obl.br3_rw_multiscale_of_expansion

/-- The fixed rescaling constant is absorbed by a small power on sufficiently
long windows, with the required window length independent of `N ≥ 1`. -/
theorem exists_window_length_for_constant (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ N L : ℕ, 0 < N → L₀ ≤ L →
      9 * (4 * (2 : ℝ) ^ N) ^ t ≤ (mesh N L) ^ (-ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((Real.log 9 + 3 * t * Real.log 2) / (ε * Real.log 2))
  refine ⟨L₀, ?_⟩
  intro N L hN hL
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hdepth : Real.log 9 + 3 * t * Real.log 2 ≤ ε * Real.log 2 * L := by
    have hh : (Real.log 9 + 3 * t * Real.log 2) / (ε * Real.log 2) ≤ (L : ℝ) :=
      hL₀.le.trans (Nat.cast_le.mpr hL)
    have hmul := (div_le_iff₀ (mul_pos hε hlog2)).mp hh
    nlinarith
  have hbase : 0 < 4 * (2 : ℝ) ^ N := by positivity
  have hC : 0 < 9 * (4 * (2 : ℝ) ^ N) ^ t := by positivity
  apply (Real.log_le_log_iff hC (Real.rpow_pos_of_pos (mesh_pos N L) _)).mp
  rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hbase _)),
    Real.log_rpow hbase, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, hlog4, Real.log_rpow (mesh_pos N L), log_mesh]
  have hbudget := mul_le_mul_of_nonneg_left hdepth hN0
  have hconstant : Real.log 9 + t * (2 * Real.log 2 + N * Real.log 2) ≤
      (N : ℝ) * (Real.log 9 + 3 * t * Real.log 2) := by
    have hh := mul_nonneg (sub_nonneg.mpr hN1)
      (add_nonneg hlog9 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) hlog2.le))
    nlinarith
  nlinarith

/-- Small separation forces an arbitrary prescribed terminal depth. -/
theorem depth_gt_of_small_separation (N K n : ℕ) {ρ : ℝ}
    (hρ : ρ < 4 * mesh N K) (hscale : mesh N n ≤ ρ / 4) : K < n := by
  by_contra h
  have hmesh := mesh_mono N (le_of_not_gt h)
  linarith

/-- A complete quantitative profile localization: the input loss and the
positive proportion of retained scales are fixed before `N`, and the
normalized bottom cells obey any prescribed small-power Frostman loss. -/
theorem exists_local_frostman_window (d t ε : ℝ)
    (ht : 0 ≤ t) (htd : t < d) (hd2 : d ≤ 2) (hε : 0 < ε) :
    ∃ η θ : ℝ, 0 < η ∧ 0 < θ ∧ ∀ N : ℕ, 0 < N → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ n : ℕ,
        mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
        ∀ (P : Finset Plane)
          (_h : ExactProfile n (2 ^ (2 * N)) 9 P
            (Submission.Obl.br3_rw_regularize.blockGrid N)),
          P.Nonempty →
          Submission.Lib.BR3Incidence.Nonconcentrated ρ d (ρ ^ (-η)) P →
          ∃ a : ℕ, a ≤ n ∧ θ * n ≤ (n - a : ℕ) ∧
            ∀ x ∈ P, Submission.Lib.BR3Incidence.Nonconcentrated (mesh N (n - a)) t
              ((mesh N (n - a)) ^ (-ε)) (windowPoints N a n P x) := by
  obtain ⟨η, θ, hη, hθ, hwindow⟩ := exists_uniform_profile_window d t ht htd hd2
  obtain ⟨L₀, hL₀⟩ := exists_window_length_for_constant t ε ht hε
  refine ⟨η, θ, hη, hθ, ?_⟩
  intro N hN
  obtain ⟨n₀, hn₀⟩ := hwindow N hN
  obtain ⟨K, hK⟩ := exists_nat_gt (max (n₀ : ℝ) ((L₀ : ℝ) / θ))
  have hn₀K : n₀ ≤ K := Nat.cast_le.mp ((le_max_left _ _).trans hK.le)
  have hLK : (L₀ : ℝ) ≤ θ * K := by
    have hh := (div_le_iff₀ hθ).mp ((le_max_right _ _).trans hK.le)
    simpa only [mul_comm] using hh
  refine ⟨min 1 (4 * mesh N K),
    lt_min zero_lt_one (mul_pos (by norm_num) (mesh_pos N K)), ?_⟩
  intro ρ hρ hsmall n hscale hprev P h hne hnc
  have hρ1 : ρ ≤ 1 := (hsmall.trans_le (min_le_left _ _)).le
  have hKn : K < n := depth_gt_of_small_separation N K n
    (hsmall.trans_le (min_le_right _ _)) hscale
  have hn : 0 < n := (Nat.zero_le K).trans_lt hKn
  obtain ⟨a, han, hlength, hncwin⟩ :=
    hn₀ n (hn₀K.trans hKn.le) hn P h ρ hρ hρ1 hne hprev hnc
  have hL : L₀ ≤ n - a := by
    have hh : (L₀ : ℝ) ≤ (n - a : ℕ) :=
      (hLK.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKn.le) hθ.le)).trans hlength
    exact_mod_cast hh
  refine ⟨a, han, hlength, ?_⟩
  intro x hx
  exact (hncwin x hx).mono_constant (mesh_pos N (n - a)) (hL₀ N (n - a) hN hL)

end Submission.Obl.br3_rw_multiscale_of_expansion
