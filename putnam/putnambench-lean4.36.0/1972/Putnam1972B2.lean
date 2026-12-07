import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

noncomputable abbrev putnam_1972_b2_solution : ℝ → ℝ → ℝ := fun s v : ℝ ↦ 2 * s / v

private lemma putnam_1972_b2_deriv_quad (c u : ℝ) :
    deriv (fun y : ℝ ↦ c * y ^ 2) u = 2 * c * u := by
  rw [deriv_const_mul]
  · rw [deriv_pow_field]
    ring
  · exact differentiableAt_id.pow 2

private lemma putnam_1972_b2_deriv_linear (c u : ℝ) :
    deriv (fun y : ℝ ↦ c * y) u = c := by
  simpa using ((hasDerivAt_id u).const_mul c).deriv
/--
Let $x : \mathbb{R} \to \mathbb{R}$ be a twice differentiable function whose second derivative is nonstrictly decreasing. If $x(t) - x(0) = s$, $x'(0) = 0$, and $x'(t) = v$ for some $t > 0$, find the maximum possible value of $t$ in terms of $s$ and $v$.
-/
theorem putnam_1972_b2
    (s v : ℝ)
    (hs : s > 0)
    (hv : v > 0)
    (valid : ℝ → (ℝ → ℝ) → Prop)
    (hvalid : ∀ t x, valid t x ↔
      DifferentiableOn ℝ x (Set.Icc 0 t) ∧ DifferentiableOn ℝ (deriv x) (Set.Icc 0 t) ∧
      AntitoneOn (deriv (deriv x)) (Set.Icc 0 t) ∧
      deriv x 0 = 0 ∧ deriv x t = v ∧ x t - x 0 = s)
    : IsGreatest {t | ∃ x : ℝ → ℝ, valid t x} (putnam_1972_b2_solution s v) :=
  by
  classical
  constructor
  · dsimp [putnam_1972_b2_solution]
    set T : ℝ := 2 * s / v
    have hTpos : 0 < T := by
      dsimp [T]
      positivity
    have hTne : T ≠ 0 := hTpos.ne'
    let x : ℝ → ℝ := fun u ↦ (v / (2 * T)) * u ^ 2
    refine ⟨x, ?_⟩
    rw [hvalid T x]
    have hderiv_x : deriv x = fun u ↦ (v / T) * u := by
      funext u
      dsimp [x]
      rw [putnam_1972_b2_deriv_quad]
      field_simp [hTne]
    have hderiv_deriv_x : deriv (deriv x) = fun _ ↦ v / T := by
      funext u
      rw [hderiv_x]
      exact putnam_1972_b2_deriv_linear (v / T) u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · rw [hderiv_x]
      fun_prop
    · rw [hderiv_deriv_x]
      exact antitoneOn_const
    · rw [hderiv_x]
      ring
    · rw [hderiv_x]
      field_simp [hTne]
    · dsimp [x]
      dsimp [T] at hTne ⊢
      field_simp [hTne, hv.ne']
      ring
  · intro t htmem
    rcases htmem with ⟨x, hxvalid⟩
    have hx := (hvalid t x).mp hxvalid
    rcases hx with ⟨hxdiff, hddiff, hanti, hx0, hxt, hxs⟩
    dsimp [putnam_1972_b2_solution]
    by_cases htpos : 0 < t
    · have htle : 0 ≤ t := htpos.le
      have hconc : ConcaveOn ℝ (Set.Icc 0 t) (deriv x) := by
        refine (hanti.mono interior_subset).concaveOn_of_deriv (convex_Icc 0 t) ?_ ?_
        · exact hddiff.continuousOn
        · exact hddiff.mono interior_subset
      have hpoint :
          ∀ u ∈ Set.Icc 0 t, (v / t) * u ≤ deriv x u := by
        intro u hu
        set a : ℝ := (t - u) / t
        set b : ℝ := u / t
        have h0mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, htle⟩
        have htmem' : t ∈ Set.Icc 0 t := ⟨htle, le_rfl⟩
        have ha : 0 ≤ a := by
          dsimp [a]
          exact div_nonneg (sub_nonneg.mpr hu.2) htle
        have hb : 0 ≤ b := by
          dsimp [b]
          exact div_nonneg hu.1 htle
        have hab : a + b = 1 := by
          dsimp [a, b]
          field_simp [htpos.ne']
          ring
        have harg : a • (0 : ℝ) + b • t = u := by
          dsimp [a, b]
          field_simp [htpos.ne']
          ring
        have hline := hconc.2 h0mem htmem' ha hb hab
        calc
          (v / t) * u = a * deriv x 0 + b * deriv x t := by
            rw [hx0, hxt]
            dsimp [a, b]
            field_simp [htpos.ne']
            ring
          _ = a • deriv x 0 + b • deriv x t := by simp [smul_eq_mul]
          _ ≤ deriv x (a • (0 : ℝ) + b • t) := hline
          _ = deriv x u := by rw [harg]
      have hlin_int :
          IntervalIntegrable (fun u : ℝ ↦ (v / t) * u) volume 0 t := by
        exact (continuous_const.mul continuous_id).intervalIntegrable 0 t
      have hderiv_int : IntervalIntegrable (deriv x) volume 0 t := by
        exact hddiff.continuousOn.intervalIntegrable_of_Icc htle
      have hint_le :
          (∫ u in (0 : ℝ)..t, (v / t) * u) ≤ ∫ u in (0 : ℝ)..t, deriv x u := by
        exact intervalIntegral.integral_mono_on htle hlin_int hderiv_int hpoint
      have hlin_eval : (∫ u in (0 : ℝ)..t, (v / t) * u) = v * t / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        field_simp [htpos.ne']
        ring
      have hderiv_eq : (∫ u in (0 : ℝ)..t, deriv x u) = x t - x 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htle hxdiff.continuousOn ?_
          hderiv_int
        intro u hu
        exact (hxdiff.differentiableAt (Icc_mem_nhds_iff.mpr hu)).hasDerivAt
      have harea : v * t / 2 ≤ s := by
        calc
          v * t / 2 = ∫ u in (0 : ℝ)..t, (v / t) * u := hlin_eval.symm
          _ ≤ ∫ u in (0 : ℝ)..t, deriv x u := hint_le
          _ = s := by rw [hderiv_eq, hxs]
      exact (le_div_iff₀ hv).mpr (by nlinarith [harea])
    · have ht_nonpos : t ≤ 0 := le_of_not_gt htpos
      have hsol_pos : 0 < 2 * s / v := by positivity
      linarith
