import Mathlib

open Filter

private lemma putnam_1975_a5_deriv_deriv_eq_iteratedDeriv_two
    (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv g) x = iteratedDeriv 2 g x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma putnam_1975_a5_prod_deriv (y1 y2 : ℝ → ℝ) (hy1 : ContDiff ℝ 2 y1)
    (hy2 : ContDiff ℝ 2 y2) :
    deriv (fun t => y1 t * y2 t) =
      fun t => deriv y1 t * y2 t + y1 t * deriv y2 t := by
  funext x
  simpa only using (deriv_mul
    ((hy1.differentiable (by norm_num)).differentiableAt : DifferentiableAt ℝ y1 x)
    ((hy2.differentiable (by norm_num)).differentiableAt : DifferentiableAt ℝ y2 x))

private lemma putnam_1975_a5_prod_second_deriv (y1 y2 : ℝ → ℝ)
    (hy1 : ContDiff ℝ 2 y1) (hy2 : ContDiff ℝ 2 y2) (x : ℝ) :
    iteratedDeriv 2 (fun t => y1 t * y2 t) x =
      iteratedDeriv 2 y1 x * y2 x + 2 * deriv y1 x * deriv y2 x +
        y1 x * iteratedDeriv 2 y2 x := by
  rw [show iteratedDeriv 2 (fun t => y1 t * y2 t) =
      deriv (deriv (fun t => y1 t * y2 t)) by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  rw [putnam_1975_a5_prod_deriv y1 y2 hy1 hy2]
  have hdy1 : DifferentiableAt ℝ (deriv y1) x := by
    simpa [iteratedDeriv_one] using
      ((ContDiff.differentiable_iteratedDeriv' (f := y1) 1
        (by simpa using hy1)).differentiableAt (x := x))
  have hdy2 : DifferentiableAt ℝ (deriv y2) x := by
    simpa [iteratedDeriv_one] using
      ((ContDiff.differentiable_iteratedDeriv' (f := y2) 1
        (by simpa using hy2)).differentiableAt (x := x))
  have hy1at : DifferentiableAt ℝ y1 x :=
    (hy1.differentiable (by norm_num)).differentiableAt
  have hy2at : DifferentiableAt ℝ y2 x :=
    (hy2.differentiable (by norm_num)).differentiableAt
  have h1 : deriv (fun t => deriv y1 t * y2 t + y1 t * deriv y2 t) x =
      deriv (fun t => deriv y1 t * y2 t) x +
        deriv (fun t => y1 t * deriv y2 t) x := by
    simpa only using (deriv_add (hdy1.mul hy2at) (hy1at.mul hdy2))
  rw [h1]
  rw [show deriv (fun t => deriv y1 t * y2 t) x =
      deriv (deriv y1) x * y2 x + deriv y1 x * deriv y2 x by
    simpa only using deriv_mul hdy1 hy2at]
  rw [show deriv (fun t => y1 t * deriv y2 t) x =
      deriv y1 x * deriv y2 x + y1 x * deriv (deriv y2) x by
    simpa only using deriv_mul hy1at hdy2]
  rw [putnam_1975_a5_deriv_deriv_eq_iteratedDeriv_two]
  rw [putnam_1975_a5_deriv_deriv_eq_iteratedDeriv_two]
  ring

private lemma putnam_1975_a5_second_deriv_sq_at (s : ℝ → ℝ) (x : ℝ)
    (hs : ContDiffAt ℝ 2 s x) :
    iteratedDeriv 2 (fun t => s t * s t) x =
      2 * s x * iteratedDeriv 2 s x + 2 * (deriv s x)^2 := by
  rw [show iteratedDeriv 2 (fun t => s t * s t) =
      deriv (deriv (fun t => s t * s t)) by
    rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hs_at : DifferentiableAt ℝ s x := hs.differentiableAt (by norm_num)
  have hds_at : DifferentiableAt ℝ (deriv s) x :=
    (ContDiffAt.derivWithin (m := 1) hs (by norm_num)).differentiableAt (by norm_num)
  have hderiv_sq_event : deriv (fun t => s t * s t) =ᶠ[nhds x]
      fun t => deriv s t * s t + s t * deriv s t := by
    filter_upwards [hs.eventually (by norm_num)] with t hst
    have hst_at : DifferentiableAt ℝ s t := hst.differentiableAt (by norm_num)
    simpa only using deriv_mul hst_at hst_at
  rw [hderiv_sq_event.deriv_eq]
  have h1 : deriv (fun t => deriv s t * s t + s t * deriv s t) x =
      deriv (fun t => deriv s t * s t) x + deriv (fun t => s t * deriv s t) x := by
    simpa only using (deriv_add (hds_at.mul hs_at) (hs_at.mul hds_at))
  rw [h1]
  rw [show deriv (fun t => deriv s t * s t) x =
      deriv (deriv s) x * s x + deriv s x * deriv s x by
    simpa only using deriv_mul hds_at hs_at]
  rw [show deriv (fun t => s t * deriv s t) x =
      deriv s x * deriv s x + s x * deriv (deriv s) x by
    simpa only using deriv_mul hs_at hds_at]
  rw [putnam_1975_a5_deriv_deriv_eq_iteratedDeriv_two]
  ring

private lemma putnam_1975_a5_sqrt_prod_second
    (f y1 y2 : ℝ → ℝ) (hy1 : ContDiff ℝ 2 y1) (hy2 : ContDiff ℝ 2 y2)
    (hy1sol : ∀ x : ℝ, iteratedDeriv 2 y1 x = f x * y1 x)
    (hy2sol : ∀ x : ℝ, iteratedDeriv 2 y2 x = f x * y2 x)
    {x : ℝ} (hypos : y1 x > 0 ∧ y2 x > 0) :
    let s : ℝ → ℝ := fun t => Real.sqrt (y1 t * y2 t)
    iteratedDeriv 2 s x =
      f x * s x - (y1 x * deriv y2 x - deriv y1 x * y2 x)^2 / (4 * (s x)^3) := by
  intro s
  let u : ℝ → ℝ := fun t => y1 t * y2 t
  have hy1pos : 0 < y1 x := hypos.1
  have hy2pos : 0 < y2 x := hypos.2
  have hupos : 0 < u x := mul_pos hy1pos hy2pos
  have hu_ne : u x ≠ 0 := ne_of_gt hupos
  have hcu : ContDiff ℝ 2 u := hy1.mul hy2
  have hsu_at : ContDiffAt ℝ 2 s x := by
    simpa [s, u] using (hcu.contDiffAt.sqrt hu_ne)
  have hs_pos : 0 < s x := by
    simpa [s, u] using Real.sqrt_pos_of_pos hupos
  have hs_ne : s x ≠ 0 := ne_of_gt hs_pos
  have hs_sq : (s x)^2 = y1 x * y2 x := by
    simpa [s, u, pow_two] using Real.sq_sqrt (le_of_lt hupos)
  have hu_pos_event : u ⁻¹' Set.Ioi (0 : ℝ) ∈ nhds x :=
    hcu.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hupos)
  have hsq_event : (fun t => s t * s t) =ᶠ[nhds x] u := by
    filter_upwards [hu_pos_event] with t ht
    have hnonneg : 0 ≤ u t := le_of_lt ht
    calc
      s t * s t = (Real.sqrt (u t))^2 := by simp [s, u, pow_two]
      _ = u t := Real.sq_sqrt hnonneg
  have hsq_second := hsq_event.iteratedDeriv_eq 2
  have hsq_formula := putnam_1975_a5_second_deriv_sq_at s x hsu_at
  have hu_deriv : deriv u x = deriv y1 x * y2 x + y1 x * deriv y2 x := by
    simpa [u] using congrFun (putnam_1975_a5_prod_deriv y1 y2 hy1 hy2) x
  have hs_deriv :
      deriv s x = (deriv y1 x * y2 x + y1 x * deriv y2 x) / (2 * s x) := by
    calc
      deriv s x = deriv u x / (2 * Real.sqrt (u x)) := by
        simpa [s, u] using
          deriv_sqrt ((hcu.differentiable (by norm_num)).differentiableAt (x := x)) hu_ne
      _ = (deriv y1 x * y2 x + y1 x * deriv y2 x) / (2 * s x) := by
        simp [s, u, hu_deriv]
  have hu_second :
      iteratedDeriv 2 u x = 2 * f x * (y1 x * y2 x) + 2 * deriv y1 x * deriv y2 x := by
    calc
      iteratedDeriv 2 u x =
          iteratedDeriv 2 y1 x * y2 x + 2 * deriv y1 x * deriv y2 x +
            y1 x * iteratedDeriv 2 y2 x :=
        putnam_1975_a5_prod_second_deriv y1 y2 hy1 hy2 x
      _ = 2 * f x * (y1 x * y2 x) + 2 * deriv y1 x * deriv y2 x := by
        rw [hy1sol x, hy2sol x]
        ring
  have hsecond_relation :
      iteratedDeriv 2 u x = 2 * s x * iteratedDeriv 2 s x + 2 * (deriv s x)^2 := by
    rw [← hsq_second]
    exact hsq_formula
  have hds_mul : 2 * s x * deriv s x = deriv y1 x * y2 x + y1 x * deriv y2 x := by
    field_simp [hs_ne] at hs_deriv ⊢
    linarith
  have hds_sq : 4 * (s x)^2 * (deriv s x)^2 =
      (deriv y1 x * y2 x + y1 x * deriv y2 x)^2 := by
    calc
      4 * (s x)^2 * (deriv s x)^2 = (2 * s x * deriv s x)^2 := by ring
      _ = (deriv y1 x * y2 x + y1 x * deriv y2 x)^2 := by rw [hds_mul]
  have hu2S :
      iteratedDeriv 2 u x = 2 * f x * (s x)^2 + 2 * deriv y1 x * deriv y2 x := by
    calc
      iteratedDeriv 2 u x =
          2 * f x * (y1 x * y2 x) + 2 * deriv y1 x * deriv y2 x := hu_second
      _ = 2 * f x * (s x)^2 + 2 * deriv y1 x * deriv y2 x := by rw [hs_sq]
  have hrel : 4 * (s x)^3 * iteratedDeriv 2 s x =
      4 * f x * (s x)^4 + 4 * (s x)^2 * deriv y1 x * deriv y2 x -
        (deriv y1 x * y2 x + y1 x * deriv y2 x)^2 := by
    nlinarith [hu2S, hsecond_relation, hds_sq]
  have halg2 : 4 * (s x)^2 * deriv y1 x * deriv y2 x -
      (deriv y1 x * y2 x + y1 x * deriv y2 x)^2 =
        - (y1 x * deriv y2 x - deriv y1 x * y2 x)^2 := by
    rw [hs_sq]
    ring
  field_simp [hs_ne]
  nlinarith [hrel, halg2]

private lemma putnam_1975_a5_wronskian_deriv_zero (f y1 y2 : ℝ → ℝ)
    (hy1 : ContDiff ℝ 2 y1) (hy2 : ContDiff ℝ 2 y2)
    (hy1sol : ∀ x : ℝ, iteratedDeriv 2 y1 x = f x * y1 x)
    (hy2sol : ∀ x : ℝ, iteratedDeriv 2 y2 x = f x * y2 x) :
    ∀ x : ℝ, deriv (fun t => y1 t * deriv y2 t - deriv y1 t * y2 t) x = 0 := by
  intro x
  have hy1at : DifferentiableAt ℝ y1 x :=
    (hy1.differentiable (by norm_num)).differentiableAt
  have hy2at : DifferentiableAt ℝ y2 x :=
    (hy2.differentiable (by norm_num)).differentiableAt
  have hdy1 : DifferentiableAt ℝ (deriv y1) x :=
    (ContDiff.differentiable_deriv_two hy1).differentiableAt
  have hdy2 : DifferentiableAt ℝ (deriv y2) x :=
    (ContDiff.differentiable_deriv_two hy2).differentiableAt
  have hprod1 : deriv (fun t => y1 t * deriv y2 t) x =
      deriv y1 x * deriv y2 x + y1 x * deriv (deriv y2) x := by
    simpa only using deriv_mul hy1at hdy2
  have hprod2 : deriv (fun t => deriv y1 t * y2 t) x =
      deriv (deriv y1) x * y2 x + deriv y1 x * deriv y2 x := by
    simpa only using deriv_mul hdy1 hy2at
  have hsub : deriv (fun t => y1 t * deriv y2 t - deriv y1 t * y2 t) x =
      deriv (fun t => y1 t * deriv y2 t) x -
        deriv (fun t => deriv y1 t * y2 t) x := by
    simpa only using deriv_sub (hy1at.mul hdy2) (hdy1.mul hy2at)
  rw [hsub, hprod1, hprod2]
  rw [putnam_1975_a5_deriv_deriv_eq_iteratedDeriv_two]
  rw [putnam_1975_a5_deriv_deriv_eq_iteratedDeriv_two]
  rw [hy1sol x, hy2sol x]
  ring

private lemma putnam_1975_a5_wronskian_const (f y1 y2 : ℝ → ℝ)
    (hy1 : ContDiff ℝ 2 y1) (hy2 : ContDiff ℝ 2 y2)
    (hy1sol : ∀ x : ℝ, iteratedDeriv 2 y1 x = f x * y1 x)
    (hy2sol : ∀ x : ℝ, iteratedDeriv 2 y2 x = f x * y2 x) :
    ∀ x a : ℝ,
      y1 x * deriv y2 x - deriv y1 x * y2 x =
        y1 a * deriv y2 a - deriv y1 a * y2 a := by
  intro x a
  let W : ℝ → ℝ := fun t => y1 t * deriv y2 t - deriv y1 t * y2 t
  have hWdiff : Differentiable ℝ W := by
    dsimp [W]
    exact ((hy1.differentiable (by norm_num)).mul
      (ContDiff.differentiable_deriv_two hy2)).sub
      ((ContDiff.differentiable_deriv_two hy1).mul (hy2.differentiable (by norm_num)))
  have hWderiv : ∀ t, deriv W t = 0 := by
    intro t
    exact putnam_1975_a5_wronskian_deriv_zero f y1 y2 hy1 hy2 hy1sol hy2sol t
  simpa [W] using is_const_of_deriv_eq_zero hWdiff hWderiv x a

private lemma putnam_1975_a5_second_order_zero_forward (f g : ℝ → ℝ)
    (hfcont : Continuous f) (hg : ContDiff ℝ 2 g)
    (hsol : ∀ x : ℝ, iteratedDeriv 2 g x = f x * g x)
    {a b : ℝ} (hg0 : g a = 0) (hdg0 : deriv g a = 0) :
    ∀ x ∈ Set.Icc a b, g x = 0 := by
  let G : ℝ → ℝ × ℝ := fun t => (g t, deriv g t)
  let G' : ℝ → ℝ × ℝ := fun t => (deriv g t, f t * g t)
  rcases isCompact_Icc.exists_bound_of_continuousOn (hfcont.continuousOn) with ⟨C, hC⟩
  let K : ℝ := max 1 C
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    dsimp [G]
    exact (hg.continuous.continuousOn).prodMk
      ((hg.continuous_deriv (by norm_num)).continuousOn)
  have hGderiv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt G (G' t) (Set.Ici t) t := by
    intro t ht
    have hg_at : DifferentiableAt ℝ g t :=
      (hg.differentiable (by norm_num)).differentiableAt
    have hdg_at : DifferentiableAt ℝ (deriv g) t :=
      (ContDiff.differentiable_deriv_two hg).differentiableAt
    have hpair := hg_at.hasDerivAt.prodMk hdg_at.hasDerivAt
    rw [show deriv (deriv g) t = f t * g t by
      rw [putnam_1975_a5_deriv_deriv_eq_iteratedDeriv_two, hsol t]] at hpair
    exact hpair.hasDerivWithinAt
  have hinit : G a = 0 := by
    ext <;> simp [G, hg0, hdg0]
  have hbound : ∀ t ∈ Set.Ico a b, ‖G' t‖ ≤ K * ‖G t‖ := by
    intro t ht
    have htcc : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
    have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
    have hCK : C ≤ K := le_max_right _ _
    have hKnonneg : 0 ≤ K := by linarith
    have hfK : ‖f t‖ ≤ K := (hC t htcc).trans hCK
    have hleft : ‖deriv g t‖ ≤ K * max ‖g t‖ ‖deriv g t‖ := by
      have hle : ‖deriv g t‖ ≤ max ‖g t‖ ‖deriv g t‖ := le_max_right _ _
      exact hle.trans (le_mul_of_one_le_left (by positivity) hK1)
    have hright : ‖f t * g t‖ ≤ K * max ‖g t‖ ‖deriv g t‖ := by
      rw [norm_mul]
      exact mul_le_mul hfK (le_max_left _ _) (norm_nonneg _) hKnonneg
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le hleft hright
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hGcont hGderiv hinit hbound
  intro x hx
  have hxG : G x = 0 := hzero x hx
  exact congrArg Prod.fst hxG

private lemma putnam_1975_a5_second_order_zero_of_initial (f g : ℝ → ℝ)
    (hfcont : Continuous f) (hg : ContDiff ℝ 2 g)
    (hsol : ∀ x : ℝ, iteratedDeriv 2 g x = f x * g x)
    {a : ℝ} (hg0 : g a = 0) (hdg0 : deriv g a = 0) :
    ∀ x : ℝ, g x = 0 := by
  intro x
  by_cases hax : a ≤ x
  · exact putnam_1975_a5_second_order_zero_forward f g hfcont hg hsol
      hg0 hdg0 x ⟨hax, le_rfl⟩
  · have hxa : x ≤ a := le_of_not_ge hax
    let fr : ℝ → ℝ := fun t => f (-t)
    let gr : ℝ → ℝ := fun t => g (-t)
    have hfrcont : Continuous fr := hfcont.comp continuous_neg
    have hgr : ContDiff ℝ 2 gr := hg.comp contDiff_neg
    have hgrsol : ∀ t : ℝ, iteratedDeriv 2 gr t = fr t * gr t := by
      intro t
      dsimp [fr, gr]
      rw [iteratedDeriv_comp_neg]
      rw [hsol (-t)]
      norm_num
    have hgr0 : gr (-a) = 0 := by simp [gr, hg0]
    have hdgr0 : deriv gr (-a) = 0 := by
      dsimp [gr]
      rw [deriv_comp_neg]
      simp [hdg0]
    have hxmem : -x ∈ Set.Icc (-a) (-x) := ⟨neg_le_neg hxa, le_rfl⟩
    have hres := putnam_1975_a5_second_order_zero_forward fr gr hfrcont hgr hgrsol
      hgr0 hdgr0 (-x) hxmem
    simpa [gr] using hres

private lemma putnam_1975_a5_wronskian_ne_at
    (f y1 y2 : ℝ → ℝ) (hfcont : Continuous f)
    (hy1 : ContDiff ℝ 2 y1) (hy2 : ContDiff ℝ 2 y2)
    (hy1sol : ∀ x : ℝ, iteratedDeriv 2 y1 x = f x * y1 x)
    (hy2sol : ∀ x : ℝ, iteratedDeriv 2 y2 x = f x * y2 x)
    (hylinindep :
      ∀ c1 c2 : ℝ, (∀ x : ℝ, c1 * y1 x + c2 * y2 x = 0) → (c1 = 0 ∧ c2 = 0))
    {a : ℝ} (hypos : y1 a > 0 ∧ y2 a > 0) :
    y1 a * deriv y2 a - deriv y1 a * y2 a ≠ 0 := by
  intro hW0
  let g : ℝ → ℝ := fun t => y2 a * y1 t - y1 a * y2 t
  have hgdiff : ContDiff ℝ 2 g := by
    dsimp [g]
    simpa [smul_eq_mul] using (hy1.const_smul (y2 a)).sub (hy2.const_smul (y1 a))
  have hgsol : ∀ x : ℝ, iteratedDeriv 2 g x = f x * g x := by
    intro x
    have h1 : ContDiffAt ℝ 2 (fun t => y2 a * y1 t) x := by
      simpa [smul_eq_mul] using ((hy1.const_smul (y2 a)).contDiffAt (x := x))
    have h2 : ContDiffAt ℝ 2 (fun t => y1 a * y2 t) x := by
      simpa [smul_eq_mul] using ((hy2.const_smul (y1 a)).contDiffAt (x := x))
    calc
      iteratedDeriv 2 g x =
          y2 a * iteratedDeriv 2 y1 x - y1 a * iteratedDeriv 2 y2 x := by
        dsimp [g]
        calc
          iteratedDeriv 2 (fun t => y2 a * y1 t - y1 a * y2 t) x =
              iteratedDeriv 2 (fun t => y2 a * y1 t) x -
                iteratedDeriv 2 (fun t => y1 a * y2 t) x := by
            simpa only using iteratedDeriv_sub h1 h2
          _ = y2 a * iteratedDeriv 2 y1 x - y1 a * iteratedDeriv 2 y2 x := by
            rw [iteratedDeriv_const_mul (hy1.contDiffAt (x := x)),
              iteratedDeriv_const_mul (hy2.contDiffAt (x := x))]
      _ = f x * g x := by
        rw [hy1sol x, hy2sol x]
        dsimp [g]
        ring
  have hg0 : g a = 0 := by
    dsimp [g]
    ring
  have hdg0 : deriv g a = 0 := by
    have hy1at : DifferentiableAt ℝ y1 a :=
      (hy1.differentiable (by norm_num)).differentiableAt
    have hy2at : DifferentiableAt ℝ y2 a :=
      (hy2.differentiable (by norm_num)).differentiableAt
    have hdg : deriv g a = y2 a * deriv y1 a - y1 a * deriv y2 a := by
      dsimp [g]
      have h1 : DifferentiableAt ℝ (fun t => y2 a * y1 t) a := by fun_prop
      have h2 : DifferentiableAt ℝ (fun t => y1 a * y2 t) a := by fun_prop
      calc
        deriv (fun t => y2 a * y1 t - y1 a * y2 t) a =
            deriv (fun t => y2 a * y1 t) a - deriv (fun t => y1 a * y2 t) a := by
          simpa only using deriv_sub h1 h2
        _ = y2 a * deriv y1 a - y1 a * deriv y2 a := by
          rw [deriv_const_mul (y2 a) hy1at, deriv_const_mul (y1 a) hy2at]
    rw [hdg]
    nlinarith [hW0]
  have hgzero : ∀ x : ℝ, g x = 0 :=
    putnam_1975_a5_second_order_zero_of_initial f g hfcont hgdiff hgsol hg0 hdg0
  have hdep : ∀ x : ℝ, y2 a * y1 x + (-y1 a) * y2 x = 0 := by
    intro x
    have := hgzero x
    dsimp [g] at this
    nlinarith
  have hcoeff := hylinindep (y2 a) (-y1 a) hdep
  exact (ne_of_gt hypos.2) hcoeff.1

private lemma putnam_1975_a5_c_choice {w : ℝ} (hw : w ≠ 0) :
    let c : ℝ := Real.sqrt (2 / |w|)
    c > 0 ∧ c^4 * w^2 = 4 := by
  intro c
  have habs_pos : 0 < |w| := abs_pos.mpr hw
  have harg_pos : 0 < 2 / |w| := div_pos (by norm_num) habs_pos
  have hcpos : 0 < c := by
    simpa [c] using Real.sqrt_pos_of_pos harg_pos
  have hcsq : c^2 = 2 / |w| := by
    simpa [c] using Real.sq_sqrt (le_of_lt harg_pos)
  have hcsq_mul : c^2 * |w| = 2 := by
    field_simp [ne_of_gt habs_pos] at hcsq ⊢
    linarith
  have hcsq_mul_sq : (c^2 * |w|)^2 = 2^2 := by rw [hcsq_mul]
  have habssq : |w|^2 = w^2 := sq_abs w
  constructor
  · exact hcpos
  · ring_nf at hcsq_mul_sq
    rw [habssq] at hcsq_mul_sq
    exact hcsq_mul_sq

private lemma putnam_1975_a5_scaled_identity (c S F s2 w : ℝ) (hcpos : 0 < c)
    (hSpos : 0 < S) (hc4 : c^4 * w^2 = 4)
    (hsd : s2 = F * S - w^2 / (4 * S^3)) :
    c * s2 + 1 / (c * S)^3 = F * (c * S) := by
  have hc_ne : c ≠ 0 := ne_of_gt hcpos
  have hS_ne : S ≠ 0 := ne_of_gt hSpos
  field_simp [hc_ne, hS_ne] at hsd ⊢
  ring_nf at hsd hc4 ⊢
  linear_combination (c^4 / 4) * hsd - (1 / 4) * hc4

-- Note: Only the part showing a constant exists
/--
On some interval $I$ of the real line, let $y_1(x), y_2(x)$ be linearly independent solutions of the differential equation \[y'' = f(x)y\], where $f(x)$ is a continuous real-valued function. Suppose that $y_1(x) > 0$ and $y_2(x) > 0$ on $I$. Show that there exists a positive constant $c$ such that, on $I$, the function \[z(x) = c \sqrt{y_1(x)y_2(x)}\] satisfies the equation \[z'' + 1/z^3 = f(x)z.\]
-/
theorem putnam_1975_a5
(I : Interval ℝ)
(f y1 y2 : ℝ → ℝ)
(hfcont : Continuous f)
(hycdiff : ContDiff ℝ 2 y1 ∧ ContDiff ℝ 2 y2)
(hy1sol : ∀ x : ℝ, iteratedDeriv 2 y1 x = (f x) * (y1 x))
(hy2sol : ∀ x : ℝ, iteratedDeriv 2 y2 x = (f x) * (y2 x))
(hylinindep : ∀ c1 c2 : ℝ, (∀ x : ℝ, c1 * y1 x + c2 * y2 x = 0) → (c1 = 0 ∧ c2 = 0))
(hyI : ∀ x ∈ I, y1 x > 0 ∧ y2 x > 0)
: ∃ c : ℝ, c > 0 ∧ (let z : ℝ → ℝ := fun x => c * Real.sqrt ((y1 x) * (y2 x)); ∀ x ∈ I, iteratedDeriv 2 z x + 1/(z x)^3 = (f x) * (z x)) :=
by
  by_cases hIne : ∃ a : ℝ, a ∈ I
  · rcases hIne with ⟨a, haI⟩
    let w : ℝ := y1 a * deriv y2 a - deriv y1 a * y2 a
    have hwne : w ≠ 0 := by
      dsimp [w]
      exact putnam_1975_a5_wronskian_ne_at f y1 y2 hfcont hycdiff.1 hycdiff.2
        hy1sol hy2sol hylinindep (hyI a haI)
    let c : ℝ := Real.sqrt (2 / |w|)
    have hcdata : c > 0 ∧ c^4 * w^2 = 4 := by
      simpa [c] using putnam_1975_a5_c_choice hwne
    refine ⟨c, hcdata.1, ?_⟩
    dsimp
    intro x hxI
    let s : ℝ → ℝ := fun t => Real.sqrt (y1 t * y2 t)
    let u : ℝ → ℝ := fun t => y1 t * y2 t
    have hyposx : y1 x > 0 ∧ y2 x > 0 := hyI x hxI
    have hupos : 0 < u x := by
      exact mul_pos hyposx.1 hyposx.2
    have hu_ne : u x ≠ 0 := ne_of_gt hupos
    have hcu : ContDiff ℝ 2 u := hycdiff.1.mul hycdiff.2
    have hs_at : ContDiffAt ℝ 2 s x := by
      simpa [s, u] using (hcu.contDiffAt.sqrt hu_ne)
    have hs_pos : 0 < s x := by
      simpa [s, u] using Real.sqrt_pos_of_pos hupos
    have hs_second := putnam_1975_a5_sqrt_prod_second f y1 y2 hycdiff.1 hycdiff.2
      hy1sol hy2sol hyposx
    have hWconst := putnam_1975_a5_wronskian_const f y1 y2 hycdiff.1 hycdiff.2
      hy1sol hy2sol x a
    have hsd : iteratedDeriv 2 s x = f x * s x - w^2 / (4 * (s x)^3) := by
      simpa [s, w, hWconst] using hs_second
    have hz_second :
        iteratedDeriv 2 (fun t => c * s t) x = c * iteratedDeriv 2 s x := by
      exact iteratedDeriv_const_mul hs_at c
    change iteratedDeriv 2 (fun t => c * s t) x + 1 / (c * s x)^3 =
      f x * (c * s x)
    rw [hz_second]
    exact putnam_1975_a5_scaled_identity c (s x) (f x) (iteratedDeriv 2 s x) w
      hcdata.1 hs_pos hcdata.2 hsd
  · refine ⟨1, by norm_num, ?_⟩
    dsimp
    intro x hxI
    exact False.elim (hIne ⟨x, hxI⟩)
