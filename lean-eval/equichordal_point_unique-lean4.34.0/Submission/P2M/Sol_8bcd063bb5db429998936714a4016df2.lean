import Submission.P2M.Context_2119575ada9f440b8f94dc3f52ca1b53
import Submission.Definitions.Def_Geometry_Equichordal_FixedLineData
import Mathlib
                                                         
              

open Topology Filter Metric Set
open Geometry.Equichordal

private def fixedAxisImage (D : FixedLineAnalyticInput) : Set (ℂ × ℂ) :=
  (fun x : ℝ => ((x : ℂ), (0 : ℂ))) '' D.inner

private theorem fixedAxisImage_isCompact (D : FixedLineAnalyticInput) :
    IsCompact (fixedAxisImage D) := by
  exact D.inner_compact.image_of_continuousOn (by fun_prop)

private theorem fixedAxisImage_subset_tube (D : FixedLineAnalyticInput) :
    fixedAxisImage D ⊆ D.tube := by
  rintro _ ⟨x, hx, rfl⟩
  exact D.axis_outer_subset_tube
    ⟨rfl, interior_subset (D.inner_subset_outer hx), Complex.ofReal_im x⟩

private theorem ofReal_tendsto_nhdsNE (x : ℝ) :
    Tendsto Complex.ofReal (nhdsWithin x {x}ᶜ)
      (nhdsWithin (x : ℂ) {(x : ℂ)}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    simpa only [mem_compl_iff, mem_singleton_iff] using
      Complex.ofReal_injective.ne hy

private theorem fixedAxis_eventually (D : FixedLineAnalyticInput)
    {x : ℝ} (hx : x ∈ D.inner) :
    ∀ᶠ w in nhds (x : ℂ), D.T (w, 0) = (w, 0) := by
  have hxOuter : x ∈ D.outer :=
    interior_subset (D.inner_subset_outer hx)
  have hxTube : ((x : ℂ), (0 : ℂ)) ∈ D.tube :=
    D.axis_outer_subset_tube ⟨rfl, hxOuter, Complex.ofReal_im x⟩
  have hT : AnalyticAt ℂ (fun w : ℂ => D.T (w, 0)) (x : ℂ) := by
    have hline : AnalyticAt ℂ (fun w : ℂ => (w, (0 : ℂ))) (x : ℂ) := by
      fun_prop
    simpa only [Function.comp_def] using
      (AnalyticAt.comp (g := D.T)
        (f := fun w : ℂ => (w, (0 : ℂ))) (x := (x : ℂ))
        (D.analytic_T _ hxTube) hline)
  have hid : AnalyticAt ℂ (fun w : ℂ => (w, (0 : ℂ))) (x : ℂ) := by
    fun_prop
  rw [← hT.frequently_eq_iff_eventually_eq hid]
  apply (ofReal_tendsto_nhdsNE x).frequently
  have hOuter : ∀ᶠ y in nhdsWithin x {x}ᶜ, y ∈ D.outer :=
    mem_nhdsWithin_of_mem_nhds (D.outer_open.mem_nhds hxOuter)
  exact hOuter.frequently.mono fun y hy => D.fixes_axis y hy

private def fixedComplexAxisSet (D : FixedLineAnalyticInput) : Set ℂ :=
  {w | D.T (w, 0) = (w, 0)}

private theorem fixedAxisImage_subset_fixedInterior (D : FixedLineAnalyticInput) :
    fixedAxisImage D ⊆
      (fun z : (ℂ × ℂ) => z.1) ⁻¹' interior (fixedComplexAxisSet D) := by
  rintro _ ⟨x, hx, rfl⟩
  change (x : ℂ) ∈ interior (fixedComplexAxisSet D)
  rw [mem_interior_iff_mem_nhds]
  exact fixedAxis_eventually D hx

private theorem fixedAxisImage_reflect (D : FixedLineAnalyticInput)
    (z : (ℂ × ℂ)) :
    z ∈ fixedAxisImage D ↔ (z.1, -z.2) ∈ fixedAxisImage D := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    apply Prod.ext
    · show (x : ℂ) = z.1
      simpa only [Prod.fst] using
        congrArg (fun p : (ℂ × ℂ) => p.1) h
    · have hs := congrArg Prod.snd h
      simpa using congrArg Neg.neg hs

private theorem affine_reflect_dist (z a : (ℂ × ℂ)) :
    dist (z.1, -z.2) (a.1, -a.2) = dist z a := by
  simp [Prod.dist_eq]

private theorem fixedAxisImage_reflect_thickening (D : FixedLineAnalyticInput)
    (r : ℝ) (z : (ℂ × ℂ)) :
    z ∈ Metric.thickening r (fixedAxisImage D) ↔
      (z.1, -z.2) ∈ Metric.thickening r (fixedAxisImage D) := by
  simp only [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨a, ha, hza⟩
    refine ⟨(a.1, -a.2), (fixedAxisImage_reflect D a).mp ha, ?_⟩
    simpa only [affine_reflect_dist] using hza
  · rintro ⟨a, ha, hza⟩
    refine ⟨(a.1, -a.2), (fixedAxisImage_reflect D a).mp ha, ?_⟩
    simp only [Prod.dist_eq, max_lt_iff] at hza ⊢
    exact ⟨hza.1, by
      calc
        dist z.2 (-a.2) = dist (-z.2) (-(-a.2)) :=
          (dist_neg_neg z.2 (-a.2)).symm
        _ = dist (-z.2) a.2 := by rw [neg_neg]
        _ < r := hza.2⟩

private def verticalLine (a v : (ℂ × ℂ)) (t : ℝ) : (ℂ × ℂ) :=
  a + (t : ℂ) • v

private theorem verticalLine_fderiv (a v : (ℂ × ℂ)) (t : ℝ) :
    fderiv ℝ (verticalLine a v) t =
      Complex.ofRealCLM.smulRight v := by
  unfold verticalLine
  simpa only [Complex.ofRealCLM_apply] using
    ((Complex.ofRealCLM.hasFDerivAt.smul_const v).const_add a).fderiv

private theorem verticalLine_iterated_two (a v : (ℂ × ℂ)) (t : ℝ) :
    iteratedFDeriv ℝ 2 (verticalLine a v) t = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  have hfun : (fun y => fderiv ℝ (verticalLine a v) y) =
      fun _ => Complex.ofRealCLM.smulRight v := by
    funext y
    exact verticalLine_fderiv a v y
  rw [hfun]
  rw [iteratedFDeriv_const_of_ne (by norm_num)
    (Complex.ofRealCLM.smulRight v)]
  exact (continuousMultilinearCurryRightEquiv' ℝ 1 ℝ (ℂ × ℂ)).symm.map_zero

private theorem verticalLine_iterated_three (a v : (ℂ × ℂ)) (t : ℝ) :
    iteratedFDeriv ℝ 3 (verticalLine a v) t = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_left]
  have hfun : iteratedFDeriv ℝ 2 (verticalLine a v) = 0 := by
    funext y
    exact verticalLine_iterated_two a v y
  rw [hfun]
  simp only [Function.comp_apply, fderiv_zero]
  change (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin 3 => ℝ) (ℂ × ℂ)).symm 0 = 0
  exact (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin 3 => ℝ) (ℂ × ℂ)).symm.map_zero

private theorem verticalLine_iterated_bound (a v : (ℂ × ℂ))
    (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (verticalLine a v) t‖ ≤ ‖v‖ ^ n := by
  interval_cases n
  · simp only [norm_iteratedFDeriv_one, verticalLine_fderiv]
    rw [pow_one]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
    intro s
    simp only [ContinuousLinearMap.smulRight_apply,
      Complex.ofRealCLM_apply, norm_smul, Complex.norm_real]
    rw [mul_comm]
  · rw [verticalLine_iterated_two]
    simp
  · rw [verticalLine_iterated_three]
    simp

private theorem iteratedDeriv_one_eq_zero_of_eventually_even
    {f : ℝ → ℂ} (h : (fun t => f (-t)) =ᶠ[nhds (0 : ℝ)] f) :
    iteratedDeriv 1 f 0 = 0 := by
  have hd := Filter.EventuallyEq.iteratedDeriv_eq 1 h
  rw [iteratedDeriv_comp_neg] at hd
  simpa only [neg_zero, pow_one, neg_one_smul,
    CharZero.neg_eq_self_iff] using hd

private theorem iteratedDeriv_two_eq_zero_of_eventually_odd
    {f : ℝ → ℂ} (h : (fun t => f (-t)) =ᶠ[nhds (0 : ℝ)]
      fun t => -f t) :
    iteratedDeriv 2 f 0 = 0 := by
  have hd := Filter.EventuallyEq.iteratedDeriv_eq 2 h
  rw [iteratedDeriv_comp_neg] at hd
  norm_num [iteratedDeriv_fun_neg] at hd
  exact CharZero.eq_neg_self_iff.mp hd

private theorem verticalLine_axis_mem_cthickening
    (D : FixedLineAnalyticInput) {r : ℝ} {z : (ℂ × ℂ)}
    (hz : z ∈ Metric.thickening r (fixedAxisImage D))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    verticalLine (z.1, 0) (0, z.2) t ∈
      Metric.cthickening r (fixedAxisImage D) := by
  rw [Metric.mem_thickening_iff] at hz
  rcases hz with ⟨a, ha, hza⟩
  apply Metric.thickening_subset_cthickening r (fixedAxisImage D)
  rw [Metric.mem_thickening_iff]
  refine ⟨a, ha, ?_⟩
  have ha₂ : a.2 = 0 := by
    rcases ha with ⟨x, hx, hxa⟩
    simpa only [Prod.mk.injEq] using congrArg Prod.snd hxa.symm
  simp only [Prod.dist_eq, max_lt_iff] at hza ⊢
  constructor
  · rw [show (verticalLine (z.1, 0) (0, z.2) t).1 = z.1 by
        simp [verticalLine]]
    exact hza.1
  · rw [ha₂, dist_zero_right, show
        (verticalLine (z.1, 0) (0, z.2) t).2 = (t : ℂ) * z.2 by
          simp [verticalLine]]
    rw [norm_mul, Complex.norm_real]
    calc
      ‖t‖ * ‖z.2‖ ≤ 1 * ‖z.2‖ := by
        gcongr
        rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2
      _ = ‖z.2‖ := one_mul _
      _ = dist z.2 a.2 := by rw [ha₂, dist_zero_right]
      _ < r := hza.2

private theorem verticalComposition_iteratedDerivWithin_bound
    (D : FixedLineAnalyticInput) {K : Set (ℂ × ℂ)} {C : ℝ}
    (hKsub : K ⊆ D.tube)
    (hC : ∀ i, i ≤ 3 → ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ i D.T D.tube z‖ ≤ C)
    {a v : (ℂ × ℂ)}
    (hlineK : MapsTo (verticalLine a v) (Set.Icc (0 : ℝ) 1) K)
    (n : ℕ) (hn : n ≤ 3) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin n (D.T ∘ verticalLine a v)
      (Set.Icc (0 : ℝ) 1) t‖ ≤ n.factorial * C * ‖v‖ ^ n := by
  have hlineCD : ContDiff ℝ 3 (verticalLine a v) := by
    change ContDiff ℝ 3 (fun t : ℝ => a + (t : ℂ) • v)
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.smul_const v)
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact norm_iteratedFDerivWithin_comp_le
    (D.analytic_T.contDiffOn_of_completeSpace.restrict_scalars ℝ)
    hlineCD.contDiffOn (by exact_mod_cast hn)
    D.tube_open.uniqueDiffOn (uniqueDiffOn_Icc (by norm_num))
    (fun x hx => hKsub (hlineK hx)) ht
    (fun i hi => hC i (hi.trans hn) _ (hlineK ht))
    (fun i hi₁ hin => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv
        (uniqueDiffOn_Icc (by norm_num))
        (hlineCD.contDiffAt.of_le (by exact_mod_cast (hin.trans hn))) ht]
      exact verticalLine_iterated_bound a v i hi₁ (hin.trans hn) t)

theorem _root_.P2M_Sol_8bcd063bb5db429998936714a4016df2.solution
    (D : FixedLineAnalyticInput) :
    ∃ H : FixedLineHornData,
      H.T = D.T ∧ H.inner = D.inner ∧ H.q = D.q ∧
        H.tube ⊆ D.tube := by
  have haxisCompact := fixedAxisImage_isCompact D
  have haxisTube := fixedAxisImage_subset_tube D
  have haxisFixed := fixedAxisImage_subset_fixedInterior D
  have hfixOpen : IsOpen
      ((fun z : (ℂ × ℂ) => z.1) ⁻¹' interior (fixedComplexAxisSet D)) :=
    isOpen_interior.preimage (by fun_prop)
  have haxisGood : fixedAxisImage D ⊆
      D.tube ∩ (fun z : (ℂ × ℂ) => z.1) ⁻¹'
        interior (fixedComplexAxisSet D) :=
    fun z hz => ⟨haxisTube hz, haxisFixed hz⟩
  obtain ⟨rTube, hrTube, hTube⟩ :=
    haxisCompact.exists_cthickening_subset_open
      (D.tube_open.inter hfixOpen) haxisGood
  obtain ⟨rOuter, hrOuter, hOuter⟩ :=
    D.inner_compact.exists_cthickening_subset_open D.outer_open
      (fun _ hx => interior_subset (D.inner_subset_outer hx))
  let r : ℝ := min rTube rOuter / 2
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr_le_tube : r ≤ rTube := by
    calc
      r ≤ min rTube rOuter := by
        dsimp [r]
        exact half_le_self (le_of_lt (lt_min hrTube hrOuter))
      _ ≤ rTube := min_le_left _ _
  have hr_le_outer : r ≤ rOuter := by
    calc
      r ≤ min rTube rOuter := by
        dsimp [r]
        exact half_le_self (le_of_lt (lt_min hrTube hrOuter))
      _ ≤ rOuter := min_le_right _ _
  let outer : Set ℝ := Metric.thickening r D.inner
  let tube : Set (ℂ × ℂ) := Metric.thickening r (fixedAxisImage D)
  have hOuterSub : outer ⊆ D.outer := by
    intro x hx
    exact hOuter (Metric.thickening_subset_cthickening _ _
      (Metric.thickening_mono hr_le_outer D.inner hx))
  have hTubeSub : tube ⊆ D.tube := by
    intro z hz
    exact (hTube (Metric.thickening_subset_cthickening _ _
      (Metric.thickening_mono hr_le_tube (fixedAxisImage D) hz))).1
  have hTubeAxisFixed : ∀ z ∈ tube, D.T (z.1, 0) = (z.1, 0) := by
    intro z hz
    have hzfix : z.1 ∈ interior (fixedComplexAxisSet D) :=
      (hTube (Metric.thickening_subset_cthickening _ _
        (Metric.thickening_mono hr_le_tube (fixedAxisImage D) hz))).2
    change z.1 ∈ fixedComplexAxisSet D
    exact (@interior_subset ℂ _ (fixedComplexAxisSet D)) hzfix
  let compactTube : Set (ℂ × ℂ) :=
    Metric.cthickening r (fixedAxisImage D)
  have hCompactTube : IsCompact compactTube := by
    exact haxisCompact.cthickening
  have hCompactTubeSub : compactTube ⊆ D.tube := by
    intro z hz
    exact (hTube (Metric.cthickening_mono hr_le_tube
      (fixedAxisImage D) hz)).1
  have hContDiffComplex : ContDiffOn ℂ 3 D.T D.tube :=
    D.analytic_T.contDiffOn_of_completeSpace
  have hContDiff : ContDiffOn ℝ 3 D.T D.tube :=
    hContDiffComplex.restrict_scalars ℝ
  have hDerivContinuous (i : ℕ) (hi : i ≤ 3) :
      ContinuousOn (iteratedFDerivWithin ℝ i D.T D.tube) compactTube := by
    exact (hContDiff.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hi) D.tube_open.uniqueDiffOn).mono hCompactTubeSub
  obtain ⟨C₀, hC₀⟩ := hCompactTube.exists_bound_of_continuousOn
    (hDerivContinuous 0 (by norm_num))
  obtain ⟨C₁, hC₁⟩ := hCompactTube.exists_bound_of_continuousOn
    (hDerivContinuous 1 (by norm_num))
  obtain ⟨C₂, hC₂⟩ := hCompactTube.exists_bound_of_continuousOn
    (hDerivContinuous 2 (by norm_num))
  obtain ⟨C₃, hC₃⟩ := hCompactTube.exists_bound_of_continuousOn
    (hDerivContinuous 3 (by norm_num))
  let C : ℝ := max 0 (max C₀ (max C₁ (max C₂ C₃)))
  have hCnonneg : 0 ≤ C := le_max_left _ _
  have hCbound (i : ℕ) (hi : i ≤ 3) (z : (ℂ × ℂ))
      (hz : z ∈ compactTube) :
      ‖iteratedFDerivWithin ℝ i D.T D.tube z‖ ≤ C := by
    interval_cases i
    · exact (hC₀ z hz).trans (le_trans (le_max_left _ _)
        (le_max_right _ _))
    · exact (hC₁ z hz).trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact (hC₂ z hz).trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))))
    · exact (hC₃ z hz).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))))
  have hAxisOuter : {z : (ℂ × ℂ) | z.2 = 0 ∧ z.1.re ∈ outer ∧
      z.1.im = 0} ⊆ tube := by
    rintro ⟨z₁, z₂⟩ ⟨hz₂, hz₁, hzIm⟩
    change z₂ = 0 at hz₂
    subst z₂
    have hzRe : z₁ = (z₁.re : ℂ) := Complex.ext rfl hzIm
    rw [hzRe]
    rw [Metric.mem_thickening_iff] at hz₁ ⊢
    rcases hz₁ with ⟨x, hx, hdist⟩
    refine ⟨((x : ℂ), (0 : ℂ)), ⟨x, hx, rfl⟩, ?_⟩
    simpa [Prod.dist_eq, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
      using hdist
  have hInnerOuter : D.inner ⊆ interior outer := by
    intro x hx
    rw [Metric.isOpen_thickening.interior_eq]
    exact Metric.self_subset_thickening hr D.inner hx
  have hq' : ∃ q' : ℝ, D.q < q' ∧ q' < 1 :=
    exists_between D.q_bounds.2
  obtain ⟨q', hqq', hq'1⟩ := hq'
  refine ⟨{
    outer := outer
    outer_open := Metric.isOpen_thickening
    inner := D.inner
    inner_compact := D.inner_compact
    inner_nonempty := D.inner_nonempty
    inner_subset_outer := hInnerOuter
    T := D.T
    tube := tube
    tube_open := Metric.isOpen_thickening
    axis_outer_subset_tube := hAxisOuter
    reflected_maps_tube := ?_
    analytic_T := D.analytic_T.mono hTubeSub
    fixes_axis := fun x hx => D.fixes_axis x (hOuterSub hx)
    reflection := fun z hz => D.reflection z (hTubeSub hz)
    q := D.q
    q' := q'
    Cx := 10 * C
    Cy := 10 * C
    remainder_constants_nonnegative := by
      constructor <;> positivity
    q_bounds := ⟨D.q_bounds.1, hqq', hq'1⟩
    normal_bound := fun x hx => D.normal_bound x (hOuterSub hx)
    value_remainder_bound := ?_
    derivative_remainder_bound := ?_ }, rfl, rfl, rfl, hTubeSub⟩
  · intro z hz
    exact (fixedAxisImage_reflect_thickening D r z).mp hz
  · intro z hz
    let a : (ℂ × ℂ) := (z.1, 0)
    let v : (ℂ × ℂ) := (0, z.2)
    let line : ℝ → (ℂ × ℂ) := verticalLine a v
    let γ : ℝ → (ℂ × ℂ) := D.T ∘ line
    let π₁ : (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
    let π₂ : (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ
    let f₁ : ℝ → ℂ := π₁ ∘ γ
    let f₂ : ℝ → ℂ := π₂ ∘ γ
    have hlineCD : ContDiff ℝ 3 line := by
      dsimp only [line]
      change ContDiff ℝ 3 (fun t : ℝ => a + (t : ℂ) • v)
      exact contDiff_const.add (Complex.ofRealCLM.contDiff.smul_const v)
    have hlineK : MapsTo line (Set.Icc (0 : ℝ) 1) compactTube := by
      intro t ht
      exact verticalLine_axis_mem_cthickening D hz ht
    have hlineTube : MapsTo line (Set.Icc (0 : ℝ) 1) D.tube :=
      fun t ht => hCompactTubeSub (hlineK ht)
    have hγCD : ContDiffOn ℝ 3 γ (Set.Icc (0 : ℝ) 1) := by
      exact hContDiff.comp hlineCD.contDiffOn hlineTube
    have hγBound (n : ℕ) (hn : n ≤ 3) (t : ℝ)
        (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖iteratedDerivWithin n γ (Set.Icc (0 : ℝ) 1) t‖ ≤
          n.factorial * C * ‖v‖ ^ n := by
      exact verticalComposition_iteratedDerivWithin_bound D
        hCompactTubeSub hCbound hlineK n hn t ht
    have hπBound (π : (ℂ × ℂ) →L[ℝ] ℂ) (hπ : ‖π‖ ≤ 1)
        (n : ℕ) (hn : n ≤ 3) (t : ℝ)
        (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖iteratedDerivWithin n (π ∘ γ) (Set.Icc (0 : ℝ) 1) t‖ ≤
          n.factorial * C * ‖v‖ ^ n := by
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      calc
        ‖iteratedFDerivWithin ℝ n (π ∘ γ)
            (Set.Icc (0 : ℝ) 1) t‖ ≤
            ‖π‖ * ‖iteratedFDerivWithin ℝ n γ
              (Set.Icc (0 : ℝ) 1) t‖ :=
          π.norm_iteratedFDerivWithin_comp_left
            (hγCD t ht) (uniqueDiffOn_Icc (by norm_num)) ht
            (by exact_mod_cast hn)
        _ ≤ 1 * (n.factorial * C * ‖v‖ ^ n) := by
          gcongr
          simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
            using hγBound n hn t ht
        _ = n.factorial * C * ‖v‖ ^ n := one_mul _
    have haTube : a ∈ D.tube := by
      have hzero := hlineTube (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      simpa [line, a, v, verticalLine] using hzero
    have hlinezero : line 0 = a := by
      simp [line, verticalLine]
    have hγAt : ContDiffAt ℝ 3 γ 0 := by
      exact (hContDiff.contDiffAt (D.tube_open.mem_nhds
        (hlinezero.symm ▸ haTube))).comp
        0 hlineCD.contDiffAt
    have hlineEvent : ∀ᶠ t in nhds (0 : ℝ), line t ∈ D.tube :=
      hlineCD.continuous.continuousAt.eventually
        (D.tube_open.mem_nhds (hlinezero.symm ▸ haTube))
    have hf₁Even : (fun t => f₁ (-t)) =ᶠ[nhds (0 : ℝ)] f₁ := by
      filter_upwards [hlineEvent] with t ht
      have href := D.reflection (line t) ht
      simpa [f₁, π₁, γ, line, a, v, verticalLine] using
        congrArg Prod.fst href
    have hf₂Odd : (fun t => f₂ (-t)) =ᶠ[nhds (0 : ℝ)]
        fun t => -f₂ t := by
      filter_upwards [hlineEvent] with t ht
      have href := D.reflection (line t) ht
      simpa [f₂, π₂, γ, line, a, v, verticalLine] using
        congrArg Prod.snd href
    have hf₁At : ContDiffAt ℝ 3 f₁ 0 := by
      exact hγAt.continuousLinearMap_comp π₁
    have hf₂At : ContDiffAt ℝ 3 f₂ 0 := by
      exact hγAt.continuousLinearMap_comp π₂
    have hf₁d₁ : iteratedDerivWithin 1 f₁ (Set.Icc (0 : ℝ) 1) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num)) (hf₁At.of_le (by norm_num))
        (by norm_num)]
      exact iteratedDeriv_one_eq_zero_of_eventually_even hf₁Even
    have hf₂d₂ : iteratedDerivWithin 2 f₂ (Set.Icc (0 : ℝ) 1) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num)) (hf₂At.of_le (by norm_num))
        (by norm_num)]
      exact iteratedDeriv_two_eq_zero_of_eventually_odd hf₂Odd
    have hDTdiff : DifferentiableAt ℂ D.T a :=
      (D.analytic_T a haTube).differentiableAt
    have hlineF : HasFDerivAt line
        (Complex.ofRealCLM.smulRight v) 0 := by
      dsimp only [line, verticalLine]
      exact (Complex.ofRealCLM.hasFDerivAt.smul_const v).const_add a
    have hDTrealF : HasFDerivAt D.T
        ((fderiv ℂ D.T a).restrictScalars ℝ) a :=
      hDTdiff.hasFDerivAt.restrictScalars ℝ
    have hγF : HasFDerivAt γ
        (((fderiv ℂ D.T a).restrictScalars ℝ).comp
          (Complex.ofRealCLM.smulRight v)) 0 := by
      have hDTlineF : HasFDerivAt D.T
          ((fderiv ℂ D.T a).restrictScalars ℝ) (line 0) := by
        rwa [hlinezero]
      simpa [γ] using hDTlineF.comp (f := line) 0 hlineF
    have hf₂F : HasFDerivAt f₂
        (π₂.comp (((fderiv ℂ D.T a).restrictScalars ℝ).comp
          (Complex.ofRealCLM.smulRight v))) 0 := by
      exact π₂.hasFDerivAt.comp (f := γ) 0 hγF
    have hf₂d₁Full : iteratedDeriv 1 f₂ 0 =
        (fderiv ℂ D.T a v).2 := by
      rw [iteratedDeriv_one, hf₂F.hasDerivAt.deriv]
      simp [π₂, ContinuousLinearMap.comp_apply]
    have hf₂d₁ : iteratedDerivWithin 1 f₂
        (Set.Icc (0 : ℝ) 1) 0 = (fderiv ℂ D.T a v).2 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by norm_num)) (hf₂At.of_le (by norm_num))
        (by norm_num)]
      exact hf₂d₁Full
    have hγzero : γ 0 = a := by
      simpa [γ, line, verticalLine, a, v] using hTubeAxisFixed z hz
    have hγone : γ 1 = D.T z := by
      simp [γ, line, verticalLine, a, v]
    have htaylor₁ := taylor_mean_remainder_bound
      (f := f₁) (a := 0) (b := 1) (x := 1) (n := 1)
      (by norm_num) ((hγCD.continuousLinearMap_comp π₁).of_le (by norm_num))
      (by norm_num) (fun y hy => hπBound π₁
        (by
          change ‖ContinuousLinearMap.fst ℝ ℂ ℂ‖ ≤ 1
          exact ContinuousLinearMap.norm_fst_le ℝ ℂ ℂ)
        2 (by norm_num) y hy)
    have hf₁zero : f₁ 0 = z.1 := by
      simp [f₁, π₁, hγzero, a]
    have htaylorEval₁ :
        taylorWithinEval f₁ 1 (Set.Icc (0 : ℝ) 1) 0 1 = z.1 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval,
        hf₁d₁, hf₁zero]
      norm_num
    rw [htaylorEval₁] at htaylor₁
    constructor
    · calc
        ‖(D.T z).1 - z.1‖ = ‖f₁ 1 - z.1‖ := by
          rw [← hγone]
          rfl
        _ ≤ 2 * C * ‖z.2‖ ^ 2 := by
          simpa [f₁, π₁, v, Prod.norm_def] using htaylor₁
        _ ≤ (10 * C) * ‖z.2‖ ^ 2 := by
          gcongr
          nlinarith
    · have htaylor₂ := taylor_mean_remainder_bound
        (f := f₂) (a := 0) (b := 1) (x := 1) (n := 2)
        (by norm_num) ((hγCD.continuousLinearMap_comp π₂).of_le (by norm_num))
        (by norm_num) (fun y hy => hπBound π₂
          (by
            change ‖ContinuousLinearMap.snd ℝ ℂ ℂ‖ ≤ 1
            exact ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ)
          3 (by norm_num) y hy)
      have hf₂zero : f₂ 0 = 0 := by
        simp [f₂, π₂, hγzero, a]
      have htaylorEval₂ :
          taylorWithinEval f₂ 2 (Set.Icc (0 : ℝ) 1) 0 1 =
            (fderiv ℂ D.T a v).2 := by
        norm_num [taylorWithinEval_succ, hf₂zero, hf₂d₁, hf₂d₂]
      rw [htaylorEval₂] at htaylor₂
      calc
        ‖(D.T z).2 - (fderiv ℂ D.T (z.1, (0 : ℂ))
            ((0 : ℂ), z.2)).2‖ =
            ‖f₂ 1 - (fderiv ℂ D.T a v).2‖ := by
          rw [← hγone]
          rfl
        _ ≤ 3 * C * ‖z.2‖ ^ 3 := by
          exact htaylor₂.trans_eq (by
            simp [v, Prod.norm_def]
            ring)
        _ ≤ (10 * C) * ‖z.2‖ ^ 3 := by
          gcongr
          nlinarith
  · intro z hz
    let a : (ℂ × ℂ) := (z.1, 0)
    let v : (ℂ × ℂ) := (0, z.2)
    let line : ℝ → (ℂ × ℂ) := verticalLine a v
    let G : (ℂ × ℂ) → ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) :=
      fderivWithin ℝ D.T D.tube
    let δ : ℝ → ((ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) := G ∘ line
    have hlineCD : ContDiff ℝ 3 line := by
      dsimp only [line]
      change ContDiff ℝ 3 (fun t : ℝ => a + (t : ℂ) • v)
      exact contDiff_const.add (Complex.ofRealCLM.contDiff.smul_const v)
    have hlineK : MapsTo line (Set.Icc (0 : ℝ) 1) compactTube := by
      intro t ht
      exact verticalLine_axis_mem_cthickening D hz ht
    have hlineTube : MapsTo line (Set.Icc (0 : ℝ) 1) D.tube :=
      fun t ht => hCompactTubeSub (hlineK ht)
    have hGCD : ContDiffOn ℝ 1 G D.tube := by
      exact hContDiff.fderivWithin D.tube_open.uniqueDiffOn (by norm_num)
    have hδCD : ContDiffOn ℝ 1 δ (Set.Icc (0 : ℝ) 1) := by
      exact hGCD.comp (hlineCD.of_le (by norm_num)).contDiffOn hlineTube
    have hδDerivBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖fderivWithin ℝ δ (Set.Icc (0 : ℝ) 1) t‖ ≤ C * ‖v‖ := by
      have hb : ‖iteratedFDerivWithin ℝ 1 δ
          (Set.Icc (0 : ℝ) 1) t‖ ≤ Nat.factorial 1 * C * ‖v‖ ^ 1 := by
        exact norm_iteratedFDerivWithin_comp_le hGCD
          (hlineCD.of_le (by norm_num)).contDiffOn (by norm_num)
          D.tube_open.uniqueDiffOn (uniqueDiffOn_Icc (by norm_num))
          hlineTube ht
          (fun i hi => by
            dsimp only [G]
            rw [norm_iteratedFDerivWithin_fderivWithin
              D.tube_open.uniqueDiffOn (hlineTube ht)]
            exact hCbound (i + 1) (by omega) _ (hlineK ht))
          (fun i hi₁ hi => by
            rw [iteratedFDerivWithin_eq_iteratedFDeriv
              (uniqueDiffOn_Icc (by norm_num))
              (hlineCD.contDiffAt.of_le (by exact_mod_cast hi.trans (by norm_num))) ht]
            dsimp only [line]
            exact verticalLine_iterated_bound a v i hi₁
              (hi.trans (by norm_num)) t)
      rw [← norm_iteratedFDerivWithin_one δ
        ((uniqueDiffOn_Icc (by norm_num)) t ht)]
      simpa using hb
    have hmean := taylor_mean_remainder_bound
      (f := δ) (a := 0) (b := 1) (x := 1) (n := 0)
      (by norm_num) hδCD (by norm_num) (fun t ht => by
        rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
          norm_iteratedFDerivWithin_one δ
            ((uniqueDiffOn_Icc (by norm_num)) t ht)]
        exact hδDerivBound t ht)
    simp only [taylor_within_zero_eval] at hmean
    have haTube : a ∈ D.tube := by
      have hzero := hlineTube (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      simpa [line, a, v, verticalLine] using hzero
    have hδzero : δ 0 = fderiv ℝ D.T a := by
      simp [δ, G, line, verticalLine, a, v,
        fderivWithin_of_isOpen D.tube_open haTube]
    have hδone : δ 1 = fderiv ℝ D.T z := by
      simp [δ, G, line, verticalLine, a, v,
        fderivWithin_of_isOpen D.tube_open (hTubeSub hz)]
    rw [hδone, hδzero] at hmean
    have hreal :
        ‖fderiv ℝ D.T z - fderiv ℝ D.T a‖ ≤ C * ‖z.2‖ := by
      simpa [v, Prod.norm_def] using hmean
    have hzDiff : DifferentiableAt ℂ D.T z :=
      (D.analytic_T z (hTubeSub hz)).differentiableAt
    have haDiff : DifferentiableAt ℂ D.T a :=
      (D.analytic_T a haTube).differentiableAt
    have hcomplex :
        ‖fderiv ℂ D.T z - fderiv ℂ D.T a‖ ≤ C * ‖z.2‖ := by
      calc
        ‖fderiv ℂ D.T z - fderiv ℂ D.T a‖ =
            ‖(fderiv ℂ D.T z - fderiv ℂ D.T a).restrictScalars ℝ‖ :=
          (ContinuousLinearMap.norm_restrictScalars _).symm
        _ = ‖fderiv ℝ D.T z - fderiv ℝ D.T a‖ := by
          rw [ContinuousLinearMap.restrictScalars_sub,
            ← hzDiff.fderiv_restrictScalars ( 𝕜 := ℝ),
            ← haDiff.fderiv_restrictScalars ( 𝕜 := ℝ)]
        _ ≤ C * ‖z.2‖ := hreal
    change ‖fderiv ℂ D.T z - fderiv ℂ D.T a‖ ≤
      (10 * C + 10 * C) * ‖z.2‖
    exact hcomplex.trans (by
      gcongr
      nlinarith)


