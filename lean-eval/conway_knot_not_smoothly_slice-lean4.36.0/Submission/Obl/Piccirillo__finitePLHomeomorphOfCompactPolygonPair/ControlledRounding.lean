import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RoundedSecants

open LeanEval.KnotTheory Function Set Metric Filter MeasureTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology ContDiff Convolution

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

private theorem uniformContinuous_periodic {f : ℝ → R3} (hf : Continuous f)
    (hp : Periodic f period) : UniformContinuous f := by
  let : Fact (0 < period) := ⟨period_pos⟩
  have hc : Continuous hp.lift := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hf
  have hm : UniformContinuous (fun s : ℝ => (s : AddCircle period)) :=
    uniformContinuous_of_continuousAt_zero (QuotientAddGroup.mk' (AddSubgroup.zmultiples period))
      QuotientAddGroup.continuous_mk.continuousAt
  exact (CompactSpace.uniformContinuous_of_continuous hc).comp hm

/-- The rounding error tends to zero uniformly on the entire periodic curve. -/
theorem uniformly_close_rounding {f : ℝ → R3} (cf : Continuous f) (pf : Periodic f period) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < d → ∀ s, dist (roundedCurve f φ s) (f s) ≤ ε := by
  obtain ⟨d,hd,cl⟩ := Metric.uniformContinuous_iff.mp (uniformContinuous_periodic cf pf) ε he
  refine ⟨d,hd,fun φ hφ s => ?_⟩
  apply φ.dist_normed_convolution_le cf.aestronglyMeasurable
  intro x hx
  exact (cl ((mem_ball.mp hx).trans hφ)).le

/-- A uniformly close curve which is injective along all the short arcs of a
simple periodic curve is injective throughout one period. -/
theorem separation_of_periodic_embedding {f : ℝ → R3} (hf : Continuous f)
    (hp : Periodic f period) (hi : InjOn f (Ico 0 period)) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ g : ℝ → R3, Periodic g period → (∀ s, dist (g s) (f s) ≤ ε) →
      (∀ s, InjOn g (ball s r)) → InjOn g (Ico 0 period) := by
  let δ := min (r/2) (period/4)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos period_pos (by norm_num))
  have hδr : δ < r := (min_le_left ..).trans_lt (half_lt_self hr)
  have hδp : δ ≤ period/4 := min_le_right .. 
  let D := Icc 0 period ×ˢ Icc δ (period-δ)
  have hc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hD : (0,δ) ∈ D := ⟨⟨le_rfl,period_pos.le⟩,⟨le_rfl,by linarith [period_pos]⟩⟩
  let d (p : ℝ × ℝ) := dist (f p.1) (f (p.1+p.2))
  have cd : Continuous d := by unfold d; fun_prop
  obtain ⟨p,hpD,hmin⟩ := hc.exists_isMinOn ⟨_,hD⟩ cd.continuousOn
  have hpos : 0 < d p := by
    apply dist_pos.mpr
    intro he
    have eq := injOn_shift period_pos hp hi p.1 (x₁ := p.1) (x₂ := p.1+p.2)
      ⟨le_rfl,by linarith [period_pos]⟩
      ⟨by linarith [hpD.2.1], by linarith [hpD.2.2]⟩ he
    linarith [hpD.2.1]
  refine ⟨d p / 3, by positivity, ?_⟩
  intro g hper hclose hloc s hs t ht he
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs he.symm (le_of_not_ge hst)).symm
  by_cases hsmall : t - s < δ
  · apply hloc s (mem_ball_self hr) _ he
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hsmall.trans hδr
  by_cases hwrap : period - δ < t - s
  · have htb : t ∈ ball (s+period) r := by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos]
      · linarith
      · linarith [ht.2,hs.1]
    have eq := hloc (s+period) (mem_ball_self hr) htb ((hper s).trans he)
    linarith [ht.2,hs.1]
  have hbound := hmin (a := (s,t-s)) ⟨Ico_subset_Icc_self hs,
    ⟨le_of_not_gt hsmall,le_of_not_gt hwrap⟩⟩
  change d p ≤ dist (f s) (f (s + (t-s))) at hbound
  rw [add_sub_cancel] at hbound
  have hle := dist_triangle4 (f s) (g s) (g t) (f t)
  rw [he, dist_self, dist_comm (f s) (g t), ← he] at hle
  have hct := hclose t
  rw [← he] at hct
  linarith [hclose s]

/-- The straight interpolation from a simple polygonal parameter to its smooth
convolution retains both injectivity and positive local projected slopes. -/
noncomputable def roundingPath (f : ℝ → R3) (φ : ContDiffBump (0 : ℝ))
    (t : unitInterval) (s : ℝ) : R3 :=
  (1 - (t:ℝ)) • f s + (t:ℝ) • roundedCurve f φ s

@[simp] theorem roundingPath_zero (f : ℝ → R3) (φ : ContDiffBump (0 : ℝ)) :
    roundingPath f φ 0 = f := by funext s; simp [roundingPath]

@[simp] theorem roundingPath_one (f : ℝ → R3) (φ : ContDiffBump (0 : ℝ)) :
    roundingPath f φ 1 = roundedCurve f φ := by funext s; simp [roundingPath]

theorem controlled_rounding {f : ℝ → R3} (hf : RegularParameter f) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < r →
      (∃ J : Knot, J.curve = roundedCurve f φ) ∧ Continuous (uncurry (roundingPath f φ)) ∧
      (∀ t, Periodic (roundingPath f φ t) period ∧ InjOn (roundingPath f φ t) (Ico 0 period)) ∧
      ∃ a > 0, ∀ s, ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧
        ∀ t, ProjectedSecants (roundingPath f φ t) L m (ball s a) := by
  obtain ⟨δ,hδ,harcs⟩ := uniform_projected_arcs hf
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  obtain ⟨ε,hε,hguard⟩ := separation_of_periodic_embedding hf.cont hf.per hf.inj ha
  obtain ⟨b,hb,hnear⟩ := uniformly_close_rounding hf.cont hf.per hε
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro φ hφ
  have hsmall := hφ.trans_le (min_le_left ..)
  have hclose := hnear φ (hφ.trans_le (min_le_right ..))
  have hslope (s : ℝ) : ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧
      ∀ t, ProjectedSecants (roundingPath f φ t) L m (ball s a) := by
    obtain ⟨L,m,hm,hs⟩ := harcs s
    have hroom : a + φ.rOut ≤ δ := by dsimp [a] at *; linarith
    exact ⟨L,m,hm, (hs.mono (ball_subset_ball (half_le_self hδ.le))).interpolate
      (rounded_secants hf.cont φ hs hroom)⟩
  have hround := roundedCurve_smooth hf.cont φ
  have hper := roundedCurve_periodic hf.per φ
  have hpath (t : unitInterval) :
      Periodic (roundingPath f φ t) period ∧ InjOn (roundingPath f φ t) (Ico 0 period) := by
    have hp : Periodic (roundingPath f φ t) period := fun s => by
      simp only [roundingPath, hf.per s, hper s]
    refine ⟨hp,hguard _ hp (fun s => ?_) (fun s => ?_)⟩
    · rw [dist_eq_norm, roundingPath, show (1-(t:ℝ)) • f s + (t:ℝ) • roundedCurve f φ s - f s =
          (t:ℝ) • (roundedCurve f φ s - f s) by module, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hclose s)
    · obtain ⟨L,m,hm,h⟩ := hslope s
      exact (h t).injOn hm
  refine ⟨⟨⟨_,hround,hper, by simpa using (hpath 1).2, ?_⟩,rfl⟩, ?_, hpath,
    a, ha, hslope⟩
  · intro s
    obtain ⟨L,m,hm,h⟩ := hslope s
    have he : ProjectedSecants (roundedCurve f φ) L m (ball s a) := by simpa using h 1
    exact he.deriv_ne hm ha (hround.differentiable (by simp) s)
  · have hc := hf.cont
    have hr := hround.continuous
    unfold uncurry roundingPath
    fun_prop

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
