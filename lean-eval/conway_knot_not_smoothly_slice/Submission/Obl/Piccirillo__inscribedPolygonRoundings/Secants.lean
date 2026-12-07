import Submission.Lib.PolygonMotion

open Function Set Metric
open LeanEval.KnotTheory
open scoped Topology ContDiff NNReal

namespace Submission.Obl.Piccirillo__inscribedPolygonRoundings

noncomputable section

abbrev period : ℝ := 2 * Real.pi

theorem period_pos : 0 < period := mul_pos two_pos Real.pi_pos

theorem deriv_periodic {f : ℝ → R3} (hp : Periodic f period) :
    Periodic (deriv f) period := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g x) (funext hp)

theorem velocity_uniformContinuous (J : Knot) : UniformContinuous (deriv J.curve) := by
  have hd : ContDiff ℝ ∞ (deriv J.curve) := contDiff_infty_iff_deriv.mp J.smooth |>.2
  have hdd : ContDiff ℝ ∞ (deriv (deriv J.curve)) := (contDiff_infty_iff_deriv.mp hd).2
  have hb := (deriv_periodic (deriv_periodic J.periodic)).isBounded_of_continuous
    period_pos.ne' hdd.continuous
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  have hl : LipschitzWith (Real.toNNReal B) (deriv J.curve) := by
    apply lipschitzWith_of_nnNorm_deriv_le (hd.differentiable (by simp))
    intro x
    exact_mod_cast (hB _ (mem_range_self x)).trans (Real.le_coe_toNNReal _)
  exact hl.uniformContinuous

/-- Average velocity along a parameter segment, including segments of length zero. -/
def meanVelocity (J : Knot) (s h : ℝ) : R3 :=
  ∫ t in (0 : ℝ)..1, deriv J.curve (s + t*h)

theorem meanVelocity_continuous (J : Knot) :
    Continuous (fun p : ℝ × ℝ => meanVelocity J p.1 p.2) := by
  have hd : Continuous (deriv J.curve) := (contDiff_infty_iff_deriv.mp J.smooth).2.continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold uncurry
  fun_prop

theorem meanVelocity_secant (J : Knot) (s h : ℝ) :
    h • meanVelocity J s h = J.curve (s+h) - J.curve s := by
  have hd : Continuous (deriv J.curve) := (contDiff_infty_iff_deriv.mp J.smooth).2.continuous
  have H (t : ℝ) : HasDerivAt (fun u => J.curve (s + u*h))
      (h • deriv J.curve (s + t*h)) t := by
    have ha : HasDerivAt (fun u : ℝ => s + u*h) h t := by
      simpa using (((hasDerivAt_id t).mul_const h).const_add s)
    exact ((J.smooth.differentiable (by simp) _).hasDerivAt).scomp t ha
  have hc : Continuous (fun t : ℝ => h • deriv J.curve (s + t*h)) := by fun_prop
  simpa [meanVelocity, intervalIntegral.integral_smul] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1))

theorem meanVelocity_zero (J : Knot) (s : ℝ) :
    meanVelocity J s 0 = deriv J.curve s := by simp [meanVelocity]

/-- On arcs up to half a period the mean velocity never vanishes. -/
theorem meanVelocity_ne_zero (J : Knot) (s h : ℝ) (hh : |h| ≤ period/2) :
    meanVelocity J s h ≠ 0 := by
  by_cases hz : h = 0
  · simpa [hz, meanVelocity_zero] using J.immersion s
  intro he
  have hdiff := meanVelocity_secant J s h
  rw [he,smul_zero] at hdiff
  have heq := sub_eq_zero.mp hdiff.symm
  let a := min s (s+h)
  have hpos := period_pos
  have hbounds := abs_le.mp hh
  have hs : s ∈ Ico a (a+period) := by
    refine ⟨min_le_left .., ?_⟩
    dsimp [a]
    rcases le_total s (s+h) with h₁ | h₂
    · rw [min_eq_left h₁]; linarith
    · rw [min_eq_right h₂]; linarith [hbounds.1]
  have ht : s+h ∈ Ico a (a+period) := by
    refine ⟨min_le_right .., ?_⟩
    dsimp [a]
    rcases le_total s (s+h) with h₁ | h₂
    · rw [min_eq_left h₁]; linarith [hbounds.2]
    · rw [min_eq_right h₂]; linarith
  have := Submission.Lib.PolygonMotion.injOn_shift period_pos J.periodic J.injOn a ht hs heq
  apply hz
  linarith

/-- A uniform lower chord bound converts Lipschitz errors in the parameter to Lipschitz
errors on the image of the knot. The bound at the diagonal controls the speed. -/
theorem chord_bound (J : Knot) :
    ∃ b : ℝ, 0 < b ∧ (∀ s, b ≤ ‖deriv J.curve s‖) ∧
      ∀ (f : ℝ → R3) (k : ℝ≥0), Periodic f period → LipschitzWith k f →
        ∀ s t, dist (f s) (f t) ≤ (k / b : ℝ) * dist (J.curve s) (J.curve t) := by
  let D := (Icc 0 period) ×ˢ (Icc (-(period/2)) (period/2))
  have h0 : (0,0) ∈ D := ⟨⟨le_rfl,period_pos.le⟩, by constructor <;> linarith [period_pos]⟩
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,hmin⟩ := hD.exists_isMinOn ⟨_,h0⟩ (meanVelocity_continuous J).norm.continuousOn
  let b := ‖meanVelocity J p.1 p.2‖
  have hb : 0 < b := norm_pos_iff.mpr (meanVelocity_ne_zero J _ _ (abs_le.mpr hp.2))
  refine ⟨b,hb,?_,?_⟩
  · intro s
    obtain ⟨a,ha,he⟩ := (deriv_periodic J.periodic).exists_mem_Ico₀ period_pos s
    rw [he, ← meanVelocity_zero]
    exact hmin (a := (a,0)) ⟨Ico_subset_Icc_self ha, h0.2⟩
  · intro f k hf hl s t
    have hpair : Periodic (fun x => (f x, J.curve x)) period := fun x =>
      Prod.ext (hf x) (J.periodic x)
    obtain ⟨a,ha,has⟩ := hpair.exists_mem_Ico₀ period_pos s
    obtain ⟨u,hu,hut⟩ := hpair.exists_mem_Ico period_pos t (a - period/2)
    let h := u - a
    have hmem : (a,h) ∈ D := ⟨Ico_subset_Icc_self ha, by
      dsimp [h]; constructor <;> linarith [hu.1,hu.2]⟩
    have hbound : b ≤ ‖meanVelocity J a h‖ := hmin (a := (a,h)) hmem
    have hh := congrArg norm (meanVelocity_secant J a h)
    rw [norm_smul, Real.norm_eq_abs, show a+h = u by dsimp [h]; ring] at hh
    have hchord : b * dist a u ≤ dist (J.curve a) (J.curve u) := by
      rw [dist_comm a u, Real.dist_eq, dist_comm (J.curve a), dist_eq_norm, ← hh, mul_comm b]
      exact mul_le_mul_of_nonneg_left hbound (abs_nonneg h)
    rw [(Prod.mk.inj has).1, (Prod.mk.inj hut).1, (Prod.mk.inj has).2, (Prod.mk.inj hut).2]
    calc
      dist (f a) (f u) ≤ (k:ℝ) * dist a u := hl.dist_le_mul ..
      _ = (k/b : ℝ) * (b * dist a u) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hchord (div_nonneg k.2 hb.le)

end
end Submission.Obl.Piccirillo__inscribedPolygonRoundings
