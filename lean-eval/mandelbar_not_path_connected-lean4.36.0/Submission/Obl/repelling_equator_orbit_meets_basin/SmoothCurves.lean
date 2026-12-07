import Submission.Port.RealIrreducible
import Mathlib

open Complex Set Filter Topology Function Metric MeasureTheory

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- A continuously differentiable curve, extended constantly at both ends. -/
structure FlatCurve (D : Set ℂ) (a b : ℂ) where
  path : ℝ → ℂ
  length : ℝ
  length_pos : 0 < length
  smooth : ContDiff ℝ 1 path
  source : ∀ t : ℝ, t ≤ 0 → path t = a
  target : ∀ t : ℝ, length ≤ t → path t = b
  maps : ∀ t : ℝ, path t ∈ D

namespace FlatCurve

variable {D : Set ℂ} {a b c : ℂ}

noncomputable def refl (ha : a ∈ D) : FlatCurve D a a where
  path := fun _ => a
  length := 1
  length_pos := by norm_num
  smooth := contDiff_const
  source := fun _ _ => rfl
  target := fun _ _ => rfl
  maps := fun _ => ha

noncomputable def symm (p : FlatCurve D a b) : FlatCurve D b a where
  path := fun t => p.path (p.length - t)
  length := p.length
  length_pos := p.length_pos
  smooth := p.smooth.comp (contDiff_const.sub contDiff_id)
  source := fun t ht => p.target _ (by linarith)
  target := fun t ht => p.source _ (by linarith)
  maps := fun t => p.maps _

noncomputable def trans (p : FlatCurve D a b) (q : FlatCurve D b c) : FlatCurve D a c where
  path := fun t => p.path t + q.path (t - p.length) - b
  length := p.length + q.length
  length_pos := add_pos p.length_pos q.length_pos
  smooth := (p.smooth.add (q.smooth.comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  source := by
    intro t ht
    rw [p.source t ht, q.source _ (by linarith [p.length_pos])]
    simp
  target := by
    intro t ht
    rw [p.target t (by linarith [q.length_pos]), q.target _ (by linarith)]
    simp
  maps := by
    intro t
    rcases le_total t p.length with ht | ht
    · rw [q.source _ (sub_nonpos.mpr ht), add_sub_cancel_right]
      exact p.maps t
    · rw [p.target _ ht]
      convert q.maps (t - p.length) using 1
      abel

lemma trans_eq_left (p : FlatCurve D a b) (q : FlatCurve D b c)
    {t : ℝ} (ht : t ≤ p.length) : (p.trans q).path t = p.path t := by
  simp only [trans, q.source _ (sub_nonpos.mpr ht), add_sub_cancel_right]

lemma trans_eq_right (p : FlatCurve D a b) (q : FlatCurve D b c)
    {t : ℝ} (ht : p.length ≤ t) : (p.trans q).path t = q.path (t - p.length) := by
  simp only [trans, p.target _ ht]
  abel

noncomputable def segment {r : ℝ} {x : ℂ} (hx : a ∈ ball x r) (hy : b ∈ ball x r)
    (hsub : ball x r ⊆ D) : FlatCurve D a b where
  path := fun t => (1 - Real.smoothTransition t) • a + Real.smoothTransition t • b
  length := 1
  length_pos := by norm_num
  smooth := ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
    (Real.smoothTransition.contDiff.smul contDiff_const)
  source := by
    intro t ht
    simp [Real.smoothTransition.zero_of_nonpos ht]
  target := by
    intro t ht
    simp [Real.smoothTransition.one_of_one_le ht]
  maps := fun t => hsub ((convex_ball x r) hx hy
    (sub_nonneg.mpr (Real.smoothTransition.le_one t))
    (Real.smoothTransition.nonneg t) (by ring))

/-- The contour integral along a curve extended constantly at both ends. -/
noncomputable def integral (p : FlatCurve D a b) (f : ℂ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..p.length, deriv p.path t * f (p.path t)

noncomputable def mono (p : FlatCurve D a b) {V : Set ℂ} (h : D ⊆ V) : FlatCurve V a b where
  path := p.path
  length := p.length
  length_pos := p.length_pos
  smooth := p.smooth
  source := p.source
  target := p.target
  maps := fun t => h (p.maps t)

lemma integral_of_primitive (p : FlatCurve D a b) {f g : ℂ → ℂ}
    (hf : ContinuousOn f D) (hg : ∀ w ∈ D, HasDerivAt g (f w) w) :
    p.integral f = g b - g a := by
  have hd (t : ℝ) : HasDerivAt (fun s => g (p.path s))
      (deriv p.path t * f (p.path t)) t := by
    simpa only [Function.comp_def, mul_comm] using
      (hg (p.path t) (p.maps t)).comp t
        (p.smooth.differentiable (by norm_num) t).hasDerivAt
  unfold integral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((p.smooth.continuous_deriv (by norm_num)).mul
      (hf.comp_continuous p.smooth.continuous p.maps)).intervalIntegrable 0 p.length)]
  rw [p.source 0 le_rfl, p.target p.length le_rfl]

lemma continuous_integrand (p : FlatCurve D a b) {f : ℂ → ℂ} (hf : ContinuousOn f D) :
    Continuous (fun t => deriv p.path t * f (p.path t)) := by
  exact (p.smooth.continuous_deriv (by norm_num)).mul
    (hf.comp_continuous p.smooth.continuous p.maps)

lemma integral_trans (p : FlatCurve D a b) (q : FlatCurve D b c)
    {f : ℂ → ℂ} (hf : ContinuousOn f D) :
    (p.trans q).integral f = p.integral f + q.integral f := by
  have hc := (p.trans q).continuous_integrand hf
  unfold integral
  rw [show (p.trans q).length = p.length + q.length from rfl,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 p.length) (hc.intervalIntegrable p.length (p.length + q.length))]
  congr 1
  · apply intervalIntegral.integral_congr_uIoo
    intro t ht
    have hlt : t < p.length := by
      simpa only [max_eq_right p.length_pos.le] using ht.2
    have heq : (p.trans q).path =ᶠ[𝓝 t] p.path := by
      filter_upwards [gt_mem_nhds hlt] with s hs
      exact trans_eq_left p q hs.le
    dsimp only
    rw [heq.deriv_eq, heq.eq_of_nhds]
  · have heq : (∫ t in p.length..p.length + q.length,
        deriv (p.trans q).path t * f ((p.trans q).path t)) =
        ∫ t in p.length..p.length + q.length,
          deriv q.path (t - p.length) * f (q.path (t - p.length)) := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      have hlt : p.length < t := by
        simpa only [min_eq_left (by linarith [q.length_pos] : p.length ≤ p.length + q.length)]
          using ht.1
      have heq : (p.trans q).path =ᶠ[𝓝 t] (fun s => q.path (s - p.length)) := by
        filter_upwards [lt_mem_nhds hlt] with s hs
        exact trans_eq_right p q hs.le
      dsimp only
      rw [heq.deriv_eq, heq.eq_of_nhds]
      congr 1
      simpa [Function.comp_def] using ((q.smooth.differentiable (by norm_num) _).hasDerivAt.scomp t
        ((hasDerivAt_id t).sub_const p.length)).deriv
    rw [heq, intervalIntegral.integral_comp_sub_right (f := fun t => deriv q.path t * f (q.path t))]
    simp

lemma integral_symm (p : FlatCurve D a b) (f : ℂ → ℂ) :
    p.symm.integral f = -p.integral f := by
  have hd (t : ℝ) : deriv p.symm.path t = - deriv p.path (p.length - t) := by
    simpa [symm, Function.comp_def] using
      ((p.smooth.differentiable (by norm_num) _).hasDerivAt.scomp t
        ((hasDerivAt_const t p.length).sub (hasDerivAt_id t))).deriv
  simp only [integral, hd, neg_mul]
  change (∫ t in (0 : ℝ)..p.length, -(deriv p.path (p.length - t) * f (p.path (p.length - t)))) = _
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (f := fun t => deriv p.path t * f (p.path t))]
  simp

end FlatCurve

lemma exists_flatCurve {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D) : Nonempty (FlatCurve D a b) := by
  let S : Set ℂ := {w | Nonempty (FlatCurve D a w)}
  have hS : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    rintro w ⟨p⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hD w (p.target p.length le_rfl ▸ p.maps p.length)
    refine ⟨r, hr, ?_⟩
    intro v hv
    exact ⟨p.trans (FlatCurve.segment (mem_ball_self hr) hv hsub)⟩
  apply hc.subset_of_closure_inter_subset hS ⟨a, ha, ⟨FlatCurve.refl ha⟩⟩ ?_ hb
  rintro w ⟨hw, hwD⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hD w hwD
  obtain ⟨v, hv, hvw⟩ := Metric.mem_closure_iff.mp hw r hr
  obtain ⟨p⟩ := hv
  exact ⟨p.trans (FlatCurve.segment (mem_ball.mpr (by simpa [dist_comm] using hvw))
    (mem_ball_self hr) hsub)⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
