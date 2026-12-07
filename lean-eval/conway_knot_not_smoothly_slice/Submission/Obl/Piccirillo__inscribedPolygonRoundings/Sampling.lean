import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Secants

open Function Set Filter MeasureTheory
open LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open scoped Topology NNReal ContDiff

namespace Submission.Obl.Piccirillo__inscribedPolygonRoundings

noncomputable section

theorem vertex_count_pos (P : PLKnot) : 0 < (P.vertices.length : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) P.three_le)

theorem parameter_periodic (P : PLKnot) : Periodic (parameter P) period := by
  intro x
  change plCurve P.vertices ((x + period)/period * P.vertices.length) = _
  rw [add_div, div_self period_pos.ne', add_mul,one_mul, pl_periodic]
  rfl

theorem parameter_continuous (P : PLKnot) : Continuous (parameter P) := by
  have hc : Continuous (plCurve P.vertices) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨i,hi⟩ := exists_corner x
    have hcorner : Continuous (corner P i) := by unfold corner; fun_prop
    apply hcorner.continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy
    exact pl_corner P i ⟨hy.1.le,hy.2.le⟩
  exact hc.comp ((continuous_id.div_const period).mul continuous_const)

theorem parameter_edgeTime (P : PLKnot) (s : ℝ) :
    parameter P (s * (period/P.vertices.length)) = plCurve P.vertices s := by
  unfold parameter
  congr 1
  change s * (period / _) / period * _ = s
  field_simp [period_pos.ne', (vertex_count_pos P).ne']

theorem simple_of_parameter_injOn (P : PLKnot) (hi : InjOn (parameter P) (Ico 0 period)) :
    P.IsSimple := by
  let d := period/P.vertices.length
  have hd : 0 < d := div_pos period_pos (vertex_count_pos P)
  have hnd : (P.vertices.length:ℝ)*d = period := by
    dsimp [d]
    field_simp [(vertex_count_pos P).ne']
  have hmem {s : ℝ} (hs : s ∈ Ico 0 (P.vertices.length:ℝ)) : s*d ∈ Ico 0 period :=
    ⟨mul_nonneg hs.1 hd.le,(mul_lt_mul_of_pos_right hs.2 hd).trans_eq hnd⟩
  intro s t hs ht he
  apply mul_right_cancel₀ hd.ne'
  exact hi (hmem hs) (hmem ht) (by simpa only [d,parameter_edgeTime] using he)

private def samples (J : Knot) (n : ℕ) (hn : 3 ≤ n) (d : ℝ) : PLKnot where
  vertices := List.ofFn (fun i : Fin n => J.curve ((i.val:ℝ)*d))
  three_le := by simpa using hn

private theorem samples_vertex (J : Knot) {n : ℕ} (hn : 3 ≤ n) {d : ℝ}
    (hnd : (n:ℝ)*d = period) (i : ℤ) :
    vertex (samples J n hn d) i = J.curve ((i:ℝ)*d) := by
  have hn' : (0:ℤ) < n := by omega
  have h0 := Int.emod_nonneg i hn'.ne'
  have hlt := Int.emod_lt_of_pos i hn'
  have hnlt : (i % (n:ℤ)).toNat < n := by omega
  simp only [vertex,samples,List.length_ofFn]
  rw [List.getD_eq_getElem _ _ (by simpa using hnlt), List.getElem_ofFn]
  rw [show ((i % (n:ℤ)).toNat : ℝ) = ((i % (n:ℤ) : ℤ):ℝ) by
    exact_mod_cast Int.toNat_of_nonneg h0]
  have he : ((i % (n:ℤ) : ℤ):ℝ) * d = (i:ℝ)*d - (i/(n:ℤ)) • period := by
    rw [Int.emod_def,← hnd,zsmul_eq_mul]
    push_cast
    ring
  rw [he]
  exact (show Periodic J.curve period from J.periodic).sub_zsmul_eq _

private theorem samples_edge (J : Knot) {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : 0 < d)
    (hnd : (n:ℝ)*d = period) (i : ℤ) (s : ℝ)
    (hs : s/d ∈ Icc (i:ℝ) (i+1)) :
    parameter (samples J n hn d) s =
      J.curve ((i:ℝ)*d) + (s - (i:ℝ)*d) • meanVelocity J ((i:ℝ)*d) d := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hvol : edgeVelocity (samples J n hn d) i = d • meanVelocity J ((i:ℝ)*d) d := by
    rw [meanVelocity_secant]
    simp only [edgeVelocity,samples_vertex J hn hnd,Int.cast_add,Int.cast_one,add_mul,one_mul]
  have hcoord : s/period * n = s/d := by
    rw [← hnd]
    field_simp [hn'.ne',hd.ne']
  change plCurve _ (s/period*(samples J n hn d).vertices.length) = _
  rw [show (samples J n hn d).vertices.length = n by simp [samples],hcoord,
    pl_edge _ i _ hs,samples_vertex J hn hnd,hvol,smul_smul,sub_mul,
    div_mul_cancel₀ _ hd.ne']

/-- The average velocity on a cell is close to the velocity everywhere on that cell. -/
private theorem meanVelocity_error (J : Knot) {d δ k : ℝ} (hd : 0 < d) (hδ : d < δ)
    (huc : ∀ ⦃s t : ℝ⦄, dist s t < δ → dist (deriv J.curve s) (deriv J.curve t) < k)
    (a x : ℝ) (hx : x ∈ Icc a (a+d)) :
    ‖meanVelocity J a d - deriv J.curve x‖ ≤ k := by
  have H (t : ℝ) (ht : t ∈ uIoc 0 1) : ‖deriv J.curve (a+t*d) - deriv J.curve x‖ ≤ k := by
    rw [uIoc_of_le zero_le_one] at ht
    apply (huc (s := a+t*d) (t := x) ?_).le
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ hδ
    apply abs_le.mpr
    have htd := mul_nonneg ht.1.le hd.le
    have htd' := mul_le_of_le_one_left hd.le ht.2
    constructor <;> linarith [hx.1,hx.2]
  have hc : Continuous (fun t : ℝ => deriv J.curve (a+t*d)) :=
    (contDiff_infty_iff_deriv.mp J.smooth).2.continuous.comp (by fun_prop)
  simpa [meanVelocity, intervalIntegral.integral_sub (hc.intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume))] using
    intervalIntegral.norm_integral_le_of_norm_le_const H

/-- Equally spaced inscribed polygons have arbitrarily small Lipschitz error. This
uses the right derivative at a vertex, including the vertex closing the period. -/
theorem inscribed_lipschitz (J : Knot) (k : ℝ≥0) (hk : 0 < k) :
    ∃ P : PLKnot, LipschitzWith k (parameter P - J.curve) := by
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.mp (velocity_uniformContinuous J)
    (k:ℝ) hk
  obtain ⟨n,hn⟩ := exists_nat_gt (max 3 (period/δ))
  have h3 : 3 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  let d := period/(n:ℝ)
  have hd : 0 < d := div_pos period_pos hn'
  have hnd : (n:ℝ)*d = period := by dsimp [d]; field_simp [hn'.ne']
  have hmesh : d < δ := by
    apply (div_lt_iff₀ hn').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hn)
  let P := samples J n h3 d
  let i (x : ℝ) := ⌊x/d⌋
  let a (x : ℝ) := (i x : ℝ)*d
  let v (x : ℝ) := meanVelocity J (a x) d
  have hlo (x : ℝ) : a x ≤ x := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hhi (x : ℝ) : x < a x + d := by
    simpa only [a,add_mul,one_mul] using (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))
  have hright (x : ℝ) : HasDerivWithinAt (parameter P) (v x) (Ici x) x := by
    have hf : HasDerivAt (fun y : ℝ => J.curve (a x) + (y - a x) • v x) (v x) x := by
      simpa using ((((hasDerivAt_id x).sub_const (a x)).smul_const (v x)).const_add
        (J.curve (a x)))
    apply hf.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (by simp : x ∈ Ici x)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hhi x))]
      with y hxy hy
    apply samples_edge J h3 hd hnd
    refine ⟨(le_div_iff₀ hd).mpr ((hlo x).trans hxy), (div_le_iff₀ hd).mpr ?_⟩
    simpa [a,add_mul] using hy.le
  have hbound (x : ℝ) : ‖v x - deriv J.curve x‖ ≤ k :=
    meanVelocity_error J hd hmesh huc _ _ ⟨hlo x,(hhi x).le⟩
  refine ⟨P,LipschitzWith.of_dist_le_mul ?_⟩
  intro s t
  wlog hs : s ≤ t generalizing s t
  · simpa [dist_comm] using this t s (le_of_not_ge hs)
  have hc := (parameter_continuous P).sub J.smooth.continuous
  have he (x : ℝ) : HasDerivWithinAt (parameter P - J.curve)
      (v x - deriv J.curve x) (Ici x) x :=
    (hright x).sub ((J.smooth.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
  have H := norm_image_sub_le_of_norm_deriv_right_le_segment (a := s) (b := t)
    hc.continuousOn (fun x _ => he x) (fun x _ => hbound x) t (right_mem_Icc.mpr hs)
  rw [dist_comm,dist_eq_norm,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs),neg_sub]
  exact H

end
end Submission.Obl.Piccirillo__inscribedPolygonRoundings
