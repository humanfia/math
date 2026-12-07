import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SampledArcs
import Submission.Lib.ProjectedCurveSmoothing

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter Metric LeanEval.KnotTheory
open Piccirillo__inscribedPolygonRoundings (period period_pos)
open Lib.ProjectedCurveSmoothing (gap_separation separation_of_families)
open scoped Topology
noncomputable section

variable {A : Type*} [TopologicalSpace A]

/-- In a parameter neighborhood of each point, one linear projection of the
oriented arc is strictly increasing, throughout a neighborhood of that time. -/
def LocallyOrdered (f : A → ℝ → R3) : Prop :=
  ∀ a s, ∃ U ∈ 𝓝 a, ∃ r > 0, ∃ L : R3 →L[ℝ] ℝ, ∀ b ∈ U,
    StrictMonoOn (L ∘ f b) (ball s r)

theorem uniform_order [CompactSpace A] {f : A → ℝ → R3} (h : LocallyOrdered f) :
    ∃ r > 0, ∀ a s, s ∈ Icc (0:ℝ) 1 → ∃ L : R3 →L[ℝ] ℝ,
      StrictMonoOn (L ∘ f a) (ball s (2*r)) := by
  let G (r : ℝ) (p : A × ℝ) := ∃ L : R3 →L[ℝ] ℝ, StrictMonoOn (L ∘ f p.1) (ball p.2 r)
  have ev : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ (univ : Set A) ×ˢ Icc 0 1, G r p := by
    apply (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨a,s⟩ _
    obtain ⟨U,hU,R,hr,L,hL⟩ := h a s
    have hc : Continuous (fun w : ℝ × (A × ℝ) => w.1 + dist w.2.2 s) := by fun_prop
    filter_upwards [((continuous_fst.comp continuous_snd).tendsto ((0:ℝ),(a,s))).eventually hU,
      hc.continuousAt.eventually_lt continuousAt_const (show 0 + dist s s < R by simpa using hr)] with w hw near
    refine ⟨L,(hL _ hw).mono (fun z hz => ?_)⟩
    exact (dist_triangle z w.2.2 s).trans_lt ((add_lt_add_of_lt_of_le (mem_ball.mp hz) le_rfl).trans near)
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨R,hr,all⟩ := (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨R/2,half_pos hr,fun a s hs => ?_⟩
  rw [show 2*(R/2) = R by ring]
  exact all (a,s) ⟨mem_univ _,hs⟩

/-- Joint continuity and compactness give a common sampling error for all
the clocks, even for the sample immediately before or after a period. -/
theorem interpolation_close [CompactSpace A] {f : A → ℝ → R3} (hc : Continuous (uncurry f))
    {ε : ℝ} (he : 0 < ε) : ∃ d > 0, ∀ n : ℕ, 0 < n → 1/(n:ℝ) < d →
      ∀ a t, t ∈ Icc (0:ℝ) 1 → dist (interpolate (f a) n t) (f a t) < ε := by
  let F (d : ℝ) (p : A × ℝ) := dist (f p.1 (p.2+d)) (f p.1 p.2)
  have ev : ∀ᶠ d in 𝓝 (0:ℝ), ∀ p ∈ (univ : Set A) ×ˢ Icc (0:ℝ) 1, F d p < ε := by
    apply (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro p _
    have c : Continuous (fun w : ℝ × (A × ℝ) => F w.1 w.2) := by
      apply Continuous.dist _ (hc.comp continuous_snd)
      exact hc.comp ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add continuous_fst))
    apply c.continuousAt.eventually_lt continuousAt_const
    simpa [F] using he
  obtain ⟨d,dp,db⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨d,dp,fun n hn hi a t ht => ?_⟩
  have near (u : ℝ) (hu : dist u t < d) : dist (f a u) (f a t) < ε := by
    have g := db (a := u-t) (by simpa [Real.dist_eq] using hu) (a,t) ⟨mem_univ _,ht⟩
    simpa [F] using g
  obtain ⟨lo,up,len⟩ := time_bounds hn t
  apply (convex_ball (f a t) ε).lineMap_mem _ _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  · apply near
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr lo),neg_sub]
    linarith
  · apply near
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr up.le)]
    linarith

private def scaled (f : A → ℝ → R3) (a : A) (s : ℝ) := f a (s/period)
private theorem scaled_cont {f : A → ℝ → R3} (hc : Continuous (uncurry f)) :
    Continuous (uncurry (scaled f)) := hc.comp (continuous_fst.prodMk (continuous_snd.div_const _))
private theorem scaled_arg (t : ℝ) : t*period/period = t := mul_div_cancel_right₀ _ period_pos.ne'

theorem gap_unit [CompactSpace A] {f : A → ℝ → R3} (hc : Continuous (uncurry f))
    (hp : ∀ a, Periodic (f a) 1) (simple : ∀ a, InjOn (f a) (Ico 0 1)) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ a s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → t-s ∈ Icc r (1-r) →
      η ≤ dist (f a s) (f a t) := by
  have per (a : A) : Periodic (scaled f a) period := by
    intro t
    simpa only [scaled,add_div,div_self period_pos.ne'] using hp a (t/period)
  have inj (a : A) : InjOn (scaled f a) (Ico 0 period) := by
    intro s hs t ht h
    have m {s : ℝ} (v : s ∈ Ico 0 period) : s/period ∈ Ico 0 1 :=
      ⟨div_nonneg v.1 period_pos.le,(div_lt_one period_pos).mpr v.2⟩
    exact (div_left_inj₀ period_pos.ne').mp (simple a (m hs) (m ht) h)
  obtain ⟨η,ep,eh⟩ := gap_separation (scaled_cont hc) per inj (mul_pos hr period_pos)
  refine ⟨η,ep,fun a s t hs ht gap => ?_⟩
  have m {t : ℝ} (ht : t ∈ Icc 0 1) : t*period ∈ Icc 0 period :=
    ⟨mul_nonneg ht.1 period_pos.le, by simpa using mul_le_mul_of_nonneg_right ht.2 period_pos.le⟩
  have h := eh a (s*period) (t*period) (m hs) (m ht)
    (by rw [←sub_mul]; exact ⟨mul_le_mul_of_nonneg_right gap.1 period_pos.le, by simpa [sub_mul] using mul_le_mul_of_nonneg_right gap.2 period_pos.le⟩)
  simpa only [scaled,scaled_arg] using h

theorem apart_unit [CompactSpace A] {f g : A → ℝ → R3} (fc : Continuous (uncurry f)) (gc : Continuous (uncurry g))
    (dis : ∀ a, Disjoint (range (f a)) (range (g a))) :
    ∃ η > 0, ∀ a s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → η ≤ dist (f a s) (g a t) := by
  obtain ⟨η,ep,eh⟩ := separation_of_families (scaled_cont fc) (scaled_cont gc) (fun a =>
    (dis a).mono (by rintro _ ⟨t,rfl⟩; exact mem_range_self (t/period))
      (by rintro _ ⟨t,rfl⟩; exact mem_range_self (t/period)))
  refine ⟨η,ep,fun a s t hs ht => ?_⟩
  have m {t : ℝ} (ht : t ∈ Icc 0 1) : t*period ∈ Icc 0 period :=
    ⟨mul_nonneg ht.1 period_pos.le, by simpa using mul_le_mul_of_nonneg_right ht.2 period_pos.le⟩
  simpa only [scaled,scaled_arg] using eh a (s*period) (t*period) (m hs) (m ht)

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
