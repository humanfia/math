import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FamilySampling
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CurveDisplacements

open LeanEval.KnotTheory Function Set Metric Filter
open Submission.Lib.PolygonMotion (injOn_shift)
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

theorem ProjectedFamily.of_secants {F : unitInterval → ℝ → R3} (hc : Continuous (uncurry F))
    (hpath : ∀ t, Periodic (F t) period ∧ InjOn (F t) (Ico 0 period))
    {a : ℝ} (ha : 0 < a)
    (hl : ∀ s, ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧
      ∀ t, ProjectedSecants (F t) L m (ball s a)) : ProjectedFamily F := by
  refine ⟨hc,fun t => (hpath t).1,fun t => (hpath t).2,fun t s => ?_⟩
  obtain ⟨L,m,hm,h⟩ := hl s
  refine ⟨L,a,ha,Eventually.of_forall fun u z hz w hw hzw => ?_⟩
  have hpos := (mul_pos hm (sub_pos.mpr hzw)).trans_le (h u z hz w hw hzw.le)
  exact sub_pos.mp (L.map_sub _ _ ▸ hpos)

theorem ProjectedFamily.reverse {F : unitInterval → ℝ → R3} (h : ProjectedFamily F) :
    ProjectedFamily (fun t s => F t (-s)) := by
  refine ⟨h.continuous.comp (f := fun p : unitInterval × ℝ => (p.1,-p.2)) (by fun_prop),
    fun t s => by simpa only [neg_add,← sub_eq_add_neg] using (h.periodic t).sub_eq (-s),
    fun t s hs u hu he => ?_, fun t s => ?_⟩
  · wlog hsu : s ≤ u generalizing s u
    · exact (this u hu s hs he.symm (le_of_not_ge hsu)).symm
    have hi := injOn_shift period_pos (h.periodic t) (h.simple t) (-u) (x₁ := -s) (x₂ := -u)
      ⟨by linarith,by linarith [hs.1,hu.2]⟩ ⟨le_rfl,by linarith [period_pos]⟩ he
    exact neg_injective hi
  · obtain ⟨L,r,hr,hL⟩ := h.projected t (-s)
    refine ⟨-L,r,hr,hL.mono fun u hu v hv w hw hvw => ?_⟩
    have negmem {q : ℝ} (hq : q ∈ ball s r) : -q ∈ ball (-s) r := by
      simpa only [mem_ball,dist_neg_neg] using hq
    exact neg_lt_neg (hu (negmem hw) (negmem hv) (neg_lt_neg hvw))

/-- A continuously varying increasing lift of a circle clock preserves local
projected monotonicity, also when time is traversed in reverse. -/
theorem ProjectedFamily.reparam {F : unitInterval → ℝ → R3} (h : ProjectedFamily F)
    (τ : unitInterval → unitInterval) (hτ : Continuous τ)
    (c : unitInterval → ℝ → ℝ) (hc : Continuous (uncurry c)) (hm : ∀ t, StrictMono (c t))
    (hw : ∀ t s, c t (s+period) = c t s + period) :
    ProjectedFamily (fun t s => F (τ t) (c t s)) := by
  refine ⟨h.continuous.comp ((hτ.comp continuous_fst).prodMk hc),
    fun t s => (congrArg (F (τ t)) (hw t s)).trans (h.periodic (τ t) _), ?_, ?_⟩
  · intro t s hs u hu he
    have h0 : c t period = c t 0 + period := by simpa only [zero_add] using hw t 0
    have mem {s : ℝ} (hs : s ∈ Ico 0 period) : c t s ∈ Ico (c t 0) (c t 0+period) :=
      ⟨(hm t).monotone hs.1, (hm t hs.2).trans_eq h0⟩
    exact (hm t).injective (injOn_shift period_pos (h.periodic _) (h.simple _) (c t 0) (mem hs) (mem hu) he)
  · intro t s
    obtain ⟨L,r,hr,hL⟩ := h.projected (τ t) (c t s)
    have hnear : (uncurry c) ⁻¹' ball (c t s) r ∈ 𝓝 (t,s) :=
      hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
    obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp hnear
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨L,δ,hδ,?_⟩
    filter_upwards [hU,hτ.continuousAt hL] with z hz he
    exact he.comp ((hm z).strictMonoOn _) (fun y hy => hs (a := (z,y)) ⟨hz,hball hy⟩)

noncomputable def changingClock (g : ℝ → ℝ) (t : unitInterval) (s : ℝ) :=
  (1-(t:ℝ)) * g s + (t:ℝ) * s

theorem changingClock_mono {g : ℝ → ℝ} (hg : StrictMono g) (t : unitInterval) :
    StrictMono (changingClock g t) := by
  intro a b hab
  have he := hg hab
  dsimp [changingClock]
  rcases t.2.1.lt_or_eq with ht | ht
  · have h₁ := mul_le_mul_of_nonneg_left he.le (sub_nonneg.mpr t.2.2)
    have h₂ := mul_lt_mul_of_pos_left hab ht
    linarith
  · simp only [← ht,sub_zero,zero_mul,one_mul,add_zero,he]

theorem changingClock_period {g : ℝ → ℝ} (hg : ∀ s, g (s+period) = g s + period)
    (t : unitInterval) (s : ℝ) : changingClock g t (s+period) = changingClock g t s + period := by
  simp only [changingClock,hg]
  ring

/-- A continuous periodic embedding identifies the parameter circle with its range. -/
theorem periodic_parameter_homeo {v : ℝ → R3} (hcont : Continuous v) (per : Periodic v period)
    (hinj : InjOn v (Ico 0 period)) : ∃ E : AddCircle period ≃ₜ range v,
      ∀ s : ℝ, (E (s : AddCircle period)).val = v s := by
  let : Fact (0 < period) := ⟨period_pos⟩
  have hc : Continuous per.lift := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hcont
  have hi : Injective per.lift := by
    intro x y he
    obtain ⟨u,hu,rfl⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨w,hw,rfl⟩ := AddCircle.eq_coe_Ico y
    exact congrArg (fun s : ℝ => (s : AddCircle period)) (hinj hu hw he)
  let E := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have hr : range per.lift = range v := (QuotientAddGroup.mk_surjective.range_comp per.lift).symm
  exact ⟨E.trans (Homeomorph.setCongr hr), fun _ => rfl⟩

/-- A common embedded image determines the clock up to orientation. -/
theorem match_periodic_parameters {f g : ℝ → R3} (cf : Continuous f) (cg : Continuous g)
    (pf : Periodic f period) (pg : Periodic g period)
    (if' : InjOn f (Ico 0 period)) (ig : InjOn g (Ico 0 period)) (h : range f = range g) :
    ∃ e : ℝ → ℝ, Continuous e ∧ StrictMono e ∧ (∀ s, e (s+period) = e s + period) ∧
      ((∀ s, g (e s) = f s) ∨ ∀ s, g (e s) = f (-s)) := by
  let : Fact (0 < period) := ⟨period_pos⟩
  obtain ⟨E,hE⟩ := periodic_parameter_homeo cf pf if'
  obtain ⟨G,hG⟩ := periodic_parameter_homeo cg pg ig
  let A := E.trans ((Homeomorph.setCongr h).trans G.symm)
  obtain ⟨e,ce,me,we,hor⟩ := oriented_circle_lift A
  have lift {s z : ℝ} (he : (z : AddCircle period) = A s) : g z = f s := by
    rw [← hG,he]
    change (G (G.symm _)).val = f s
    rw [G.apply_symm_apply]
    exact hE s
  exact ⟨e,ce,me,we,hor.imp (fun H s => lift (H s)) (fun H s => lift (H s))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
