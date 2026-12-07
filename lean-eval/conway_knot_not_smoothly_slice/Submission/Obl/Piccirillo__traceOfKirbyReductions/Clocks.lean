import Submission.Lib.ProjectedCurveSmoothing
import Submission.Obl.Piccirillo__projectVertexStep.PolygonParameter

/-! Changes of clock along a single embedded component, with its image fixed
throughout the change. This allows the other components of a marking to be
kept disjoint while regularizing both parametrizations. -/

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__projectVertexStep
open Submission.Lib.ProjectedCurveSmoothing
open scoped Topology unitInterval

noncomputable section

theorem periodEmbedding {f : ℝ → R3} (cont : Continuous f) (per : Periodic f period)
    (inj : InjOn f (Ico 0 period)) : Topology.IsEmbedding per.lift := by
  let : Fact (0 < period) := ⟨by dsimp [period]; positivity⟩
  apply (Continuous.isClosedEmbedding _ _).isEmbedding
  · exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr cont
  · intro z w h
    let e := AddCircle.equivIco period 0
    apply e.injective
    apply Subtype.ext
    apply inj (by simpa using (e z).property) (by simpa using (e w).property)
    change per.lift ((e z : ℝ) : AddCircle period) = per.lift ((e w : ℝ) : AddCircle period)
    simpa only [e, AddCircle.coe_equivIco] using h

private theorem clock_of_ranges {f g : ℝ → R3} (hf : RegularParameter f) (hg : RegularParameter g)
    (hfg : range f = range g) :
    ∃ k : ℝ → ℝ, Continuous k ∧ StrictMono k ∧ (∀ s, k (s+period) = k s + period) ∧
      ((f ∘ k) = g ∨ (f ∘ k) = fun s => g (-s)) := by
  let : Fact (0 < period) := ⟨by dsimp [period]; positivity⟩
  have ranges : range hg.per.lift = range hf.per.lift := by
    rw [← QuotientAddGroup.mk_surjective.range_comp hg.per.lift,
      ← QuotientAddGroup.mk_surjective.range_comp hf.per.lift]
    exact hfg.symm
  let F := (periodEmbedding hf.cont hf.per hf.inj).toHomeomorph
  let G := (periodEmbedding hg.cont hg.per hg.inj).toHomeomorph
  let e := (G.trans (Homeomorph.setCongr ranges)).trans F.symm
  have values (s : AddCircle period) : hf.per.lift (e s) = hg.per.lift s :=
    congrArg Subtype.val (F.apply_symm_apply _)
  obtain ⟨k,hk,mono,shift,h | h⟩ := oriented_circle_lift e
  · exact ⟨k,hk,mono,shift, Or.inl (funext fun s =>
      (congrArg hf.per.lift (h s)).trans (values _))⟩
  · exact ⟨k,hk,mono,shift, Or.inr (funext fun s =>
      (congrArg hf.per.lift (h s)).trans (values _))⟩

private theorem local_bound_reverse {g : ℝ → R3} (hg : RegularParameter g) (s : ℝ) :
    ∃ r > 0, ∃ m > 0, ∃ L, ProjectionBound (fun y => g (-y)) (ball s r) L m := by
  obtain ⟨L,r,m,_,hr,hm,_,b⟩ := hg.bounds (-s)
  refine ⟨r,hr,m,hm,-L,?_⟩
  intro u hu v hv huv
  have b' := (b (-v) (by simpa only [mem_ball,dist_neg_neg] using hv) (-u)
    (by simpa only [mem_ball,dist_neg_neg] using hu) (neg_le_neg huv)).1
  simpa [neg_apply,← map_neg, sub_eq_add_neg, add_comm] using b'

private theorem local_clock_slope {f : ℝ → R3} {k : ℝ → ℝ} (hf : RegularParameter f)
    (hk : Continuous k) (hm : StrictMono k) (s : ℝ)
    {r m : ℝ} {L : R3 →L[ℝ] ℝ} (hr : 0 < r) (hpos : 0 < m)
    (b : ProjectionBound (f ∘ k) (ball s r) L m) :
    ∃ δ > 0, ∃ c > 0, ∀ u ∈ ball s δ, ∀ v ∈ ball s δ, u ≤ v → c*(v-u) ≤ k v-k u := by
  obtain ⟨_,R,_,C,hR,_,hC,B⟩ := hf.bounds (k s)
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp <|
    inter_mem (ball_mem_nhds s hr) (hk.continuousAt.preimage_mem_nhds (ball_mem_nhds (k s) hR))
  let D := 1 + ‖L‖ * C
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (norm_nonneg _) hC)
  refine ⟨δ,hδ,m/D,div_pos hpos hD,?_⟩
  intro u hu v hv huv
  have b₁ := b u (H hu).1 v (H hv).1 huv
  have b₂ := (B (k u) (H hu).2 (k v) (H hv).2 (hm.monotone huv)).2
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  calc
    _ ≤ L (f (k v)-f (k u)) := b₁
    _ ≤ ‖L (f (k v)-f (k u))‖ := le_abs_self _
    _ ≤ ‖L‖ * ‖f (k v)-f (k u)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * (k v-k u)) := mul_le_mul_of_nonneg_left b₂ (norm_nonneg _)
    _ ≤ (k v-k u)*D := by dsimp [D]; linarith only [sub_nonneg.mpr (hm.monotone huv)]

/-- A projected family relating two regular clocks on one image. At every
time the path stays on the very same image, including for a reversed clock. -/
theorem retime_regular {f g : ℝ → R3} (hf : RegularParameter f) (hg : RegularParameter g)
    (hfg : range f = range g) :
    ∃ H : I → ℝ → R3, Continuous (uncurry H) ∧ LocallyProjected H ∧ H 0 = f ∧
      (H 1 = g ∨ H 1 = fun s => g (-s)) ∧ ∀ t, Periodic (H t) period ∧
      InjOn (H t) (Ico 0 period) ∧ range (H t) = range f := by
  obtain ⟨k,hk,mono,shift,ends⟩ := clock_of_ranges hf hg hfg
  let clock (t : I) (s : ℝ) := (1-(t:ℝ))*s + (t:ℝ)*k s
  have cont : Continuous (uncurry clock) := by
    change Continuous (fun p : I × ℝ => (1-(p.1:ℝ))*p.2 + (p.1:ℝ)*k p.2)
    fun_prop
  have inc (t : I) : StrictMono (clock t) := by
    by_cases h : (t:ℝ) = 0
    · intro a b hab; simpa [clock,h] using hab
    intro a b hab
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr t.2.2))
      (mul_lt_mul_of_pos_left (mono hab) (lt_of_le_of_ne t.2.1 (Ne.symm h)))
  have adv (t : I) (s : ℝ) : clock t (s+period) = clock t s + period := by
    dsimp [clock]; rw [shift]; ring
  have pos : 0 < period := by dsimp [period]; positivity
  refine ⟨fun t => f ∘ clock t,hf.cont.comp cont,?_,by funext; simp [clock],?_,?_⟩
  · intro t s
    obtain ⟨r,hr,m,hm,L,b⟩ : ∃ r > 0, ∃ m > 0, ∃ L,
        ProjectionBound (f ∘ k) (ball s r) L m := by
      rcases ends with e | e
      · obtain ⟨L,r,m,_,hr,hm,_,b⟩ := hg.bounds s
        exact ⟨r,hr,m,hm,L,e ▸ fun u hu v hv huv => (b u hu v hv huv).1⟩
      · rw [e]; apply local_bound_reverse hg
    obtain ⟨δ,hδ,c,hc,lower⟩ := local_clock_slope hf hk mono s hr hm b
    obtain ⟨P,R,M,_,hR,hM,_,pb⟩ := hf.bounds (clock t s)
    obtain ⟨U,hU,V,hV,near⟩ := mem_nhds_prod_iff.mp <|
      cont.continuousAt (x := (t,s)) (ball_mem_nhds _ hR)
    obtain ⟨ρ,hρ,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (ball_mem_nhds s hδ))
    refine ⟨U,hU,ρ,hρ,M*min 1 c,mul_pos hM (lt_min zero_lt_one hc),P,?_⟩
    intro z hz u hu v hv huv
    have H (a) (ha : a ∈ ball s ρ) : clock z a ∈ ball (clock t s) R :=
      near (show (z,a) ∈ U ×ˢ V from ⟨hz,(inside ha).1⟩)
    have l₁ : min 1 c*(v-u) ≤ v-u := by
      simpa using mul_le_mul_of_nonneg_right (min_le_left 1 c) (sub_nonneg.mpr huv)
    have l₂ := (mul_le_mul_of_nonneg_right (min_le_right 1 c) (sub_nonneg.mpr huv)).trans
      (lower u (inside hu).2 v (inside hv).2 huv)
    have lb : min 1 c*(v-u) ≤ clock z v - clock z u := by
      dsimp [clock]
      nlinarith only [mul_nonneg (sub_nonneg.mpr l₁) (sub_nonneg.mpr z.2.2),
        mul_nonneg (sub_nonneg.mpr l₂) z.2.1]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left lb hM.le).trans
      (pb _ (H u hu) _ (H v hv) ((inc z).monotone huv)).1
  · simpa [clock] using ends
  · intro t
    let g : CircleDeg1Lift := ⟨⟨fun s => clock t (s*period)/period, fun _ _ h =>
      div_le_div_of_nonneg_right ((inc t).monotone (mul_le_mul_of_nonneg_right h pos.le)) pos.le⟩,
      fun s => by change clock t ((s+1)*period)/period = clock t (s*period)/period + 1
                  rw [add_mul,one_mul,adv,add_div,div_self pos.ne']⟩
    have sg : Surjective g := g.continuous_iff_surjective.mp (by
      change Continuous (fun s : ℝ => clock t (s*period)/period)
      exact ((cont.comp (.prodMk_right t)).comp (continuous_id.mul continuous_const)).div_const _)
    have surj : Surjective (clock t) := by
      intro x
      obtain ⟨s,hs⟩ := sg (x/period)
      exact ⟨s*period,(div_left_inj₀ pos.ne').mp hs⟩
    refine ⟨fun s => by change f (clock t (s+period)) = f (clock t s); rw [adv,hf.per],?_,
      surj.range_comp f⟩
    have inI {u : ℝ} (hu : u ∈ Ico 0 period) : clock t u ∈ Ico (clock t 0) (clock t 0+period) :=
      ⟨(inc t).monotone hu.1,(inc t hu.2).trans_eq (by simpa using adv t 0)⟩
    intro u hu v hv e
    exact (inc t).injective (Submission.Lib.PolygonMotion.injOn_shift pos hf.per hf.inj _
      (inI hu) (inI hv) e)

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
