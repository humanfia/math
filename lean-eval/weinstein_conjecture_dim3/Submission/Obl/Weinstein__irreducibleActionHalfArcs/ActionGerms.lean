import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.RootCoordinate

/-! # Graded action germs of an analytic curve -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open Filter Set
open Submission.Lib.MonopoleCurve
open scoped Topology

/-- Extend a representative of an analytic germ to a continuous function on the line
by keeping it constant past each end of a small closed interval. -/
private theorem continuous_representative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ c : C(ℝ, ℝ), (⇑c) =ᶠ[𝓝 0] f := by
  obtain ⟨ε, hε, hc⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hf.eventually_analyticAt
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hc
  have hfc : ContinuousOn f (Icc (-ε) ε) := fun t ht => (hc ht).continuousAt.continuousWithinAt
  let f₀ : C(Icc (-ε) ε, ℝ) := ⟨_, hfc.domRestrict⟩
  have hle : -ε ≤ ε := by linarith
  refine ⟨ContinuousMap.IccExtend hle f₀, ?_⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
  exact IccExtend_of_mem hle f₀ ht

/-- A locally constant predicate on the interior of a sufficiently short positive
half-interval has a single truth value all the way to its open endpoint. -/
private theorem locally_fixed_right (G : ℝ → Prop)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 t, G z ↔ G t) :
    (∀ᶠ t in 𝓝[>] 0, G t) ∨ ∀ᶠ t in 𝓝[>] 0, ¬G t := by
  classical
  obtain ⟨b, hb, hloc⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
  let f (z : ℝ) : Bool := decide (G z)
  have hf : ContinuousOn f (Ioo 0 b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := f x)).congr
    filter_upwards [hloc hx] with t ht
    simp [f, ht]
  have hmid : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t ↔ G (b / 2) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    simpa [f] using isPreconnected_Ioo.constant hf ht hmid
  by_cases hm : G (b / 2)
  · exact Or.inl (he.mono fun _ e => e.mpr hm)
  · exact Or.inr (he.mono fun _ e h' => hm (e.mp h'))

/-- A list realized by the analytic parameterized curve. Its last field only concerns
the positive half of the chart parameter, whatever the requested coupling side is. -/
private def HalfList (r σ : ℝ) (P V D : ℝ → ℝ) (G : ℝ → Prop)
    (A : Finset C(ℝ, ℝ)) : Prop :=
  (∀ v ∈ A, RootGerm r σ v) ∧
  (∀ᶠ s in side r σ, ∀ v ∈ A, ∃ t, G t ∧ P t = s ∧ v s = V t ∧ HasDerivAt (⇑v) (D t) s) ∧
  ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < σ * (P t - r) → G t → ∃ v ∈ A, v (P t) = V t

private theorem empty_halfList {r σ : ℝ} {P V D : ℝ → ℝ} {G : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ (0 < σ * (P t - r) ∧ G t)) :
    HalfList r σ P V D G ∅ := by
  exact ⟨by simp, by simp, h.mono fun t ht hp hg => False.elim (ht ⟨hp, hg⟩)⟩

private theorem positive_halfList {r σ : ℝ} (hσ : σ ≠ 0) {P V D : ℝ → ℝ} {G : ℝ → Prop}
    (hP : AnalyticAt ℝ P 0) (hP0 : P 0 = r) (hV : AnalyticAt ℝ V 0)
    (hD : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt V (D t * deriv P t) t)
    (hG : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv P t ≠ 0 → ∀ᶠ z in 𝓝 t, G z ↔ G t) :
    ∃ A, HalfList r σ P V D G A := by
  classical
  let disp := fun s : ℝ => σ * (s - r)
  have had : AnalyticAt ℝ (disp ∘ P) 0 := analyticAt_const.mul (hP.sub analyticAt_const)
  have hz : (disp ∘ P) 0 = 0 := by simp [disp, hP0]
  rcases positive_root_inverse had hz with hmiss | ⟨n, k, hn, hk, hk0, hkpos, hr, hl⟩
  · exact ⟨∅, empty_halfList (hmiss.mono fun t ht ⟨hp, _⟩ => hp.not_ge ht)⟩
  let root := fun s : ℝ => disp s ^ (1 / (n : ℝ))
  let T := k ∘ root
  have hdisp : Continuous disp := continuous_const.mul (continuous_id.sub continuous_const)
  have hdisp0 : disp r = 0 := by simp [disp]
  have hsign : ∀ᶠ s in side r σ, 0 < disp s := self_mem_nhdsWithin
  have ht_disp : Tendsto disp (side r σ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa only [hdisp0] using hdisp.tendsto r :
      Tendsto disp (𝓝 r) (𝓝 0)).mono_left nhdsWithin_le_nhds, hsign⟩
  have hrootc : Continuous root := hdisp.rpow_const fun _ => Or.inr (by positivity)
  have hroot0 : root r = 0 := by simp only [root, hdisp0, Real.zero_rpow (by positivity : (1 / (n : ℝ)) ≠ 0)]
  have hroot : Tendsto root (side r σ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hsign.mono fun s hs => Real.rpow_pos_of_pos hs _⟩
    exact (by simpa only [hroot0] using hrootc.tendsto r : Tendsto root (𝓝 r) (𝓝 0)).mono_left
      nhdsWithin_le_nhds
  have ht : Tendsto T (side r σ) (𝓝[>] 0) := hkpos.comp hroot
  have hPT : ∀ᶠ s in side r σ, P (T s) = s := by
    filter_upwards [ht_disp.eventually hr] with s hs
    change σ * (P (T s) - r) = σ * (s - r) at hs
    linarith only [mul_left_cancel₀ hσ hs]
  have hTP : ∀ᶠ t in 𝓝[>] (0 : ℝ), T (P t) = t := hl.mono fun _ h => h.2
  have hPt : Tendsto P (𝓝[>] (0 : ℝ)) (side r σ) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa only [hP0] using hP.continuousAt.tendsto :
      Tendsto P (𝓝 0) (𝓝 r)).mono_left nhdsWithin_le_nhds, hl.mono fun _ h => h.1⟩
  have hopen : IsOpen {s | 0 < disp s} := isOpen_lt continuous_const hdisp
  have hdiff : ∀ᶠ s in side r σ, DifferentiableAt ℝ T s := by
    filter_upwards [hsign,
      (hroot.mono_right nhdsWithin_le_nhds).eventually hk.eventually_analyticAt] with s hs hks
    exact hks.differentiableAt.comp s ((Real.differentiableAt_rpow_const_of_ne _ hs.ne').comp s
      (by dsimp [disp]; fun_prop))
  have hchain : ∀ᶠ s in side r σ, deriv P (T s) * deriv T s = 1 := by
    filter_upwards [hdiff, (ht.mono_right nhdsWithin_le_nhds).eventually hP.eventually_analyticAt,
      (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen hopen).mpr hPT] with s hTs hPs he
    have hleft := hPs.differentiableAt.hasDerivAt.comp s hTs.hasDerivAt
    exact hleft.unique ((hasDerivAt_id s).congr_of_eventuallyEq he)
  have hreg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv P t ≠ 0 := by
    filter_upwards [hTP, hPt.eventually hchain] with t htp hc
    rw [htp] at hc
    intro h
    simp [h] at hc
  rcases locally_fixed_right G (hreg.mp hG) with hg | hg
  · have hak : AnalyticAt ℝ (V ∘ k) 0 := (by simpa only [hk0] using hV :
        AnalyticAt ℝ V (k 0)).comp hk
    obtain ⟨F, hF⟩ := continuous_representative hak
    let v : C(ℝ, ℝ) := ⟨F ∘ root, F.continuous.comp hrootc⟩
    have heq : ∀ᶠ s in side r σ, v s = V (T s) :=
      (hroot.mono_right nhdsWithin_le_nhds).eventually hF
    refine ⟨{v}, ?_, ?_, ?_⟩
    · simpa only [Finset.mem_singleton, forall_eq] using
        (show RootGerm r σ v from ⟨n, hn, V ∘ k, hak, heq⟩)
    · filter_upwards [ht.eventually hg, ht.eventually hD, hPT, hchain, hdiff,
        (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen hopen).mpr heq] with s hgs hDs hPs hc hTs he
      simp only [Finset.mem_singleton, forall_eq]
      refine ⟨T s, hgs, hPs, he.self_of_nhds, ?_⟩
      have hd := (hDs.comp s hTs.hasDerivAt).congr_of_eventuallyEq he
      simpa only [mul_assoc, hc, mul_one] using hd
    · filter_upwards [hTP, hPt.eventually heq] with t htp he _ _
      exact ⟨v, Finset.mem_singleton_self _, he.trans (congrArg V htp)⟩
  · exact ⟨∅, empty_halfList (hg.mono fun _ h ⟨_, g⟩ => h g)⟩

/-- In an analytic one-parameter chart, retain the positive and negative chart
half-arcs that carry the selected degree. The critical-value derivative is supplied
as a multiple of the coupling derivative, so it descends on either coupling side. -/
theorem analytic_curve_action_germs {r σ : ℝ} (hσ : σ ≠ 0) {P V D : ℝ → ℝ} {G : ℝ → Prop}
    (hP : AnalyticAt ℝ P 0) (hP0 : P 0 = r) (hV : AnalyticAt ℝ V 0)
    (hD : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt V (D t * deriv P t) t)
    (hG : ∀ᶠ t in 𝓝 (0 : ℝ), deriv P t ≠ 0 → ∀ᶠ z in 𝓝 t, G z ↔ G t) :
    ∃ A : Finset C(ℝ, ℝ), (∀ v ∈ A, RootGerm r σ v) ∧
      (∀ᶠ s in side r σ, ∀ v ∈ A, ∃ t, G t ∧ P t = s ∧ v s = V t ∧
        HasDerivAt (⇑v) (D t) s) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 < σ * (P t - r) → G t → ∃ v ∈ A, v (P t) = V t := by
  classical
  obtain ⟨A, ha, har, hac⟩ := positive_halfList hσ hP hP0 hV
    (hD.filter_mono nhdsWithin_le_nhds) (hG.filter_mono nhdsWithin_le_nhds)
  let e := fun t : ℝ => -t
  have he (t : ℝ) : HasDerivAt e (-1) t := (hasDerivAt_id t).neg
  have he0 : e 0 = 0 := neg_zero
  have het : Tendsto e (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [he0] using (he 0).continuousAt.tendsto
  have hPa : AnalyticAt ℝ (P ∘ e) 0 :=
    (by simpa only [he0] using hP : AnalyticAt ℝ P (e 0)).comp analyticAt_id.neg
  have hVa : AnalyticAt ℝ (V ∘ e) 0 :=
    (by simpa only [he0] using hV : AnalyticAt ℝ V (e 0)).comp analyticAt_id.neg
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (P ∘ e) t = deriv P (e t) * (-1) := by
    filter_upwards [het.eventually hP.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasDerivAt.comp t (he t)).deriv
  have hd' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (V ∘ e) (D (e t) * deriv (P ∘ e) t) t := by
    filter_upwards [het.eventually hD, hdiff] with t ht hd
    simpa only [hd, mul_assoc] using ht.comp t (he t)
  have hg' : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (P ∘ e) t ≠ 0 → ∀ᶠ z in 𝓝 t, G (e z) ↔ G (e t) := by
    filter_upwards [het.eventually hG, hdiff] with t ht hd hr
    apply (he t).continuousAt.tendsto.eventually (ht _)
    intro h
    simp [hd, h] at hr
  obtain ⟨B, hb, hbr, hbc⟩ := positive_halfList hσ hPa (by simpa [e] using hP0) hVa
    (hd'.filter_mono nhdsWithin_le_nhds) (hg'.filter_mono nhdsWithin_le_nhds)
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_union.mp hv).elim (ha v) (hb v)
  · filter_upwards [har, hbr] with s har' hbr' v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact har' v hv
    · obtain ⟨t, ht⟩ := hbr' v hv
      exact ⟨e t, ht⟩
  · have hneg : Tendsto e (𝓝[<] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨het.mono_left nhdsWithin_le_nhds,
        (show ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 from self_mem_nhdsWithin).mono fun t ht => neg_pos.mpr ht⟩
    have hcov : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < σ * (P t - r) → G t →
        ∃ v ∈ A ∪ B, v (P t) = V t := by
      rw [← nhdsLT_sup_nhdsGT, eventually_sup]
      constructor
      · filter_upwards [hneg.eventually hbc] with t ht hs hg
        simp only [Function.comp_apply, e, neg_neg] at ht
        obtain ⟨v, hv, heq⟩ := ht hs hg
        exact ⟨v, Finset.mem_union_right _ hv, heq⟩
      · filter_upwards [hac] with t ht hs hg
        obtain ⟨v, hv, heq⟩ := ht hs hg
        exact ⟨v, Finset.mem_union_left _ hv, heq⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hcov] with t ht hs hg
    by_cases h : t = 0
    · simp [h, hP0] at hs
    · exact ht h hs hg

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
