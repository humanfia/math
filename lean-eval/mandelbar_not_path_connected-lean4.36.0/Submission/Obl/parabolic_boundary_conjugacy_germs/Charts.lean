import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_boundary_conjugacy_germs.Dynamics

namespace Submission.Obl.parabolic_boundary_conjugacy_germs

open Set Function Filter Topology

lemma exists_analytic_chart {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hf' : deriv f x ≠ 0) :
    ∃ p : OpenPartialHomeomorph ℂ ℂ, x ∈ p.source ∧
      AnalyticOnNhd ℂ (fun w => p w) p.source ∧
      AnalyticOnNhd ℂ (fun w => p.symm w) p.target ∧ (p : ℂ → ℂ) = f := by
  let p := (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hf').toOpenPartialHomeomorph f
  have hp : (p : ℂ → ℂ) = f := rfl
  have hx : x ∈ p.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hi : AnalyticAt ℂ (fun w => p.symm w) (p x) := hf.analyticAt_localInverse hf'
  have hev : ∀ᶠ w in 𝓝 x, AnalyticAt ℂ f w ∧ AnalyticAt ℂ (fun u => p.symm u) (p w) :=
    hf.eventually_analyticAt.and ((p.continuousAt hx).eventually hi.eventually_analyticAt)
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.mp hev
  refine ⟨p.restr S, ?_, ?_, ?_, hp⟩
  · rw [OpenPartialHomeomorph.restr_source, hSo.interior_eq]
    exact ⟨hx, hxS⟩
  · intro w hw
    exact (hS w (interior_subset hw.2)).1
  · intro w hw
    have hwi : p.symm w ∈ S := interior_subset hw.2
    have h := (hS (p.symm w) hwi).2
    rwa [p.right_inv hw.1] at h

lemma analytic_chart_trans {p q : OpenPartialHomeomorph ℂ ℂ}
    (hp : AnalyticOnNhd ℂ (fun w => p w) p.source)
    (hq : AnalyticOnNhd ℂ (fun w => q w) q.source) :
    AnalyticOnNhd ℂ (fun w => (p.trans q) w) (p.trans q).source := by
  intro w hw
  exact (hq _ hw.2).comp (hp _ hw.1)

lemma analytic_chart_trans_symm {p q : OpenPartialHomeomorph ℂ ℂ}
    (hp : AnalyticOnNhd ℂ (fun w => p.symm w) p.target)
    (hq : AnalyticOnNhd ℂ (fun w => q.symm w) q.target) :
    AnalyticOnNhd ℂ (fun w => (p.trans q).symm w) (p.trans q).target := by
  intro w hw
  exact (hp _ hw.2).comp (hq _ hw.1)

lemma analytic_chart_restr {p : OpenPartialHomeomorph ℂ ℂ} {S : Set ℂ}
    (hp : AnalyticOnNhd ℂ (fun w => p w) p.source) :
    AnalyticOnNhd ℂ (fun w => (p.restr S) w) (p.restr S).source := by
  exact hp.mono inter_subset_left

lemma analytic_chart_restr_symm {p : OpenPartialHomeomorph ℂ ℂ} {S : Set ℂ}
    (hp : AnalyticOnNhd ℂ (fun w => p.symm w) p.target) :
    AnalyticOnNhd ℂ (fun w => (p.restr S).symm w) (p.restr S).target := by
  exact hp.mono inter_subset_left

lemma map_frontier_of_bijOn_closure {U V : Set ℂ} {b e : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hb : BijOn b (closure U) (closure V))
    (he : e '' U = V) (hbe : EqOn b e U) : MapsTo b (frontier U) (frontier V) := by
  intro y hy
  rw [hV.frontier_eq]
  refine ⟨hb.mapsTo hy.1, ?_⟩
  intro hby
  obtain ⟨w, hw, hew⟩ := he ▸ hby
  have hbwy : b w = b y := (hbe hw).trans hew
  have hwy : w = y := hb.injOn (subset_closure hw) hy.1 hbwy
  apply hy.2
  rw [hU.interior_eq]
  exact hwy ▸ hw

end Submission.Obl.parabolic_boundary_conjugacy_germs
