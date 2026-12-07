import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_fatou_petal_enlargement.Basic
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

namespace Submission.Obl.antiquadratic_fatou_petal_enlargement

open Set Filter Topology Complex
open scoped ComplexConjugate

noncomputable section

lemma extend_one_step {U : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    {a b p : OpenPartialHomeomorph ℂ ℂ} {R : ℝ}
    (hc : DiscCover U T v a b) (hp : Petal U T R p) (hv : v ∉ p.source) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ, Petal U T (R - 1 / 2) q ∧ Extends p q := by
  have hshift (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) :
      conj t + (1 / 2 : ℂ) ∈ p.target := by
    rw [hp.target]
    change R < (conj t + (1 / 2 : ℂ)).re
    norm_num only [add_re, conj_re, div_ofNat_re, one_re]
    change R - 1 / 2 < t.re at ht
    linarith
  have hsub : HalfPlane R ⊆ HalfPlane (R - 1 / 2) := halfPlane_mono (by linarith)
  let k : ℂ → ℂ := fun t => b (p.symm (t + (1 / 2 : ℂ)))
  let f : ℂ → ℂ := fun t => conj (k (conj t))
  have hka (t : ℂ) (ht : t + (1 / 2 : ℂ) ∈ p.target) : AnalyticAt ℂ k t := by
    have hu : p.symm (t + (1 / 2 : ℂ)) ∈ b.source := by
      rw [hc.b_source]
      exact hp.sub (p.map_target ht)
    have hshiftA : AnalyticAt ℂ (fun z : ℂ => z + (1 / 2 : ℂ)) t :=
      analyticAt_id.add analyticAt_const
    have hpinvA : AnalyticAt ℂ (fun z : ℂ => p.symm (z + (1 / 2 : ℂ))) t :=
      (hp.analytic_symm _ ht).comp (f := fun z : ℂ => z + (1 / 2 : ℂ)) hshiftA
    exact (hc.b_analytic _ hu).comp (f := fun z : ℂ => p.symm (z + (1 / 2 : ℂ))) hpinvA
  have hfa : AnalyticOnNhd ℂ f (HalfPlane (R - 1 / 2)) := fun t ht =>
    analytic_reflected (hka (conj t) (hshift t ht))
  have hfd (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) : deriv f t ≠ 0 := by
    have ht' := hshift t ht
    have hu : p.symm (conj t + (1 / 2 : ℂ)) ∈ b.source := by
      rw [hc.b_source]
      exact hp.sub (p.map_target ht')
    have hkd : HasDerivAt k
        (deriv (fun w => b w) (p.symm (conj t + (1 / 2 : ℂ))) *
          deriv (fun w => p.symm w) (conj t + (1 / 2 : ℂ))) (conj t) := by
      have h1 : HasDerivAt (fun z : ℂ => z + (1 / 2 : ℂ)) 1 (conj t) := by
        simpa using (hasDerivAt_id (conj t)).add_const (1 / 2 : ℂ)
      have h2 : HasDerivAt (fun w => p.symm w)
          (deriv (fun w => p.symm w) (conj t + (1 / 2 : ℂ))) (conj t + (1 / 2 : ℂ)) :=
        (hp.analytic_symm (conj t + (1 / 2 : ℂ)) ht').differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun w => b w)
          (deriv (fun w => b w) (p.symm (conj t + (1 / 2 : ℂ))))
          (p.symm (conj t + (1 / 2 : ℂ))) :=
        (hc.b_analytic (p.symm (conj t + (1 / 2 : ℂ))) hu).differentiableAt.hasDerivAt
      have h4 : HasDerivAt (fun z : ℂ => p.symm (z + (1 / 2 : ℂ)))
          (deriv (fun w => p.symm w) (conj t + (1 / 2 : ℂ)) * 1) (conj t) :=
        HasDerivAt.comp (h₂ := fun w => p.symm w) (h := fun z : ℂ => z + (1 / 2 : ℂ))
          (conj t) h2 h1
      have h5 : HasDerivAt (fun z : ℂ => b (p.symm (z + (1 / 2 : ℂ))))
          (deriv (fun w => b w) (p.symm (conj t + (1 / 2 : ℂ))) *
            (deriv (fun w => p.symm w) (conj t + (1 / 2 : ℂ)) * 1)) (conj t) :=
        HasDerivAt.comp (h₂ := fun w => b w) (h := fun z : ℂ => p.symm (z + (1 / 2 : ℂ)))
          (conj t) h3 h4
      rw [mul_one] at h5
      exact h5
    have hzero : deriv k (conj t) ≠ 0 := by
      rw [hkd.deriv]
      exact mul_ne_zero (chart_deriv_ne_zero b hc.b_analytic hc.b_analytic_symm hu)
        (chart_deriv_ne_zero p.symm hp.analytic_symm hp.analytic ht')
    change deriv (conj ∘ k ∘ conj) t ≠ 0
    simpa only [deriv_conj_conj, Function.comp_apply, map_ne_zero] using hzero
  have hf0 (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) : f t ≠ 0 := by
    intro he
    have ht' := hshift t ht
    have hu := hp.sub (p.map_target ht')
    have he' : b (p.symm (conj t + (1 / 2 : ℂ))) = b v := by
      simpa [f, k, hc.value] using congrArg conj he
    have heq : p.symm (conj t + (1 / 2 : ℂ)) = v :=
      b.injOn (hc.b_source ▸ hu) (hc.b_source ▸ hc.mem) he'
    exact hv (heq ▸ p.map_target ht')
  have hfnorm (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) : ‖f t‖ < 1 := by
    have hu : p.symm (conj t + (1 / 2 : ℂ)) ∈ b.source := by
      rw [hc.b_source]
      exact hp.sub (p.map_target (hshift t ht))
    have hm := b.map_source hu
    rw [hc.b_target, mem_ball_zero_iff] at hm
    simpa [f, k] using hm
  let l : ℂ → ℂ := fun t => a (p.symm t)
  have hla : AnalyticOnNhd ℂ l (HalfPlane R) := by
    intro t ht
    have ht' : t ∈ p.target := hp.target ▸ ht
    exact (hc.a_analytic _ (hc.a_source ▸ hp.sub (p.map_target ht'))).comp
      (hp.analytic_symm _ ht')
  have hTpinv (t : ℂ) (ht : t ∈ HalfPlane R) :
      T (p.symm t) = p.symm (conj t + (1 / 2 : ℂ)) := by
    have ht' : t ∈ p.target := hp.target ▸ ht
    have hw := p.map_target ht'
    have he : p (T (p.symm t)) = conj t + (1 / 2 : ℂ) := by
      rw [hp.coord _ hw, p.right_inv ht']
    rw [← he, p.left_inv (hp.maps hw)]
  have hl2 (t : ℂ) (ht : t ∈ HalfPlane R) : l t ^ 2 = f t := by
    have he := congrArg conj (hc.coord (p.symm t)
      (hp.sub (p.map_target (hp.target ▸ ht))))
    simpa [f, k, l, hTpinv t ht] using he.symm
  obtain ⟨s, hsa, hs2, hseq, hsd⟩ := analytic_sqrt_extending
    (halfPlane_open (R - 1 / 2)) (halfPlane_simplyConnected (R - 1 / 2)) hsub
    (halfPlane_convex R).isPreconnected hfa hf0 hla hl2
  have hsdisc (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) : s t ∈ a.target := by
    rw [hc.a_target, mem_ball_zero_iff]
    have h2 : ‖s t‖ ^ 2 < 1 := by rw [← norm_pow, hs2 t]; exact hfnorm t ht
    nlinarith [norm_nonneg (s t)]
  let g : ℂ → ℂ := fun t => a.symm (s t)
  have hga : AnalyticOnNhd ℂ g (HalfPlane (R - 1 / 2)) := fun t ht =>
    (hc.a_analytic_symm _ (hsdisc t ht)).comp (hsa t ht)
  have hgu (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) : g t ∈ U := by
    rw [← hc.a_source]
    exact a.map_target (hsdisc t ht)
  have hgT (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) :
      T (g t) = p.symm (conj t + (1 / 2 : ℂ)) := by
    apply b.injOn
      (hc.b_source ▸ hc.maps (hgu t ht))
      (hc.b_source ▸ hp.sub (p.map_target (hshift t ht)))
    calc
      b (T (g t)) = conj (s t) ^ 2 := by
        rw [hc.coord _ (hgu t ht)]
        congr 2
        exact a.right_inv (hsdisc t ht)
      _ = conj (s t ^ 2) := (map_pow _ _ _).symm
      _ = b (p.symm (conj t + (1 / 2 : ℂ))) := by rw [hs2 t]; simp [f, k]
  have hgi : InjOn g (HalfPlane (R - 1 / 2)) := by
    intro t ht u hu he
    have he' := congrArg (fun w => p (T w)) he
    rw [hgT t ht, hgT u hu, p.right_inv (hshift t ht),
      p.right_inv (hshift u hu)] at he'
    have hj : conj t = conj u := add_right_cancel he'
    simpa only [conj_conj] using congrArg conj hj
  have hgd (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) : deriv g t ≠ 0 := by
    rw [show g = (fun w => a.symm w) ∘ s from rfl,
      deriv_comp t (hc.a_analytic_symm _ (hsdisc t ht)).differentiableAt
        (hsa t ht).differentiableAt]
    exact mul_ne_zero
      (chart_deriv_ne_zero a.symm hc.a_analytic_symm hc.a_analytic (hsdisc t ht))
      (hsd t ht (hfd t ht))
  have hgagree (t : ℂ) (ht : t ∈ HalfPlane R) : g t = p.symm t := by
    change a.symm (s t) = p.symm t
    rw [hseq ht]
    exact a.left_inv (hc.a_source ▸ hp.sub (p.map_target (hp.target ▸ ht)))
  obtain ⟨e, hes, het, hef, hea, heai⟩ := exists_chart_of_analytic_injective
    (halfPlane_open (R - 1 / 2)) hga hgi hgd
  have heinv (t : ℂ) (ht : t ∈ HalfPlane (R - 1 / 2)) : e.symm (g t) = t := by
    rw [← hef t]
    exact e.left_inv (hes ▸ ht)
  have hPsub : p.source ⊆ e.symm.source := by
    intro w hw
    change w ∈ e.target
    rw [het]
    have ht : p w ∈ HalfPlane R := hp.target ▸ p.map_source hw
    exact ⟨p w, hsub ht, (hgagree _ ht).trans (p.left_inv hw)⟩
  have hEq : EqOn (fun w => e.symm w) (fun w => p w) p.source := by
    intro w hw
    have ht : p w ∈ HalfPlane R := hp.target ▸ p.map_source hw
    have hg : g (p w) = w := (hgagree _ ht).trans (p.left_inv hw)
    change e.symm w = p w
    calc
      e.symm w = e.symm (g (p w)) := congrArg e.symm hg.symm
      _ = p w := heinv _ (hsub ht)
  refine ⟨e.symm, ?_, ⟨hPsub, hEq⟩⟩
  have hTs : MapsTo T e.symm.source p.source := by
    rintro w hw
    change w ∈ e.target at hw
    rw [het] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    rw [hgT t ht]
    exact p.map_target (hshift t ht)
  refine ⟨?_, hes, heai, hea, hTs.mono_right hPsub, ?_⟩
  · rintro w hw
    change w ∈ e.target at hw
    rw [het] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    exact hgu t ht
  · intro w hw
    change w ∈ e.target at hw
    rw [het] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    rw [heinv t ht]
    calc
      e.symm (T (g t)) = p (T (g t)) :=
        hEq (hTs (by
          change g t ∈ e.target
          rw [het]
          exact mem_image_of_mem g ht))
      _ = conj t + (1 / 2 : ℂ) := by rw [hgT t ht, p.right_inv (hshift t ht)]

end
end Submission.Obl.antiquadratic_fatou_petal_enlargement
