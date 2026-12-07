import Mathlib

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence

variable {A E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Filter A} [NeBot L]

/-- Locally uniform limits of all derivatives are the derivatives of the pointwise limit. -/
theorem uniform_jet_limit {f : A → E → F} {g : E → F} {U : Set E}
    (hU : IsOpen U)
    (hs : ∀ᶠ a in L, ∀ x ∈ U, ContDiffAt ℝ ∞ (f a) x)
    (hc : ∀ k : ℕ, ∃ G, TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (f a)) G L U)
    (hp : ∀ x ∈ U, Tendsto (fun a => f a x) L (𝓝 (g x))) :
    ∀ k : ℕ, TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (f a))
      (iteratedFDeriv ℝ k g) L U := by
  intro k
  induction k with
  | zero =>
      obtain ⟨G, hG⟩ := hc 0
      apply hG.congr_right
      intro x hx
      apply tendsto_nhds_unique (hG.tendsto_at hx)
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp (hp x hx))
  | succ k ih =>
      obtain ⟨G, hG⟩ := hc (k + 1)
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
      have hG' := e.isometry.uniformContinuous.comp_tendstoUniformlyOn hG
      have heq : ∀ x ∈ U, G x = iteratedFDeriv ℝ (k + 1) g x := by
        intro x hx
        have hd : HasFDerivAt (iteratedFDeriv ℝ k g) (e (G x)) x := by
          apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun a => iteratedFDeriv ℝ k (f a))
            (hG'.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (hU.mem_nhds hx)))
          · filter_upwards [hs.prod_mk (hU.mem_nhds hx)] with p hp
            have hd := ((hp.1 p.2 hp.2).iteratedFDeriv_right (i := k) (m := ∞) (by simp)).differentiableAt
              (by simp : (∞ : WithTop ℕ∞) ≠ 0)
            simpa only [e, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
              LinearIsometryEquiv.apply_symm_apply] using hd.hasFDerivAt
          · filter_upwards [hU.mem_nhds hx] with y hy using ih.tendsto_at hy
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd.fderiv]
        exact (e.symm_apply_apply (G x)).symm
      exact hG.congr_right heq

end Submission.Obl.SphereFlow__ThreeD__limit_curvature_convergence
