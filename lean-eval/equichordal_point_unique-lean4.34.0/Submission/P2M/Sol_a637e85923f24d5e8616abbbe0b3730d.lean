import Submission.P2M.Context_2ca400d65e9b4979bec6d4d3948b820f
import Submission.Theorems.Thm_Geometry_Equichordal_exists_analytic_openPartialHomeomorph
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inverse
                                                                              
                                      
                                                         
                                              

open Geometry.Equichordal
open Topology Filter Metric Set

private theorem analyticAt_exists_nth_root
    {u : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hu : AnalyticAt ℂ u a) (hu0 : u a ≠ 0) (hn : n ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v a ∧ v a ≠ 0 ∧
      ∀ z, v z ^ n = u z := by
  let c : ℂ := u a ^ ((n : ℂ)⁻¹)
  let v : ℂ → ℂ := fun z => c * (u z / u a) ^ ((n : ℂ)⁻¹)
  have hc : c ^ n = u a := Complex.cpow_nat_inv_pow _ hn
  have hv : AnalyticAt ℂ v a := by
    apply analyticAt_const.mul
    exact hu.div_const.cpow analyticAt_const (by simp [hu0])
  have hpow : ∀ z, v z ^ n = u z := by
    intro z
    dsimp only [v]
    rw [mul_pow, hc, Complex.cpow_nat_inv_pow _ hn]
    exact mul_div_cancel₀ (u z) hu0
  have hv0 : v a ≠ 0 := by
    intro hz
    apply hu0
    rw [← hpow a, hz, zero_pow hn]
  exact ⟨v, hv, hv0, hpow⟩

theorem _root_.P2M_Sol_a637e85923f24d5e8616abbbe0b3730d.solution (f : ℂ → ℂ) (a : ℂ)
    (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ n : ℕ, 0 < n ∧
      analyticOrderAt (fun z => f z - f a) a = (n : ℕ∞) ∧
      ∃ e : OpenPartialHomeomorph ℂ ℂ,
        a ∈ e.source ∧ e.source ⊆ V ∧ e a = 0 ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        ∀ z ∈ e.source, f z = f a + e z ^ n := by
  have hfsub : AnalyticAt ℂ (fun z => f z - f a) a := hf.sub analyticAt_const
  have hnotzero : ¬ ∀ᶠ z in 𝓝 a, f z - f a = 0 := by
    simpa only [sub_eq_zero] using hnonconst
  obtain ⟨n, u, hu, hu0, hfactor⟩ :=
    hfsub.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnotzero
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    apply hu0
    simpa only [hn0, pow_zero, one_smul, sub_self] using
      hfactor.self_of_nhds.symm
  have horder : analyticOrderAt (fun z => f z - f a) a = (n : ℕ∞) :=
    hfsub.analyticOrderAt_eq_natCast.mpr ⟨u, hu, hu0, hfactor⟩
  obtain ⟨v, hv, hv0, hvpow⟩ := analyticAt_exists_nth_root hu hu0 hn.ne'
  let H : ℂ → ℂ := fun z => (z - a) * v z
  have hH : AnalyticAt ℂ H a := (analyticAt_id.sub analyticAt_const).mul hv
  have hH0 : H a = 0 := by simp [H]
  have hHderiv : HasDerivAt H (v a) a := by
    convert! ((hasDerivAt_id a).sub_const a).mul
      hv.differentiableAt.hasDerivAt using 1 <;> simp [H]
  have heq : ∀ᶠ z in 𝓝 a, f z = f a + H z ^ n := by
    filter_upwards [hfactor] with z hz
    dsimp only [H]
    rw [mul_pow, hvpow]
    have hz' : f z - f a = (z - a) ^ n * u z := by
      simpa only [smul_eq_mul] using hz
    exact (sub_eq_iff_eq_add.mp hz').trans (add_comm _ _)
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (hH.eventually_analyticAt.and (heq.and hV))
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (v a) hv0)
  obtain ⟨e, hae, hesource, heH, hean, heinv⟩ :=
    exists_analytic_openPartialHomeomorph H (ball a r) isOpen_ball
      (fun z hz => (hball hz).1) a (mem_ball_self hr) L
      (hHderiv.hasFDerivAt_equiv hv0)
  refine ⟨n, hn, horder, e, hae, ?_, ?_, hean, heinv, ?_⟩
  · intro z hz
    exact (hball (hesource hz)).2.2
  · change (e : ℂ → ℂ) a = 0
    rw [heH, hH0]
  · intro z hz
    change f z = f a + (e : ℂ → ℂ) z ^ n
    rw [heH]
    exact (hball (hesource hz)).2.1

