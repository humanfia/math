import Submission.Lib.CliffordGraph.Basic

/-! # Jacobi fields on the graph -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Submission.Lib.CliffordPolynomial (jacobi)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGraph

variable {H V K : Profile} {g k : Scalar} {z : Base} {p : Point}

theorem trace_odd (hg : Shape g) (hk : Trace g k) (hz : z ∈ domain g) : k (turn z) = -k z := by
  obtain ⟨V,hv,h⟩ := hk
  have ht : turn z ∈ domain g := by
    refine ⟨?_,?_⟩
    · rw [hg.odd,abs_neg]
      exact hz.1
    · simpa only [turn,neg_sq] using hz.2
  rw [h _ ht,h _ hz,chart_turn hg,hv.2.2.2 _ _ (chart_nonneg hz)]

theorem trace_continuous (hg : Shape g) (hk : Trace g k) : ContinuousOn k (domain g) := by
  obtain ⟨V,hv,h⟩ := hk
  exact ContinuousOn.congr (f := V ∘ chart g) (fun z hz =>
    (((regular_near hv.1 (chart_ne hz)).self_of_nhds.continuousAt.comp
      (chart_cont hg).continuousAt).continuousWithinAt)) h

theorem trace_smooth (hg : Shape g) (hk : Trace g k) (hz : z ∈ core g) :
    ContDiffAt ℝ ∞ k z := by
  obtain ⟨V,hv,h⟩ := hk
  have hf := (regular_near hv.1 (chart_ne (core_domain hz))).self_of_nhds
  apply (hf.comp z (chart_smooth hg hz)).congr_of_eventuallyEq
  have ha := hg.smooth.continuous.continuousAt.abs.eventually_lt continuousAt_fst hz.1
  have hb : Continuous (fun q : Base => q.1 + q.2^2) := by fun_prop
  filter_upwards [ha,hb.continuousAt.eventually (gt_mem_nhds hz.2)] with q hq he
  exact h _ ⟨hq.le,he.le⟩

/-- The value of a Jacobi field on a solution only uses its restriction
to the level. Compare it in both directions with any other extension. -/
theorem linear_le_of_restriction (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    (hr : 0 < Q H p) (he : equation 0 H p = 0)
    (hv : ContDiffAt ℝ ∞ V p) (hk : ContDiffAt ℝ ∞ K p)
    (heq : ∀ᶠ q in 𝓝 p, H q = 0 → V q = K q) : linear H V p ≤ linear H K p := by
  have h : ContDiffAt ℝ ∞ (V + (-1:ℝ) • K) p := hv.add (hk.const_smul (-1:ℝ))
  have hm : ∀ᶠ q in 𝓝 p, H q = 0 → (V + (-1:ℝ) • K) q ≤ (V + (-1:ℝ) • K) p := by
    filter_upwards [heq] with q hq hq'
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hq hq',heq.self_of_nhds hz,
      neg_one_mul,add_neg_cancel,le_refl]
  have hn := linear_nonpos hh hz hr he h hm
  rw [linear_add_smul H hv hk,neg_one_mul,← sub_eq_add_neg] at hn
  exact sub_nonpos.mp hn

theorem jacobi_restrict (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    (hr : 0 < Q H p) (he : equation 0 H p = 0)
    (hv : ContDiffAt ℝ ∞ V p) (hk : ContDiffAt ℝ ∞ K p)
    (heq : ∀ᶠ q in 𝓝 p, H q = 0 → V q = K q) : jacobi H V p = jacobi H K p := by
  have h₁ := linear_le_of_restriction hh hz hr he hv hk heq
  have h₂ := linear_le_of_restriction hh hz hr he hk hv (heq.mono fun _ h e => (h e).symm)
  delta jacobi
  rw [h₁.antisymm h₂,heq.self_of_nhds hz]

theorem pull_kernel (hg : Shape g) (hr : Regular (profile g)) (he : Equation g)
    (hv : Variation V) (hz : z ∈ core g) :
    jacobi (profile g) (vary (V ∘ chart g)) (chart g z) = jacobi (profile g) V (chart g z) := by
  have hd := core_domain hz
  have hp := chart_ne hd
  have hs : 0 < (chart g z).2 := sub_pos.mpr hz.2
  have hk : ContDiffAt ℝ ∞ (V ∘ chart g) (coord (chart g z)) := by
    rw [chart_coord hd]
    exact trace_smooth hg (k := V ∘ chart g) ⟨V,hv,fun _ _ => rfl⟩ hz
  apply jacobi_restrict (profile_smooth hp hg.smooth) (chart_zero hd)
    (hr _ hs.le hp (chart_zero hd)) (he _ hd) (vary_smooth hp hk)
    (regular_near hv.1 hp).self_of_nhds
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with y hy hy'
  exact (field_repr hv hy.le (point_ne hy) hy').symm

theorem nondegenerate (hg : Shape g) (hr : Regular (profile g))
    (he : Equation g) (hn : Spectral g) : Nondegenerate (profile g) := by
  intro V hv hj p hs hp hz
  have hk : Trace g (V ∘ chart g) := ⟨V,hv,fun _ _ => rfl⟩
  have hzero : ∀ z ∈ domain g, (V ∘ chart g) z = 0 := by
    apply hn _ hk
    intro z h
    rw [pull_kernel hg hr he hv h]
    have hd := core_domain h
    have hne := chart_ne hd
    have hJ := hj _ (chart_nonneg hd) hne (chart_zero hd)
    rw [deriv_equation (profile_smooth hne hg.smooth) (regular_near hv.1 hne).self_of_nhds] at hJ
    exact sub_eq_zero.mpr hJ
  rw [field_repr hv hs hp hz,vary,hzero _ (represent hs hp hz).1,mul_zero]
