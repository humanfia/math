import Submission.Obl.Clifford__prescribedLocalStep.Motion
import Submission.Obl.Clifford__continueProfile.Detect

/-! # Kernel detection at the prescribed graph -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph Submission.Lib.CliffordJets
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep
variable {H U V W : Profile} {f g k : Scalar} {t : ℝ} {p : Point}

open Submission.Lib.CliffordTransport (KernelTest)
open Submission.Obl.Clifford__continueProfile (Moves)

/-- The graph derivative agrees with the ambient response, even when
the ambient field is given only by its trace on the graph. -/
theorem response_trace (hf : SmoothOdd f) (hg : Shape g) (he : Prescribed f t g)
    (hv : Variation V) {z : Base} (hz : z ∈ core g) :
    deriv (fun s : ℝ => defect f (t + s*0) (g + s • (V ∘ chart g)) z) 0 =
      response f t (profile g) V (chart g z) := by
  let k := V ∘ chart g
  have hk : Trace g k := ⟨V,hv,fun _ _ => rfl⟩
  have hd := core_domain hz
  have hp := chart_ne hd
  have hs : 0 < (chart g z).2 := sub_pos.mpr hz.2
  have hq := regular hg _ hs.le hp (chart_zero hd)
  have hh := regular_near (profile_variation hg).1 hp
  have ha := initial hg he
  have hsk : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ k u :=
    ((core_open hg).eventually_mem hz).mono fun _ hu => trace_smooth hg hk hu
  have hu : ∀ᶠ y in 𝓝 (chart g z), ContDiffAt ℝ ∞ (vary k) y := by
    have h := (coord_smooth hp).continuousAt.tendsto
    rw [chart_coord hd] at h
    filter_upwards [h.eventually hsk,eventually_ne_nhds hp] with y hy hy'
    exact vary_smooth hy' hy
  have hR : response f t (profile g) V (chart g z) =
      response f t (profile g) (vary k) (chart g z) := by
    apply response_eq hf hp hh.self_of_nhds hq (chart_zero hd) (ha _ hs.le hp (chart_zero hd))
      (regular_near hv.1 hp).self_of_nhds hu.self_of_nhds
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with y hy hy'
    exact field_repr hv hy.le (point_ne hy) hy'
  let q (s : ℝ) := chart (g + s • k) z
  have h₀ : q 0 = chart g z := by simp [q]
  have hc : ∀ᶠ s : ℝ in 𝓝 0, (profile g + s • vary k) (q s) = 0 := by
    filter_upwards [perturbed_domain k hz] with s hs'
    rw [← profile_add]
    exact chart_zero hs'
  rw [hR,← moving_response hf hs hh hq (chart_zero hd) ha hu h₀ (chart_diff k hz) hc]
  apply EventuallyEq.deriv_eq
  filter_upwards [perturbed_domain k hz] with s hs'
  change defect f (t+s*0) (g+s • k) z = field f t (profile g+s • vary k) (chart (g+s • k) z)
  rw [← profile_add,field,force,chart_coord hs',norm_rad (chart_nonneg hs') (chart_mass hs'),
    residual_local (k := g+s • k) (hsk.mono fun _ hu' => hg.smooth.contDiffAt.add (hu'.const_smul s)) hs',
    Submission.Lib.CliffordGraph.defect,mul_zero,add_zero,div_one,mul_assoc]

theorem detects (hf : SmoothOdd f) (hg : Shape g) (he : Prescribed f t g)
    (hk : KernelTest f t g) (hv : Variation V) (hm : Moves (profile g) V) :
    ∃ p : Point, 0 < p.2 ∧ p ≠ 0 ∧ profile g p = 0 ∧
      ∀ q : ℝ → Point, q 0 = p → DifferentiableAt ℝ q 0 →
        (∀ᶠ s : ℝ in 𝓝 0, (profile g + s • V) (q s) = 0) →
          deriv (fun s : ℝ => field f t (profile g + s • V) (q s)) 0 ≠ 0 := by
  have h : ∃ z ∈ core g, response f t (profile g) V (chart g z) ≠ 0 := by
    by_contra! h
    have hl : Linearized f t g (V ∘ chart g) 0 :=
      fun _ hz => (response_trace hf hg he hv hz).trans (h _ hz)
    obtain ⟨p,hs,hp,hz,hn⟩ := hm
    have hu := hk _ ⟨V,hv,fun _ _ => rfl⟩ hl _ (represent hs hp hz).1
    apply hn
    rw [field_repr hv hs hp hz,vary,Function.comp_apply,hu,mul_zero]
  obtain ⟨z,hz,hn⟩ := h
  have hd := core_domain hz
  have hs : 0 < (chart g z).2 := sub_pos.mpr hz.2
  have hp := chart_ne hd
  have hq := regular hg _ hs.le hp (chart_zero hd)
  refine ⟨chart g z,hs,hp,chart_zero hd,?_⟩
  intro q h0 hdq hc
  rw [moving_response hf hs (regular_near (profile_variation hg).1 hp) hq (chart_zero hd)
    (initial hg he) (regular_near hv.1 hp) h0 hdq hc]
  exact hn

end Submission.Obl.Clifford__prescribedLocalStep
