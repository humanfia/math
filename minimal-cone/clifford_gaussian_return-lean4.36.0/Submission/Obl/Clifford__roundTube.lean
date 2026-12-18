import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Lib.CliffordRound
import Submission.Obl.Clifford__roundTube.Normalize
import Submission.Obl.Clifford__interiorJetBounds.Height

/-!
# Equivariant disk coordinates and the dilated transverse tube

The equivariant flattening gives a single disk chart. The bounds on the
transverse derivative and the inverse both hold on uniform intervals about
zero, so the same chart and inverse work for all sufficiently small widths.
-/

open CliffordGaussianReturn hiding disk
open Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGauge Submission.Lib.CliffordRound
open Submission.Obl.Clifford__interiorJetBounds
open Submission.Obl.Clifford__radialParametrizations (dotSmooth invertible inverseCompact)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__roundTube

variable {H : Profile}

/-- Continuity of the derivative along a tube fiber, also varying its base point. -/
theorem transverse_cont (hh : Admissible H) {q : Point} (hq : q ∈ Frame.base H) :
    ContinuousAt (fun z : Point × ℝ => deriv (fun s => H (tube H z.1 s)) z.2) (q,0) := by
  have hs := (Coordinates.smooth_Hmap hh).filter_mono
    (nhds_le_nhdsSet (show (q,0) ∈ Coordinates.base0 H from ⟨hq,rfl⟩))
  have hc := ((deriv_smooth hs.self_of_nhds).continuousAt.clm_apply
    (continuousAt_const (y := ((0,1) : Point × ℝ)))).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [hs] with z hz
  have h := (hz.differentiableAt (by simp)).hasFDerivAt.snd
  exact (h.comp_hasDerivAt (f := fun s => (z.1,s)) z.2
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv

theorem transverse_bound (hh : Admissible H) (ht : Transverse H) :
    ∃ c > (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ), ∀ q ∈ Frame.base H,
      c ≤ deriv (fun s => H (tube H q s)) r := by
  have h : ∀ᶠ u in 𝓝 ((0:ℝ),(0:ℝ)), ∀ q ∈ Frame.base H,
      u.1 ≤ deriv (fun s => H (tube H q s)) u.2 := by
    apply Submission.Obl.Clifford__radialParametrizations.tube (Frame.compact_base hh)
    intro q hq
    have hu := tendsto_fst (f := 𝓝 ((0:ℝ),(0:ℝ))) (g := 𝓝 q)
    have hv := (tendsto_snd (f := 𝓝 ((0:ℝ),(0:ℝ))) (g := 𝓝 q)).prodMk_nhds hu.snd_nhds
    have hd := (transverse_cont hh hq).tendsto.comp hv
    exact (hu.fst_nhds.eventually_lt hd (Frame.deriv_pos hh ht hq)).mono fun _ e => e.le
  rw [nhds_prod_eq] at h
  exact ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    (h.curry.filter_mono nhdsWithin_le_nhds)).exists

end Submission.Obl.Clifford__roundTube

open Submission.Obl.Clifford__roundTube
open Submission.Obl.Clifford__radialParametrizations (inc)

theorem Submission.Clifford.roundTube : ∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∃ J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X, Submission.Lib.CliffordRound.TubeChart H δ J := by
  intro H hh ht
  obtain ⟨F,G,h,he⟩ := flatten hh ht
  have hj : SectionChart H (G ∘ inc) :=
    ⟨fun _ hy => chart_smooth h.pair hy,chart_bij h,fun _ hy => chart_rank h.pair hy⟩
  obtain ⟨g,hg⟩ := scale_inverse hh ht hj
  obtain ⟨c,hc,hd⟩ := transverse_bound hh ht
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (hg.and hd)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with δ hδ hδε
  have small {r : ℝ} (hr : |r| < δ) : r ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hr.trans hδε
  refine ⟨G ∘ inc,hδ,hj.smooth,hj.bij,fun _ hy _ hz => chart_blocks h.pair he hy hz,
    fun _ hy => chart_swap (inverse_equivariant h.pair he) hy,⟨c,hc,?_⟩,⟨g,?_⟩⟩
  · exact fun _ hy _ hr => (hu (small hr)).2 _ (hj.bij.mapsTo hy)
  · exact fun _ hy _ hr => (hu (small hr)).1 _ hy
