import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FamilySampling

open LeanEval.KnotTheory Function Set Metric Filter
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Joint continuity of the loop and its nonvanishing angular derivative
supplies a fixed strictly increasing linear projection locally in space
and time. No regularity in the time direction is needed. -/
theorem projectedFamily_of_regular {F v : unitInterval → ℝ → R3}
    (cF : Continuous (uncurry F)) (cv : Continuous (uncurry v))
    (hd : ∀ t s, HasDerivAt (F t) (v t s) s) (nv : ∀ t s, v t s ≠ 0)
    (periodic : ∀ t, Periodic (F t) period) (simple : ∀ t, InjOn (F t) (Ico 0 period)) :
    ProjectedFamily F := by
  refine ⟨cF,periodic,simple,?_⟩
  intro t s
  let L := innerSL ℝ (v t s)
  have pos : 0 < L (v t s) := real_inner_self_pos.mpr (nv t s)
  have openSet := isOpen_lt (continuous_const (y := (0:ℝ))) (L.continuous.comp cv)
  have near : {p : unitInterval × ℝ | 0 < L (v p.1 p.2)} ∈ 𝓝 (t,s) := openSet.mem_nhds pos
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨r,hr,ballV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨L,r,hr,?_⟩
  filter_upwards [hU] with u hu
  apply strictMonoOn_of_deriv_pos (convex_ball ..) (L.continuous.comp (cF.uncurry_left u)).continuousOn
  intro z hz
  rw [(L.hasFDerivAt.comp_hasDerivAt z (hd u z)).deriv]
  exact sub (a := (u,z)) ⟨hu,ballV (interior_subset hz)⟩

/-- Applying a smooth ambient isotopy to a smooth knot gives projection
intervals stable under small changes of time. This uses the nonzero spatial
derivative and joint smoothness of the isotopy and its inverse. -/
theorem smooth_ambient_projected (J : Knot) (H : AmbientIsotopy) :
    ProjectedFamily (fun t s => H.H (t:ℝ) (J.curve s)) := by
  let G (p : ℝ × ℝ) := H.H p.1 (J.curve p.2)
  have hG : ContDiff ℝ ∞ G :=
    H.smooth.comp (contDiff_fst.prodMk (J.smooth.comp contDiff_snd))
  let v (p : ℝ × ℝ) := fderiv ℝ G p (0,1)
  have cv : Continuous v := (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd (t s : ℝ) : HasDerivAt (fun z => H.H t (J.curve z)) (v (t,s)) s := by
    have hparam : HasDerivAt (fun z : ℝ => (t,z)) (0,1) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    exact (hG.differentiable (by simp) (t,s)).hasFDerivAt.comp_hasDerivAt s hparam
  have hv (t s : ℝ) : v (t,s) ≠ 0 := by
    intro hz
    have hi : ContDiff ℝ ∞ (H.Hinv t) :=
      H.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have he := (hi.differentiable (by simp) (H.H t (J.curve s))).hasFDerivAt.comp_hasDerivAt s (hd t s)
    have hq : H.Hinv t ∘ (fun z => H.H t (J.curve z)) = J.curve :=
      funext fun z => H.inv_left t _
    rw [hq,hz,map_zero] at he
    exact J.immersion s he.deriv
  let E (p : unitInterval × ℝ) := ((p.1:ℝ),p.2)
  have hE : Continuous E := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact projectedFamily_of_regular (v := fun t s => v ((t:ℝ),s)) (hG.continuous.comp hE) (cv.comp hE)
    (fun t s => hd t s) (fun t s => hv t s) (fun t s => congrArg (H.H t) (J.periodic s))
    (fun t _ hs _ hu eq => J.injOn hs hu ((show LeftInverse (H.Hinv t) (H.H t) from H.inv_left t).injective eq))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
