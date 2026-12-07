-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/FootMotion.lean.
import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Lib.TraceGluing
import Submission.Lib.RibbonSurface

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open LeanEval.KnotTheory Set Function Filter Topology Metric
open Submission.Lib.RibbonSurface Submission.Lib.MarkedSuperlevels
open scoped ContDiff Topology Manifold

/-- An ambient diffeomorphism follows a moving immersed sheet germ. The
whole marked set stays fixed pointwise throughout the construction. Only the
sheet germ at the specified marked point needs to stay immersed. -/
theorem foot_motion {M : Set Plane} (compact : IsCompact M) {p : Plane} (hp : p ∈ M)
    {F : ℝ → Plane → R3} (smooth : ContDiff ℝ ∞ (uncurry F))
    (embedded : InjOn (F 0) M) (fixed : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (F t) (F 0) M)
    (reg : ∀ t ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (F t) p)) {O : Set R3}
    (openO : IsOpen O) (room : F 0 p ∈ O) :
    ∃ e : R3 ≃ₘ[ℝ] R3, EqOn e id (F 0 '' M ∪ Oᶜ) ∧ e ∘ F 0 =ᶠ[𝓝 p] F 1 := by
  let C := F 0 '' M ∪ Oᶜ
  let P (s t : ℝ) := ∃ e : R3 ≃ₘ[ℝ] R3, EqOn e id C ∧ e ∘ F s =ᶠ[𝓝 p] F t
  have trans (s t u : ℝ) (ps : P s t) (pt : P t u) : P s u := by
    obtain ⟨e,he,ge⟩ := ps
    obtain ⟨d,hd,gd⟩ := pt
    refine ⟨e.trans d,fun y hy => (congrArg d (he hy)).trans (hd hy),?_⟩
    filter_upwards [ge,gd] with y h k using (congrArg d h).trans k
  have symm (s t : ℝ) (ps : P s t) : P t s := by
    obtain ⟨e,he,ge⟩ := ps
    exact ⟨e.symm,fun y hy => e.symm_apply_eq.mpr (he hy).symm,
      ge.mono (fun y h => e.symm_apply_eq.mpr h.symm)⟩
  apply isPreconnected_Icc.induction₂ P _ (fun s t u _ _ _ => trans s t u)
    (fun s t _ _ => symm s t) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro t ht
  have st : ContDiff ℝ ∞ (F t) := smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨_,_,inv⟩ := Submission.Lib.TraceGluing.local_left_inverse st.contDiffAt (reg t ht)
  obtain ⟨V,eqV,ov,pV⟩ := _root_.mem_nhds_iff.mp inv
  have nice : V ∩ {x | Injective (fderiv ℝ (F t) x)} ∈ 𝓝 p := inter_mem (ov.mem_nhds pV)
    ((ContinuousLinearMap.isOpen_injective.preimage (st.continuous_fderiv (by decide))).mem_nhds (reg t ht))
  obtain ⟨r,hr,good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nice
  obtain ⟨L,sL,left⟩ := compact_left_inverse st (isCompact_closedBall p r)
    (fun x hx y hy eq => (eqV (good hx).1).symm.trans ((congrArg _ eq).trans (eqV (good hy).1)))
    (fun x hx => (good hx).2)
  let W := O \ (F t '' (M \ ball p r))
  have ow : IsOpen W := openO.sdiff ((compact.diff isOpen_ball).image st.continuous).isClosed
  have fp : F t p = F 0 p := fixed t ht hp
  have center : F t p ∈ W := by
    refine ⟨fp ▸ room,?_⟩
    rintro ⟨x,⟨hx,hout⟩,eq⟩
    exact hout (embedded hx hp ((fixed t ht hx).symm.trans (eq.trans fp)) ▸ mem_ball_self hr)
  obtain ⟨β,sβ,cβ,ts,germ⟩ := compact_germ_extension (f := fun _ : R3 => (1:ℝ))
    isCompact_singleton ow (singleton_subset_iff.mpr center) contDiffOn_const
  let m (z : ℝ × R3) := z.2 + β z.2 • (F z.1 (L z.2) - F t (L z.2))
  have sm : ContDiff ℝ ∞ m := contDiff_snd.add ((sβ.comp contDiff_snd).smul
    ((smooth.comp (contDiff_fst.prodMk (sL.comp contDiff_snd))).sub (st.comp (sL.comp contDiff_snd))))
  have near := eventually_diffeomorph sm (a₀ := t) (fun y => by simp [m]) cβ (by
    intro s y hy
    simp [m,image_eq_zero_of_notMem_tsupport hy])
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s ⟨e,he⟩ hs
  refine ⟨e,?_,?_⟩
  · intro y hy
    by_cases hyW : y ∈ tsupport β
    · obtain ⟨yO,clear⟩ := ts hyW
      obtain ⟨x,hx,rfl⟩ := hy.resolve_right (not_not.mpr yO)
      have ft : F t x = F 0 x := fixed t ht hx
      have small : x ∈ ball p r := by
        by_contra hn
        exact clear ⟨x,⟨hx,hn⟩,ft⟩
      have lx : L (F 0 x) = x := ft ▸ left (ball_subset_closedBall small)
      simp [he,m,lx,ft,fixed s hs hx]
    · simp [he,m,image_eq_zero_of_notMem_tsupport hyW]
  · filter_upwards [st.continuous.continuousAt.eventually (germ (F t p) rfl),closedBall_mem_nhds p hr]
      with x hβ hx
    change e (F t x) = F s x
    simp [he,m,hβ,left hx]

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
