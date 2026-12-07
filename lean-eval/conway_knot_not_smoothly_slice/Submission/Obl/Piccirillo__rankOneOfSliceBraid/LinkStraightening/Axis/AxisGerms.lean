-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AxisGerms.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.AxisClock

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology

/-- Localize a compactly supported germ while retaining pointwise fixation
of the complete straight line. Independent coordinate squeezes preserve the
line as a set, including where they leave the original germ. -/
theorem localize_fixed_line_germ (g : R3 ≃ₜ R3) (sg : SupportedIn g univ)
    (line : EqOn g id (range axialPoint)) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball (axialPoint t) r) ∧
      EqOn u id (range axialPoint) ∧ ⇑u =ᶠ[𝓝 (axialPoint t)] g := by
  let a := axialPoint t
  let L (i : Fin 3) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  obtain ⟨K,cK,_,off⟩ := sg
  choose b S _ _ fixed shrink using fun i : Fin 3 =>
    Submission.Lib.GermLocalization.squeeze_into_ball (a i) (by linarith : 0 ≤ r/8)
      (by linarith : r/8 < r/4) (cK.image (L i).continuous)
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  let W := (e.trans (Homeomorph.piCongrRight b)).trans e.symm
  have val (x : R3) (i : Fin 3) : W x i = b i (x i) := rfl
  have base (i : Fin 3) : b i (a i) = a i := fixed i (mem_closedBall_self (by linarith))
  have wline (x : R3) : W x ∈ range axialPoint ↔ x ∈ range axialPoint := by
    have z₀ : b 0 0 = 0 := base 0
    have z₂ : b 2 0 = 0 := base 2
    rw [axial_mem,axial_mem,val,val]
    exact and_congr (by simpa only [z₀] using ((b 0).injective.eq_iff (a := x 0) (b := 0)))
      (by simpa only [z₂] using ((b 2).injective.eq_iff (a := x 2) (b := 0)))
  have near : ⇑W =ᶠ[𝓝 a] id := by
    have hb (i : Fin 3) : ∀ᶠ x in 𝓝 a, x i ∈ closedBall (a i) (r/8) :=
      (L i).continuous.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ (by linarith))
    filter_upwards [Filter.eventually_all.mpr hb] with x hx
    exact PiLp.ext (fun i => fixed i (hx i))
  have nearI : ⇑W.symm =ᶠ[𝓝 a] id := near.mono fun x hx => W.symm_apply_eq.mpr hx.symm
  have small : W '' K ⊆ ball a r := by
    rintro _ ⟨x,hx,rfl⟩
    have bc (i : Fin 3) : |(W x - a) i| < r/4 := by
      have h := shrink i (mem_image_of_mem (L i) hx)
      exact (show dist (b i (x i)) (a i) < r/4 from h)
    have sq (i : Fin 3) : ((W x-a) i)^2 < (r/4)^2 := sq_lt_sq.mpr (by simpa only [abs_of_pos (by linarith : 0 < r/4)] using bc i)
    have n := EuclideanSpace.real_norm_sq_eq (W x-a)
    rw [Fin.sum_univ_three] at n
    rw [mem_ball,dist_eq_norm]
    nlinarith [sq 0,sq 1,sq 2,norm_nonneg (W x-a)]
  let u := (W.symm.trans g).trans W
  refine ⟨u,⟨W '' K,cK.image W.continuous,small,fun x hx => ?_⟩,fun x hx => ?_,?_⟩
  · have nk : W.symm x ∉ K := fun hy => hx ⟨_,hy,W.apply_symm_apply x⟩
    change W (g (W.symm x)) = x
    rw [off nk,id_eq,W.apply_symm_apply]
  · have inL := (wline (W.symm x)).mp ((W.apply_symm_apply x).symm ▸ hx)
    change W (g (W.symm x)) = x
    rw [line inL,id_eq,W.apply_symm_apply]
  · have ga : g a=a := line (mem_range_self t)
    have lim : Tendsto g (𝓝 a) (𝓝 a) := by simpa only [ga] using (g.continuous.continuousAt (x := a)).tendsto
    filter_upwards [nearI,lim near] with x hx gx
    change W (g (W.symm x)) = g x
    rw [hx,id_eq,gx,id_eq]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
