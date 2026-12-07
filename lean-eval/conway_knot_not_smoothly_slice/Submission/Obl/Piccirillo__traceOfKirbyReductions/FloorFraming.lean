import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Comparison

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (regularAt_of_leftInverse)
open scoped Topology ContDiff

noncomputable section

/-- Push a zero-framed tube along a smooth floor coordinate change. Its
difference-map filling is carried by moving the variable endpoint and the
basepoint of each difference together. -/
theorem floor_zero_framing (e : R3 ≃ₜ R3) (se : ContDiff ℝ ∞ e) (si : ContDiff ℝ ∞ e.symm)
    {J K : Knot} {tube : Plane × Plane → R3} (fr : IsZeroFraming J tube)
    (core : e '' range J.curve = range K.curve) : IsZeroFraming K (e ∘ tube) := by
  let C : Set (Plane × Plane) := {p | 1/2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}
  have co : IsOpen C := by
    change IsOpen ({x : Plane × Plane | 1/2 < radius x.1} ∩
      ({x : Plane × Plane | radius x.1 < 2} ∩ {x : Plane × Plane | radius x.2 < 2}))
    apply IsOpen.inter (isOpen_lt continuous_const (radius_cont.comp continuous_fst))
    exact (isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
      (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)
  obtain ⟨st,it,dt,ct,G,cG,nG,rim⟩ := fr
  let f := e.prodCongr (Homeomorph.refl ℝ)
  have sf : ContDiff ℝ ∞ f := (se.comp contDiff_fst).prodMk contDiff_snd
  have sg : ContDiff ℝ ∞ f.symm := (si.comp contDiff_fst).prodMk contDiff_snd
  have ae : attach (e ∘ tube) = f ∘ attach tube := rfl
  let T (x : Plane × Plane) := tube (x.2,((1/2,0) : Plane))
  have parallel : ContinuousOn T (disk2 ×ˢ circle1) := by
    let p (x : Plane × Plane) : Plane × Plane := (x.2,(1/2,0))
    have image : MapsTo p (disk2 ×ˢ circle1) C := by
      intro x hx
      change 1/2 < radius x.2 ∧ radius x.2 < 2 ∧ radius ((1/2,0) : Plane) < 2
      rw [mem_circle.mp hx.2]
      norm_num [radius,Real.sqrt_lt' (by norm_num : (0:ℝ)<2)]
    have continuous := (continuous_fst.continuousOn.comp st.continuousOn (mapsTo_univ _ _)).comp
      (show Continuous p from continuous_snd.prodMk continuous_const).continuousOn image
    apply continuous.congr
    intro x hx
    change tube (x.2,(1/2,0)) = (attach tube (p x)).1
    simp [p,attach,mem_circle.mp hx.2]
  refine ⟨ae ▸ sf.contDiffOn.comp st (mapsTo_univ _ _),?_,?_,?_,?_,?_,?_,?_⟩
  · exact f.injective.injOn.comp it (mapsTo_univ _ _)
  · intro x hx
    rw [ae,fderiv_comp x (sf.differentiable (by simp) _) ((st.contDiffAt (co.mem_nhds hx)).differentiableAt (by simp))]
    exact (regularAt_of_leftInverse sf.contDiffAt
      (sg.differentiable (by simp) _) (Eventually.of_forall f.symm_apply_apply)).2.comp (dt x hx)
  · rw [← core,← ct,Set.image_image]; rfl
  · exact fun p => e (G p+T p) - e (T p)
  · exact (e.continuous.comp_continuousOn (cG.add parallel)).sub (e.continuous.comp_continuousOn parallel)
  · intro p hp hn
    have e' := e.injective (sub_eq_zero.mp hn)
    exact nG p hp (add_right_cancel (e'.trans (zero_add (T p)).symm))
  · intro u hu v hv
    change e (G (u,v) + tube (v,(1/2,0))) - e (tube (v,(1/2,0))) = _
    rw [rim u hu v hv,sub_add_cancel]; rfl

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
