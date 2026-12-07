import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.MaximumPrinciple

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets

/-- A uniform upper bound on the derivative at spatial maxima gives an affine barrier,
including the final time. -/
theorem maximum_affine_bound {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (u : ℝ → K → ℝ) (a b B L : ℝ) (hab : a < b)
    (hcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Icc a b ×ˢ univ))
    (hinit : ∀ x, u a x ≤ B)
    (hmax : ∀ t ∈ Ioo a b, ∀ x, (∀ y, u t y ≤ u t x) →
      ∃ d : ℝ, HasDerivAt (fun s => u s x) d t ∧ d ≤ L) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ B + L * (t - a) := by
  let w : ℝ → K → ℝ := fun t x => u t x - L * (t - a)
  have hw : ContinuousOn (fun p : ℝ × K => w p.1 p.2) (Ico a b ×ˢ univ) :=
    (hcont.mono (prod_mono Ico_subset_Icc_self subset_rfl)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hbar := maximum_bound_on_half_open_interval w a b B hw
    (fun x => by simpa only [w, sub_self, mul_zero, sub_zero] using hinit x)
    (fun t ht x hx _ => by
      have hsp : ∀ y, u t y ≤ u t x := fun y => by
        have := hx y
        dsimp only [w] at this
        linarith
      obtain ⟨d, hd, hdL⟩ := hmax t ht x hsp
      refine ⟨d - L, ?_, by linarith⟩
      convert hd.fun_sub (((hasDerivAt_id t).sub_const a).const_mul L) using 1 <;> simp [w])
  intro t ht x
  have hu : ContinuousOn (fun s => u s x) (Icc a b) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ x⟩)
  apply ContinuousWithinAt.closure_le (s := Ico a b)
    (by rwa [closure_Ico hab.ne]) ((hu t ht).mono Ico_subset_Icc_self)
    (by fun_prop)
  intro s hs
  have hh := hbar s hs x
  dsimp only [w] at hh
  linarith

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
