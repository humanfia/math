-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/MarkChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.ConicalGerm
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.MarkedPatches

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ germ_of_formulas)

open Set Filter Topology Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates Formulas AffineCharts PlaneGerm)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

/-- A plane chart for the image can be adjusted to give its specified locally PL parametrization. -/
theorem marked_of_planeGerm (h : Coordinates ≃ₜ R3) (c : Plane)
    (flat : PlaneGerm (range (fun w : Plane => h (w,0))) (h (c,0)))
    (trace : Germ (fun w : Plane => h (w,0)) c) : MarkedAt h c := by
  obtain ⟨e,he,h0,hplane⟩ := flat
  let a := Homeomorph.addRight c
  have ha : AffineCharts a := ⟨Formulas.id.add (Formulas.const c),Formulas.id.sub (Formulas.const c)⟩
  let m (w : Plane) := e (h (a w,0))
  have ca : Continuous (fun w : Plane => (a w,(0:ℝ))) := a.continuous.prodMk continuous_const
  have cm : Continuous m := e.continuous.comp (h.continuous.comp ca)
  have a0 : a 0 = c := zero_add _
  have m0 : m 0 = 0 := by change e (h (a 0,0)) = _; rw [a0,h0]
  have mz : ∀ᶠ w in 𝓝 (0:Plane), (m w).2 = 0 := by
    have lim : Tendsto m (𝓝 0) (𝓝 0) := m0 ▸ cm.continuousAt
    filter_upwards [lim hplane] with w hw
    apply hw.mp
    exact ⟨a w,(e.symm_apply_apply _).symm⟩
  let f (w : Plane) := (m w).1
  have gtrace : Germ (fun w : Plane => h (a w,0)) 0 :=
    (a0 ▸ trace : Germ (fun w : Plane => h (w,0)) (a 0)).comp
      (germ_of_formulas ha.forward _) a.continuous.continuousAt
  have gm : Germ m 0 := (germ_of_formulas he.forward _).comp gtrace (h.continuous.comp ca).continuousAt
  have gf : Germ f 0 :=
    (germ_of_formulas (Formulas.affine (AffineMap.fst : Coordinates →ᵃ[ℝ] Plane)) _).comp
      gm cm.continuousAt
  have inj : InjOn f {w | (m w).2 = 0} := by
    intro x hx y hy eq
    have ex : m x = m y := Prod.ext eq (hx.trans hy.symm)
    exact a.injective (congrArg Prod.fst (h.injective (e.injective ex)))
  obtain ⟨b,hb,hbEq⟩ := homogeneous_plane_model (continuous_fst.comp cm)
    (congrArg Prod.fst m0) gf ⟨_,mz,inj⟩
  let k := ((b.symm.trans a).prodCongr (Homeomorph.refl ℝ))
  refine ⟨e.trans k,he.trans ((hb.symm.trans ha).prodId),?_⟩
  have lim : Tendsto a.symm (𝓝 c) (𝓝 0) := by
    rw [← a0]
    simpa only [a.symm_apply_apply] using (a.symm.continuous.continuousAt (x := a 0)).tendsto
  filter_upwards [lim hbEq,lim mz] with w hb' hz
  have ev : e (h (w,0)) = (b (a.symm w),0) := by
    have eq : m (a.symm w) = (b (a.symm w),0) := Prod.ext hb'.symm hz
    simpa [m] using eq
  change (a (b.symm (e (h (w,0))).1),(e (h (w,0))).2) = _
  simp [ev]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
