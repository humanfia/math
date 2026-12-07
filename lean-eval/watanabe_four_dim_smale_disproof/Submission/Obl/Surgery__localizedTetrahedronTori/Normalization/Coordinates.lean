-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/Coordinates.lean.
import Submission.Lib.FramedTorusCharts
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Stokes
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCapPeriod

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization

open Submission.Lib TetrahedronIntegral FramedTorusCharts
open Surgery__cutTorusClutchingPeriod
open Surgery__cutTorusClutchingPeriod.Panels
open Configuration__tetrahedronIntegralProduct.Comparison
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open Set Function Filter Topology NormedSpace
open scoped ContDiff Manifold

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev ang (f : X → E) := pull f DiskAngular.normalizedAngular

theorem test_ang (v : Y → E) {f : X → Y} {x : X} (hf : DifferentiableAt ℝ f x) (hv : ContDiff ℝ ∞ v) :
    pull f (ang v) x = ang (v ∘ f) x := pull_comp_at _ hf (hv.differentiable (by simp) _)

theorem ang_neg (v : X → E) (x : X) : ang (fun y ↦ -v y) x = ang v x := by
  by_cases hn : v x = 0
  · ext w
    simp [ang,pull,DiskAngular.normalizedAngular,DiskAngular.angular,hn]
  · exact AngularPullback.pull_angular_neg hn

def realize (z : Polars) : Pairs := (z.1,ExteriorChord.toPair z.2)
theorem smooth_realize : ContDiff ℝ ∞ realize := contDiff_fst.prodMk (ExteriorChord.smooth_toPair.comp contDiff_snd)
theorem realize_coords : realize ∘ CylinderExchange.coordinates = id := funext fun w ↦
  Prod.ext rfl (ExteriorChord.toPair_pairPolar w.2)

def diag (z : Pairs) : Pairs := (z.1,z.2.1,z.2.2.1,z.2.2.1)
theorem realize_collision : realize ∘ CylinderExchange.collisionMap = diag := by
  funext w
  simp [realize,ExteriorChord.toPair,CylinderExchange.collisionMap,diag]

abbrev flip := CylinderExchange.exchangePair

def endMap (b : ℝ) : PairChart → Pairs := Prod.mk b
def sFace (b : ℝ) : PairChart → Pairs := liftBase (Face.base 1 b)
def tFace (b : ℝ) : PairChart → Pairs := liftBase (Face.base 2 b)

def tShift {Y : Type*} (z : ℝ × Base × Y) : ℝ × Base × Y := (z.1,(z.2.1.1,z.2.1.2+1),z.2.2)

theorem periodic_pull {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (f : ℝ × Base × Z → Y) (hf : ∀ z, f (tShift z) = f z) (a : Prism.Form Y k) (z : ℝ × Base × Z) :
    Prism.pull f a (tShift z) = Prism.pull f a z := by
  let v : ℝ × Base × Z := (0,(0,1),0)
  have he (w : ℝ × Base × Z) : w+v = tShift w := by
    ext1 <;> simp [v,tShift,Prod.add_def]
  rw [← he]
  apply CutRim.pull_periodic f v 0 (fun w ↦ by rw [he,hf,add_zero]) _ (fun _ ↦ by rw [add_zero])

def frozen (C : Chart) (z : Base × E) : E := z.2 + z.1.1 • (C.clutch z.1.2 z.2-z.2)
theorem smooth_frozen (C : Chart) : ContDiff ℝ ∞ (frozen C) :=
  contDiff_snd.add ((contDiff_fst.comp contDiff_fst).smul
    ((C.smooth_clutch.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))

theorem frozen_fixed (C : Chart) {q : Base} (hq : q ∈ square) {x : E} (hx : 1 < ‖x‖) :
    frozen C (q,x) = x ∧ C.far (q,x) = x := by
  obtain ⟨r,hr,h⟩ := C.collar
  obtain ⟨he,_,hf⟩ := h q hq x (hr.trans hx)
  exact ⟨by simp [frozen,he],hf⟩

def seamMap (C : Chart) := pairMap (fun t ↦ C.clutch t)

theorem smooth_seamMap (C : Chart) : ContDiff ℝ ∞ (seamMap C) := contDiff_fst.prodMk
  ((C.smooth_clutch.comp (f := fun z : PairChart ↦ (z.1.2,z.2.1)) (by fun_prop)).prodMk
    (C.smooth_clutch.comp (f := fun z : PairChart ↦ (z.1.2,z.2.2)) (by fun_prop)))

def initialCoord : DiskCoordinates ℝ := ⟨fun _ ↦ Diffeomorph.refl _ _ ∞,contDiff_snd⟩
def finalCoord (C : Chart) : DiskCoordinates ℝ := ⟨C.clutch,C.smooth_clutch⟩

/-- The midpoint in the chosen coordinates and its preimage in the original fiber. -/
def mid (e : DiskCoordinates ℝ) (z : Pairs) : E := midpoint ℝ (e.map z.2.1.2 z.2.2.1) (e.map z.2.1.2 z.2.2.2)
def center (e : DiskCoordinates ℝ) (z : Pairs) : E := (e.map z.2.1.2).symm (mid e z)
def back (e : DiskCoordinates ℝ) (z : Pairs) : Mat := DiskCoordinates.d (e.map z.2.1.2).symm (mid e z)
def diff (e : DiskCoordinates ℝ) (z : Pairs) := e.map z.2.1.2 z.2.2.2 - e.map z.2.1.2 z.2.2.1

theorem smooth_mid (e : DiskCoordinates ℝ) : ContDiff ℝ ∞ (mid e) := by
  unfold mid
  simp only [midpoint_eq_smul_add]
  exact (contDiff_const (c := (⅟(2:ℝ)))).smul ((e.smooth.comp (f := fun z : Pairs ↦ (z.2.1.2,z.2.2.1)) (by fun_prop)).add
    (e.smooth.comp (f := fun z : Pairs ↦ (z.2.1.2,z.2.2.2)) (by fun_prop)))
theorem smooth_center (e : DiskCoordinates ℝ) : ContDiff ℝ ∞ (center e) :=
  e.symm.smooth.comp ((by fun_prop : ContDiff ℝ ∞ (fun z : Pairs ↦ z.2.1.2)).prodMk (smooth_mid e))
theorem smooth_back (e : DiskCoordinates ℝ) : ContDiff ℝ ∞ (back e) :=
  e.symm.smooth_d.comp ((by fun_prop : ContDiff ℝ ∞ (fun z : Pairs ↦ z.2.1.2)).prodMk (smooth_mid e))
theorem smooth_diff (e : DiskCoordinates ℝ) : ContDiff ℝ ∞ (diff e) :=
  (e.smooth.comp (f := fun z : Pairs ↦ (z.2.1.2,z.2.2.2)) (by fun_prop)).sub
    (e.smooth.comp (f := fun z : Pairs ↦ (z.2.1.2,z.2.2.1)) (by fun_prop))

def sec (e : DiskCoordinates ℝ) (z : Polars) : E :=
  PairCollision.secant (e.map z.2.1.2) z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem smooth_sec (e : DiskCoordinates ℝ) : ContDiff ℝ ∞ (sec e) :=
  (PairCollision.contDiff_secant (E := E) (F := E) (P := ℝ) (f := fun t ↦ (e.map t : E → E)) e.smooth).comp
    (f := fun z : Polars ↦ (z.2.1.2,z.2.2)) (by fun_prop)

theorem sec_on_pair (e : DiskCoordinates ℝ) (z : Pairs) :
    ‖z.2.2.2-z.2.2.1‖ • sec e (CylinderExchange.coordinates z) = diff e z := by
  simpa [sec,CylinderExchange.coordinates,LocalPropagator.polarCoords,diff,norm_smul_normalize] using
    PairCollision.smul_secant ((e.map z.2.1.2).contMDiff.contDiff.of_le (by simp)) z.2.2.1 ‖z.2.2.2-z.2.2.1‖
      (normalize (z.2.2.2-z.2.2.1))

theorem back_forward (e : E ≃ₘ[ℝ] E) (x u : E) :
    DiskCoordinates.d e.symm (e x) (fderiv ℝ e x u) = u := by
  have he : (e.symm : E → E) ∘ e = id := funext e.symm_apply_apply
  have h := fderiv_comp (𝕜 := ℝ) x (e.symm.contMDiff.contDiff.differentiable (by simp) _)
    (e.contMDiff.contDiff.differentiable (by simp) x)
  rw [he,fderiv_id] at h
  exact (congrArg (fun L : Mat ↦ L (fderiv ℝ e x u)) (DiskCoordinates.d_coe e.symm (e x))).trans
    (show (fderiv ℝ e.symm (e x)) (fderiv ℝ e x u) = u from (DFunLike.congr_fun h u).symm)

theorem forward_back (e : E ≃ₘ[ℝ] E) (x u : E) :
    fderiv ℝ e (e.symm x) (DiskCoordinates.d e.symm x u) = u := by
  have h := back_forward e.symm x u
  change (DiskCoordinates.d e (e.symm x)) (fderiv ℝ e.symm x u) = u at h
  change (DiskCoordinates.d e (e.symm x) : Mat) (fderiv ℝ e.symm x u) = u at h
  rw [DiskCoordinates.d_coe] at h
  change fderiv ℝ e (e.symm x) ((DiskCoordinates.d e.symm x : Mat) u) = u
  rwa [DiskCoordinates.d_coe]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization
