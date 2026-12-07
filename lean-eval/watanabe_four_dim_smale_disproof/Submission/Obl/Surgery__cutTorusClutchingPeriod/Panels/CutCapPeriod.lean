import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RelativeCutCap

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, CutCapPeriod.lean. -/

/-! # Periodicity of the relative cap around the cutting circle -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCapPeriod

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology MeasureTheory
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.EndTransport
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CapTransport
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__existsClutchingPropagator (sample average transport kernel)
open scoped ContDiff Manifold

noncomputable section

def chartPeriod : Chart := ((0,(0,1),0,0),0)
def cylinderPeriod : Polars := (0,CutCap.periodVector)

theorem periodic_input {A : SupportedForm} (ha : ∀ z, A.value (z+CutCap.periodVector) = A.value z)
    (x : Chart) : Supported.input A (x+chartPeriod) = Supported.input A x := by
  have hp (w : Chart) : polar (w+chartPeriod) = polar w + CutCap.periodVector := rfl
  have he := CutRim.pull_periodic polar chartPeriod CutCap.periodVector hp A.value ha x
  change Supported.spatialBump A (x.2+0) • Prism.pull polar A.value (x+chartPeriod) =
    Supported.spatialBump A x.2 • Prism.pull polar A.value x
  rw [add_zero,he]

theorem factor_periodic (z : Chart) : factor (z+chartPeriod) = factor z := by
  change 1 - Real.smoothTransition (8*(z.1.1+0)-4) = _
  rw [add_zero]
  rfl

theorem shift_periodic (z : Chart) : shift (z+chartPeriod) = shift z := by
  change Real.smoothTransition (8*(z.1.1+0)-1) = _
  rw [add_zero]
  rfl

theorem sample_periodic (a : E) (z : Chart) :
    sample shift factor a (z+chartPeriod) = sample shift factor a z + chartPeriod := by
  apply Prod.ext
  · rfl
  · change (factor (z+chartPeriod))⁻¹ • ((z.2+0) + shift (z+chartPeriod) • a) = _+0
    rw [factor_periodic,shift_periodic,add_zero,add_zero]
    rfl

theorem periodic_moved {A : SupportedForm} (ha : ∀ z, A.value (z+CutCap.periodVector) = A.value z)
    (x : Chart) : Supported.moved A (x+chartPeriod) = Supported.moved A x := by
  unfold Supported.moved transport
  rw [factor_periodic]
  split_ifs
  · rfl
  unfold Submission.Obl.Configuration__existsClutchingPropagator.average
  apply setIntegral_congr_fun measurableSet_closedBall
  intro a _
  exact congrArg (kernel a • ·) (CutRim.pull_periodic (sample shift factor a) _ _ (sample_periodic a)
    (Supported.input A) (periodic_input ha) x)

theorem periodic_transport {A : SupportedForm} (ha : ∀ z, A.value (z+CutCap.periodVector) = A.value z)
    (z : Polars) : Supported.form A (z+cylinderPeriod) = Supported.form A z :=
  CutRim.pull_periodic collect _ chartPeriod (fun _ ↦ rfl) _ (periodic_moved ha) z

theorem periodic_sym {a : ThreeForm Polars} (ha : ∀ z, a (z+cylinderPeriod) = a z) (z : Polars) :
    sym a (z+cylinderPeriod) = sym a z := by
  have he (w : Polars) : exchangePolar (w+cylinderPeriod) = exchangePolar w + cylinderPeriod := by
    change (w.1+0,(w.2.1.1+0,w.2.1.2+1),(w.2.2.1+0)+(w.2.2.2.1+0) • (w.2.2.2.2+0),w.2.2.2.1+0,-(w.2.2.2.2+0)) =
      (w.1+0,(w.2.1.1+0,w.2.1.2+1),(w.2.2.1+w.2.2.2.1 • w.2.2.2.2)+0,w.2.2.2.1+0,(-w.2.2.2.2)+0)
    simp
  change (1/2:ℝ) • (a (z+cylinderPeriod) + Prism.pull exchangePolar a (z+cylinderPeriod)) = _
  rw [ha, CutRim.pull_periodic exchangePolar _ _ he a ha]
  rfl

theorem periodic {T : CutTorus} (H : CutCap.Filling T) (z : PolarChart) :
    RelativeCutCap.form H (z+CutCap.periodVector) = RelativeCutCap.form H z := by
  have he (w : PolarChart) : RelativeCutCap.diag (w+CutCap.periodVector) =
      RelativeCutCap.diag w + cylinderPeriod := by
    apply Prod.ext
    · change RelativeCutCap.time (w.1.1+0) = (RelativeCutCap.time w.1.1)+0
      simp
    · rfl
  have hc := CutRim.pull_periodic RelativeCutCap.diag _ _ he (sym (RelativeCutCap.moved H))
    (periodic_sym (periodic_transport (A := CutRim.supported H) (CutRim.periodic H))) z
  exact congrArg₂ (· + ·) (CutCap.form_periodic H z) hc

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCapPeriod
