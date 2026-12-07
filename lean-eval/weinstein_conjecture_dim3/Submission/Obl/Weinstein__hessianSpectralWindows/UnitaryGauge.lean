-- Adapted from this LOT tree, o008/x0023 at cdadef8, UnitaryGauge.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeReflection
import Submission.Lib.GaugePatching.ExactGauge

/-! # Global unitary gauge changes of the framed monopole equations -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.GaugePatching (gaugeDifferential gaugeDifferential_commutator)
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem phaseReal_smooth {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => (q y).re) := Complex.reCLM.contDiff.contMDiff.comp hq

omit [IsManifold I ∞ M] in
private theorem phaseImag_smooth {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => (q y).im) := Complex.imCLM.contDiff.contMDiff.comp hq

/-- The real connection −Im(conj(q) dq) of a smooth unitary change of phase. -/
def phaseConnection {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) : OneForm I (M := M) :=
  scaleCovector (phaseImag_smooth hq) (gaugeDifferential (phaseReal_smooth hq)) -
    scaleCovector (phaseReal_smooth hq) (gaugeDifferential (phaseImag_smooth hq))

theorem phaseConnection_apply {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (x : M) (v : TangentSpace I x) :
    phaseConnection hq x v = (q x).im * mvfderiv I (fun y => (q y).re) x v -
      (q x).re * mvfderiv I (fun y => (q y).im) x v := rfl

omit [IsManifold I ∞ M] in
private theorem scalar_deriv_mul {s z : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => s y * z y) x v = s x * mvfderiv I z x v + z x * mvfderiv I s x v :=
  DFunLike.congr_fun (mvfderiv_fun_mul (hs.mdifferentiable (by simp) x) (hz.mdifferentiable (by simp) x)) v

omit [IsManifold I ∞ M] in
private theorem scalar_deriv_add {s z : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => s y + z y) x v = mvfderiv I s x v + mvfderiv I z x v :=
  DFunLike.congr_fun (((hs.mdifferentiable (by simp) x).hasMFDerivAt.add (hz.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) v

omit [IsManifold I ∞ M] in
private theorem scalar_deriv_sub {s z : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hz : ContMDiff I 𝓘(ℝ) ∞ z)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => s y - z y) x v = mvfderiv I s x v - mvfderiv I z x v :=
  DFunLike.congr_fun (((hs.mdifferentiable (by simp) x).hasMFDerivAt.sub (hz.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) v

/-- Both component derivatives of a unit phase are determined by its real connection. -/
theorem unit_phase_component_derivatives {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => (q y).re) x v = (q x).im * phaseConnection hq x v ∧
    mvfderiv I (fun y => (q y).im) x v = -(q x).re * phaseConnection hq x v := by
  let s (y : M) := (q y).re
  let z (y : M) := (q y).im
  have hs : ContMDiff I 𝓘(ℝ) ∞ s := phaseReal_smooth hq
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := phaseImag_smooth hq
  have hid (y : M) : s y * s y + z y * z y = 1 := by
    simpa [s,z,Complex.mul_re] using congrArg Complex.re (h1 y)
  have hnorm := hid x
  have hzero : mvfderiv I (fun y => s y*s y + z y*z y) x v = 0 := by
    rw [funext hid, mvfderiv_const]; rfl
  have hsum := scalar_deriv_add (hs.mul hs) (hz.mul hz) x v
  change mvfderiv I (fun y => s y*s y + z y*z y) x v =
    mvfderiv I (fun y => s y*s y) x v + mvfderiv I (fun y => z y*z y) x v at hsum
  rw [hsum, scalar_deriv_mul hs hs, scalar_deriv_mul hz hz] at hzero
  let ds := mvfderiv I s x v
  let dz := mvfderiv I z x v
  have ht : s x * ds + z x * dz = 0 := by dsimp only [ds,dz]; linarith only [hzero]
  change ds = z x * (z x * ds - s x * dz) ∧ dz = -(s x) * (z x * ds - s x * dz)
  constructor
  · linear_combination -ds * hnorm + s x * ht
  · linear_combination -dz * hnorm + z x * ht

theorem unit_phase_derivative {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (x : M) (v : TangentSpace I x) :
    mvfderiv I q x v = -(Complex.I * (phaseConnection hq x v : ℂ)) * q x := by
  have hR : (mvfderiv I q x v).re = mvfderiv I (fun y => (q y).re) x v :=
    (DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x
      (hq.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) v).symm
  have hI : (mvfderiv I q x v).im = mvfderiv I (fun y => (q y).im) x v :=
    (DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x
      (hq.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) v).symm
  obtain ⟨hr,hi⟩ := unit_phase_component_derivatives hq h1 x v
  apply Complex.ext
  · simp [hR,hr,Complex.mul_re,Complex.mul_im,mul_comm]
  · simp [hI,hi,Complex.mul_re,Complex.mul_im,mul_comm]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The connection of a smooth circle-valued phase is closed, including for
phases with nonzero integral periods. -/
theorem phaseConnection_closed {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (X Y : SmoothVectorField I (M := M)) (x : M) :
    mvfderiv I (fun y => phaseConnection hq y (Y y)) x (X x) -
      mvfderiv I (fun y => phaseConnection hq y (X y)) x (Y x) =
      phaseConnection hq x (VectorField.mlieBracket I (⇑X) (⇑Y) x) := by
  let s (y : M) := (q y).re
  let z (y : M) := (q y).im
  have hs : ContMDiff I 𝓘(ℝ) ∞ s := phaseReal_smooth hq
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := phaseImag_smooth hq
  let ds (V : SmoothVectorField I (M := M)) (y : M) := gaugeDifferential hs y (V y)
  let dz (V : SmoothVectorField I (M := M)) (y : M) := gaugeDifferential hz y (V y)
  have has (V : SmoothVectorField I (M := M)) : ContMDiff I 𝓘(ℝ) ∞ (ds V) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply (gaugeDifferential hs) V
  have haz (V : SmoothVectorField I (M := M)) : ContMDiff I 𝓘(ℝ) ∞ (dz V) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply (gaugeDifferential hz) V
  have hd (U V : SmoothVectorField I (M := M)) :
      mvfderiv I (fun y => phaseConnection hq y (V y)) x (U x) =
      z x * mvfderiv I (ds V) x (U x) + ds V x * dz U x -
        (s x * mvfderiv I (dz V) x (U x) + dz V x * ds U x) := by
    change mvfderiv I (fun y => z y * ds V y - s y * dz V y) x (U x) = _
    have hsub := scalar_deriv_sub (s := fun y => z y * ds V y) (z := fun y => s y * dz V y)
      (hz.mul (has V)) (hs.mul (haz V)) x (U x)
    rw [hsub, scalar_deriv_mul hz (has V), scalar_deriv_mul hs (haz V)]
    rfl
  have hdx (V : SmoothVectorField I (M := M)) : ds V x = z x * phaseConnection hq x (V x) :=
    (unit_phase_component_derivatives hq h1 x (V x)).1
  have hdz (V : SmoothVectorField I (M := M)) : dz V x = -s x * phaseConnection hq x (V x) :=
    (unit_phase_component_derivatives hq h1 x (V x)).2
  have hcross : ds Y x * dz X x = dz Y x * ds X x := by rw [hdx,hdz,hdz,hdx]; ring
  let Z := VectorField.mlieBracket I (⇑X) (⇑Y) x
  have hcs : mvfderiv I s x Z = mvfderiv I (ds Y) x (X x) - mvfderiv I (ds X) x (Y x) :=
    gaugeDifferential_commutator hs X Y x
  have hcz : mvfderiv I z x Z = mvfderiv I (dz Y) x (X x) - mvfderiv I (dz X) x (Y x) :=
    gaugeDifferential_commutator hz X Y x
  rw [hd,hd]
  change _ = z x * mvfderiv I s x Z - s x * mvfderiv I z x Z
  linear_combination -z x * hcs + s x * hcz + 2 * hcross

/-- A unitary gauge change leaves the smooth curvature two-form unchanged. -/
theorem exterior_add_phaseConnection {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hP : IsExteriorDerivative I P F) : IsExteriorDerivative I (P + phaseConnection hq) F := by
  intro X Y x
  have hsm (P : OneForm I (M := M)) (V : SmoothVectorField I (M := M)) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply P V
  let Q := phaseConnection hq
  change F x (X x) (Y x) = mvfderiv I (fun y => P y (Y y) + Q y (Y y)) x (X x) -
    mvfderiv I (fun y => P y (X y) + Q y (X y)) x (Y x) - (P x _ + Q x _)
  rw [scalar_deriv_add (hsm P Y) (hsm Q Y), scalar_deriv_add (hsm P X) (hsm Q X), hP]
  have hc := phaseConnection_closed hq h1 X Y x
  change mvfderiv I (fun y => Q y (Y y)) x (X x) - mvfderiv I (fun y => Q y (X y)) x (Y x) = Q x _ at hc
  change mvfderiv I (fun y => P y (Y y)) x (X x) - mvfderiv I (fun y => P y (X y)) x (Y x) - P x _ = _
  linarith only [hc]

/-- The real inner product of spinors is invariant under a common unit phase. -/
theorem realPair_unit_phase {z : ℂ} (hz : z * star z = 1) (s w : Spinor) :
    realPair (z • s) (z • w) = realPair s w := by
  have h : star (z * s.1) * (z * w.1) + star (z * s.2) * (z * w.2) =
      (z * star z) * (star s.1 * w.1 + star s.2 * w.2) := by simp only [star_mul]; ring
  rw [hz, one_mul] at h
  exact congrArg Complex.re h

theorem moment_unit_phase {z : ℂ} (hz : z * star z = 1) (j : Fin 3) (s : Spinor) :
    moment j (z • s) = moment j s := by
  have hcl : cliff j (z • s) = z • cliff j s := by
    simpa only [Submission.Lib.SpinorFrame.cliffL_apply] using (Submission.Lib.SpinorFrame.cliffL j).map_smul z s
  simp only [moment, hcl, smul_comm (-Complex.I) z, realPair_unit_phase hz]

/-- A global change of trivialization by a smooth phase. -/
def gaugeChange {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (u : Configuration I M) : Configuration I M :=
  ⟨u.potential + phaseConnection hq, u.curvature, fun x => q x • u.spinor x⟩

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The entire system of monopole equations is invariant under smooth circle-valued gauge changes. -/
theorem solves_gaugeChange {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
    {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (hu : Solves g h r u) :
    Solves g h r (gaugeChange hq u) := by
  refine ⟨(ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
    (hq.prodMk_space hu.1), exterior_add_phaseConnection hq h1 hu.2.1, ?_, ?_⟩
  · intro x
    let A := g.frame.components (phaseConnection hq)
    let B := g.frame.components u.potential
    have hA (j : Fin 3) (x : M) : g.frame.deriv j q x = -(Complex.I * (A x j : ℂ)) * q x :=
      unit_phase_derivative hq h1 x (g.frame.vec j x)
    change g.frame.dirac (fun y j => B y j + A y j) (fun y => q y • u.spinor y) x = 0
    rw [dirac_phase g.frame A B hq hu.1 hA, show g.frame.dirac B u.spinor x = 0 from hu.2.2.1 x, smul_zero]
  · intro x j
    simpa only [gaugeChange,moment_unit_phase (h1 x)] using hu.2.2.2 x j

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Both contact eigenspinor lengths are intrinsic under a unit phase. -/
theorem lengths_gaugeChange {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
    (u : Configuration I M) (x : M) : alpha g (gaugeChange hq u) x = alpha g u x ∧
      beta g (gaugeChange hq u) x = beta g u x := by
  simp only [alpha,beta,gaugeChange,realPair_unit_phase (h1 x),moment_unit_phase (h1 x),and_self]

variable [T2Space M] [CompactSpace M] [BorelSpace M] [MeasureTheory.IsFiniteMeasure g.vol]

private theorem pairing_phase_zero {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hP : IsExteriorDerivative I P F) :
    pairing g (phaseConnection hq) F = 0 := by
  let Q := phaseConnection hq
  have hmag (x : M) (j : Fin 3) : g.frame.magnetic (frameExterior g.frame Q) x j = 0 := by
    rw [Frame.magnetic, frameExterior_derivative g.frame Q (g.frame.vec (j+1)) (g.frame.vec (j+2)) x]
    exact sub_eq_zero.mpr (phaseConnection_closed hq h1 _ _ _)
  rw [Submission.Obl.Weinstein__framedPrimitivePairing.framed_stokes g (frameExterior_derivative g.frame Q) hP]
  simp [pairing, hmag]

/-- The charge is preserved under all unitary gauge changes for an exact curvature. -/
theorem charge_gaugeChange {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
    (h : OneForm I (M := M)) (u : Configuration I M) (hu : IsExteriorDerivative I u.potential u.curvature) :
    charge g h (gaugeChange hq u) = charge g h u := by
  have hh := pairing_variation_left g u.potential (phaseConnection hq) u.curvature 1
  rw [one_smul, one_mul, pairing_phase_zero g hq h1 hu, add_zero] at hh
  change pairing g (u.potential + phaseConnection hq) u.curvature - _ = pairing g u.potential u.curvature - _
  rw [hh]
  rfl

end

end Submission.Obl.Weinstein__hessianSpectralWindows
