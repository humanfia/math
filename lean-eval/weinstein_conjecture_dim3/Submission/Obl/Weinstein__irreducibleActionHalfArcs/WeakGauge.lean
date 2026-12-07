import Submission.Obl.Weinstein__irreducibleActionHalfArcs.ScalarGraph
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugePeriodic
import Mathlib.MeasureTheory.Function.Holder

/-! # Attainment of physical gauge distance in the scalar Sobolev space -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert HessianGradient MeasureTheory Set Filter Function
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

def circlePhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

private theorem phase_lip : LipschitzWith 1 (fun t : ℝ => circlePhase t - 1) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => circlePhase t - 1) (circlePhase t * Complex.I) t := by
    simpa only [circlePhase,id_eq,Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp.sub_const 1)
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv, nnNorm_mul, Complex.nnNorm_I, mul_one]
  exact (Complex.nnNorm_exp_ofReal_mul_I _).le

private theorem phase_zero : circlePhase 0 - 1 = 0 := by simp [circlePhase]

private theorem phase_periodic (t : ℝ) (n : ℤ) : circlePhase (t + (n:ℝ) * (2*Real.pi)) = circlePhase t := by
  simp only [circlePhase,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,
    add_mul,Complex.exp_add,mul_assoc]
  rw [← mul_assoc (2:ℂ) _ Complex.I,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Read the scalar gauge angle from the physical section. -/
def angleRow : Fiber →L[ℝ] ℝ := gaugePart.comp fiberEquiv.symm.toContinuousLinearMap

private theorem angleRow_scalar (t : ℝ) : angleRow (fiberEquiv (0,0,t)) = t := by simp [angleRow]

/-- Embed a spinor in the Euclidean field metric. -/
def spinFiber : Spinor →L[ℝ] Fiber :=
  fiberEquiv.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (Spinor × ℝ)).comp
    (ContinuousLinearMap.inl ℝ Spinor ℝ))

theorem physical_inner_pair (v w : Variation) :
    inner ℝ (fiberEquiv v) (fiberEquiv w) = variationPair v w := by
  have h := physical_norm_sq (v+w)
  rw [map_add,norm_add_sq_real,physical_norm_sq,physical_norm_sq] at h
  simp only [map_add,add_apply] at h
  rw [← SpectralBands.fiberPair_apply]
  linarith only [h,HessianGradient.fiberPair_comm v w]

section Phase
variable {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]

/-- Exponentiation is a continuous map of L² fields since the unit phase is Lipschitz. -/
def phaseField (w : Lp Fiber 2 μ) : Lp ℂ 2 μ :=
  phase_lip.compLp phase_zero (angleRow.compLpL 2 μ w) + Lp.const 2 μ 1

theorem phaseField_ae (w : Lp Fiber 2 μ) :
    ⇑(phaseField μ w) =ᵐ[μ] fun x => circlePhase (angleRow (w x)) := by
  let f := angleRow.compLpL 2 μ w
  filter_upwards [Lp.coeFn_add (phase_lip.compLp phase_zero f) (Lp.const 2 μ (1:ℂ)),
    phase_lip.coeFn_compLp phase_zero f,Lp.coeFn_const 2 μ (1:ℂ),angleRow.coeFn_compLpL w] with x h₁ h₂ h₃ h₄
  change (phase_lip.compLp phase_zero f + Lp.const 2 μ (1:ℂ) : Lp ℂ 2 μ) x = _
  rw [h₁,Pi.add_apply,h₂,h₃]
  change circlePhase (f x) - 1 + 1 = _
  rw [sub_add_cancel,h₄]

theorem phaseField_continuous : Continuous (phaseField μ) :=
  (phase_lip.continuous_compLp phase_zero |>.comp (angleRow.compLpL 2 μ).continuous).add continuous_const

abbrev smulSpin := ContinuousLinearMap.lsmul ℝ (E := Spinor) ℂ

/-- The gauged spinor as an L² spinor field. -/
def gaugedSpin (Q : Lp Spinor ⊤ μ) (w : Lp Fiber 2 μ) : Lp Spinor 2 μ :=
  smulSpin.holderL μ 2 ⊤ 2 (phaseField μ w) Q

theorem gaugedSpin_ae (Q : Lp Spinor ⊤ μ) (w : Lp Fiber 2 μ) :
    ⇑(gaugedSpin μ Q w) =ᵐ[μ] fun x => circlePhase (angleRow (w x)) • Q x := by
  filter_upwards [smulSpin.coeFn_holder (r := 2) (phaseField μ w) Q,phaseField_ae μ w] with x h₁ h₂
  exact h₁.trans (congrArg (· • Q x) h₂)

/-- Physical spinor displacement after a real Sobolev gauge. -/
def rotatedField (P : Lp Spinor 2 μ) (Q : Lp Spinor ⊤ μ) (w : Lp Fiber 2 μ) : Lp Fiber 2 μ :=
  spinFiber.compLpL 2 μ (gaugedSpin μ Q w - P)

theorem rotatedField_continuous (P : Lp Spinor 2 μ) (Q : Lp Spinor ⊤ μ) :
    Continuous (rotatedField μ P Q) :=
  (spinFiber.compLpL 2 μ).continuous.comp
    (((smulSpin.holderL μ 2 ⊤ 2).continuous.comp (phaseField_continuous μ)).clm_apply continuous_const |>.sub continuous_const)

theorem rotatedField_ae (P : Lp Spinor 2 μ) (Q : Lp Spinor ⊤ μ) (w : Lp Fiber 2 μ) :
    ⇑(rotatedField μ P Q w) =ᵐ[μ] fun x => fiberEquiv (0,circlePhase (angleRow (w x)) • Q x - P x,0) := by
  let q := phaseField μ w
  let R := smulSpin.holderL μ 2 ⊤ 2 q Q
  filter_upwards [spinFiber.coeFn_compLpL (R-P),Lp.coeFn_sub R P,smulSpin.coeFn_holder (r := 2) q Q,
    phaseField_ae μ w] with x h₁ h₂ h₃ h₄
  change spinFiber.compLpL 2 μ (R-P) x = _
  rw [h₁,h₂,Pi.sub_apply,show R x = q x • Q x from h₃,h₄]
  rfl

end Phase

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
  [IsFiniteMeasure g.vol]

omit [ConnectedSpace M] [I.Boundaryless] in
private theorem phaseField_period (x : scalarGraph g hu) (n : ℤ) :
    phaseField g.vol (scalarValue g hu (x+(n:ℝ) • anglePeriod g hu)) =
      phaseField g.vol (scalarValue g hu x) := by
  let J := scalarValue g hu
  let e := anglePeriod g hu
  change phaseField g.vol (J (x+(n:ℝ) • e)) = phaseField g.vol (J x)
  rw [map_add,map_smul]
  apply Lp.ext
  have he : ⇑(J e) =ᵐ[g.vol] fun _ => fiberEquiv (0,0,2*Real.pi) :=
    scalarTest_value g hu (contMDiff_const (c := 2*Real.pi))
  filter_upwards [phaseField_ae g.vol (J x+(n:ℝ) • J e),phaseField_ae g.vol (J x),
    Lp.coeFn_add (J x) ((n:ℝ) • J e),Lp.coeFn_smul (n:ℝ) (J e),he] with y h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,Pi.add_apply,h₄,Pi.smul_apply,h₅,map_add,map_smul,angleRow_scalar,smul_eq_mul,phase_periodic]

/-- The least squared physical distance to a gauge orbit is attained in H¹.
B is the initial connection displacement in the physical L² space. -/
theorem exists_weak_gauge_min (B : SectionL2 g) (P : Lp Spinor 2 g.vol) (Q : Lp Spinor ⊤ g.vol) :
    ∃ x : scalarGraph g hu, ∀ y : scalarGraph g hu,
      ‖scalarAction g hu x+B‖^2 + ‖rotatedField g.vol P Q (scalarValue g hu x)‖^2 ≤
      ‖scalarAction g hu y+B‖^2 + ‖rotatedField g.vol P Q (scalarValue g hu y)‖^2 := by
  let : CompleteSpace (scalarGraph g hu) := scalarGraph_complete g hu
  obtain ⟨x,hx⟩ := periodic_graph_minimum (scalarValue g hu) (scalarAction g hu) (-B)
    (fun w => ‖rotatedField g.vol P Q w‖^2) (scalarValue_compact g hu) (scalarGraph_inner g hu)
    ((rotatedField_continuous g.vol P Q).norm.pow 2) (fun _ => sq_nonneg _)
    (anglePeriod g hu) (anglePeriod_action g hu) (scalarAction_kernel g hu) (by
      intro x n
      simp only [rotatedField,gaugedSpin,phaseField_period])
  exact ⟨x,fun y => by simpa only [sub_neg_eq_add] using hx y⟩

section Variation
omit [ConnectedSpace M] [I.Boundaryless]

private def multiplier (R : Lp Spinor 2 g.vol) : C(M,ℂ) →L[ℝ] Lp Spinor 2 g.vol :=
  ((smulSpin.holderL g.vol ⊤ 2 2).flip R).comp (ContinuousMap.toLp ⊤ g.vol ℝ)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem multiplier_ae (R : Lp Spinor 2 g.vol) (v : C(M,ℂ)) :
    ⇑(multiplier g R v) =ᵐ[g.vol] fun x => v x • R x := by
  filter_upwards [smulSpin.coeFn_holder (r := 2) (ContinuousMap.toLp ⊤ g.vol ℝ v) R,
    v.coeFn_toLp (p := ⊤) g.vol (𝕜 := ℝ)] with x h₁ h₂
  exact h₁.trans (congrArg (· • R x) h₂)

private def imagAngle {φ : M → ℝ} (hφ : Continuous φ) : C(M,ℂ) :=
  ⟨fun x => (φ x : ℂ) * Complex.I, (Complex.continuous_ofReal.comp hφ).mul continuous_const⟩

omit [MeasurableSpace M] [BorelSpace M] in
private theorem exp_imagAngle {φ : M → ℝ} (hφ : Continuous φ) (t : ℝ) (x : M) :
    (NormedSpace.exp (t • imagAngle hφ)) x = circlePhase (t * φ x) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℂ x) (ContinuousMap.evalCLM ℝ x).continuous (t • imagAngle hφ)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.trans ?_
  change Complex.exp (t • ((φ x:ℂ)*Complex.I)) = _
  simp only [circlePhase,Complex.ofReal_mul,Complex.real_smul,mul_assoc]

private theorem gaugedSpin_line {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (Q : Lp Spinor ⊤ g.vol) (w : scalarGraph g hu) (t : ℝ) :
    gaugedSpin g.vol Q (scalarValue g hu (w+t • scalarTest g hu hφ)) =
      multiplier g (gaugedSpin g.vol Q (scalarValue g hu w)) (NormedSpace.exp (t • imagAngle hφ.continuous)) := by
  let J := scalarValue g hu
  let d := scalarTest g hu hφ
  change gaugedSpin g.vol Q (J (w+t • d)) = _
  rw [map_add,map_smul]
  apply Lp.ext
  filter_upwards [gaugedSpin_ae g.vol Q (J w + t • J d),
    multiplier_ae g (gaugedSpin g.vol Q (J w)) (NormedSpace.exp (t • imagAngle hφ.continuous)),
    gaugedSpin_ae g.vol Q (J w), Lp.coeFn_add (J w) (t • J d), Lp.coeFn_smul t (J d),
    scalarTest_value g hu hφ] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,Pi.add_apply,h₅,Pi.smul_apply,h₆,map_add,map_smul,angleRow_scalar,smul_eq_mul,exp_imagAngle]
  simp only [circlePhase,Complex.ofReal_add,add_mul,Complex.exp_add,smul_smul]
  rw [mul_comm]

/-- The weak Euler equation against any smooth real phase test. The first
inner product pairs the corrected potential with the negative test gradient. -/
theorem weak_gauge_euler (B : SectionL2 g) (P : Lp Spinor 2 g.vol) (Q : Lp Spinor ⊤ g.vol)
    {w : scalarGraph g hu}
    (hmin : ∀ y : scalarGraph g hu, ‖scalarAction g hu w+B‖^2 + ‖rotatedField g.vol P Q (scalarValue g hu w)‖^2 ≤
      ‖scalarAction g hu y+B‖^2 + ‖rotatedField g.vol P Q (scalarValue g hu y)‖^2)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    inner ℝ (scalarAction g hu w+B) (scalarAction g hu (scalarTest g hu hφ)) +
      ∫ x, φ x * realPair (Complex.I • P x) ((gaugedSpin g.vol Q (scalarValue g hu w)) x - P x) ∂g.vol = 0 := by
  let J := scalarValue g hu
  let T := scalarAction g hu
  let d := scalarTest g hu hφ
  let χ := imagAngle hφ.continuous
  let R := gaugedSpin g.vol Q (J w)
  let F := fun t : ℝ => ‖T (w+t • d) + B‖^2 + ‖rotatedField g.vol P Q (J (w+t • d))‖^2
  have hloc : IsLocalMin F 0 := by
    apply Eventually.of_forall
    intro t
    simpa only [F,zero_smul,add_zero] using hmin (w+t • d)
  have h₁ : HasDerivAt (fun t : ℝ => T (w+t • d) + B) (T d) 0 := by
    simp only [map_add,map_smul]
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (T d)).const_add (T w)).add_const B
  have hχ : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • χ)) χ 0 := by
    simpa using hasDerivAt_exp_smul_const χ (0:ℝ)
  let D := spinFiber.compLpL 2 g.vol (multiplier g R χ)
  have h₂ : HasDerivAt (fun t : ℝ => rotatedField g.vol P Q (J (w+t • d))) D 0 := by
    have hh := (spinFiber.compLpL 2 g.vol).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (((multiplier g R).hasFDerivAt.comp_hasDerivAt _ hχ).sub_const P)
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      congrArg (fun S => spinFiber.compLpL 2 g.vol (S-P)) (gaugedSpin_line g hu hφ Q w t))
  have grad := hloc.hasDerivAt_eq_zero (h₁.norm_sq.add h₂.norm_sq)
  simp only [zero_smul,add_zero] at grad
  have hspin : inner ℝ (rotatedField g.vol P Q (J w)) D =
      ∫ x, φ x * realPair (Complex.I • P x) (R x-P x) ∂g.vol := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spinFiber.coeFn_compLpL (R-P),Lp.coeFn_sub R P,
      spinFiber.coeFn_compLpL (multiplier g R χ),multiplier_ae g R χ] with x h₁ h₂ h₃ h₄
    change inner ℝ (spinFiber.compLpL 2 g.vol (R-P) x) (spinFiber.compLpL 2 g.vol (multiplier g R χ) x) = _
    rw [h₁,h₂,Pi.sub_apply,h₃,h₄]
    change inner ℝ (fiberEquiv (0,R x-P x,0)) (fiberEquiv (0,χ x • R x,0)) = _
    rw [physical_inner_pair]
    simp only [variationPair,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
    change realPair (R x-P x) (((φ x:ℂ)*Complex.I) • R x) = _
    simp [realPair,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,Complex.sub_im,smul_eq_mul]
    ring
  change inner ℝ (T w+B) (T d) + _ = 0
  rw [hspin] at grad
  linarith only [grad]

end Variation
end Submission.Obl.Weinstein__irreducibleActionHalfArcs
