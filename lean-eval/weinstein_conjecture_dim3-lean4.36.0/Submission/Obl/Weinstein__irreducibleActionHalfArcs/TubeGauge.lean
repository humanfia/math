import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeBootstrap
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SliceEstimate

/-! # A smooth centered Coulomb representative for every sufficiently close monopole -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

set_option backward.isDefEq.respectTransparency false

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve Submission.Lib.MonopoleCoulomb Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert HessianGradient SpectralBands MeasureTheory Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private theorem circlePhase_unit (v : ℝ) : circlePhase v * star (circlePhase v) = 1 := by
  change circlePhase v * (starRingEnd ℂ) (circlePhase v) = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖circlePhase v‖ = 1 from Complex.norm_exp_ofReal_mul_I v]
  norm_num

private theorem angle_connection (f : Frame I M) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (j : Fin 3) (x : M) :
    f.components (phaseConnection (circlePhase_smooth.contMDiff.comp hθ)) x j = -f.deriv j θ x := by
  let q := fun y => circlePhase (θ y)
  let hq := circlePhase_smooth.contMDiff.comp hθ
  let K := f.components (phaseConnection hq) x j
  let v := f.deriv j θ x
  have h₁ : f.deriv j q x = -(Complex.I * (K:ℂ)) * q x :=
    unit_phase_derivative hq (fun y => circlePhase_unit (θ y)) x (f.vec j x)
  have h₂ : f.deriv j q x = (v:ℂ) * (Complex.I * q x) := circlePhase_frame_deriv f hθ j x
  have hn : q x ≠ 0 := Complex.exp_ne_zero _
  have heq : (v:ℂ) * Complex.I * q x = (-(K:ℂ)) * Complex.I * q x := by
    calc
      _ = (v:ℂ) * (Complex.I * q x) := mul_assoc .. 
      _ = _ := by rw [← h₂,h₁]; ring
  have hc := mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hn heq)
  have hreal : v = -K := congrArg Complex.re hc
  exact neg_eq_iff_eq_neg.mp hreal.symm

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r s : ℝ} {u w : Configuration I M}

private def connectionDifference (u w : Configuration I M) : Domain g := by
  have hb (P : OneForm I (M := M)) : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components P) :=
    contMDiff_pi_module_iff.mpr fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)
  exact ofSmooth g (v := fun x => (g.frame.components w.potential x-g.frame.components u.potential x,0,0))
    (((hb _).sub (hb _)).prodMk_space contMDiff_const)

private def spinMap (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) : C(M,Spinor) :=
  ⟨fun x => Real.sqrt (2*r) • u.spinor x,((Real.sqrt (2*r) • ContinuousLinearMap.id ℝ Spinor).continuous.comp hu.continuous)⟩

omit [MeasurableSpace M] in
private theorem spinMap_smooth (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (spinMap r hu) :=
  (Real.sqrt (2*r) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu

private def angleDisplacement (r : ℝ) (u : Configuration I M) (s : ℝ) (w : Configuration I M)
    (θ : M → ℝ) (x : M) : Variation :=
  (fun j => -g.frame.deriv j θ x + (g.frame.components w.potential x j - g.frame.components u.potential x j),
   circlePhase (θ x) • (Real.sqrt (2*s) • w.spinor x) - Real.sqrt (2*r) • u.spinor x,0)

private theorem angleDisplacement_zero (r s : ℝ) (u w : Configuration I M) (x : M) :
    angleDisplacement g r u s w (fun _ => 0) x = physicalDifference g r u s w x := by
  have hz (j) : g.frame.deriv j (fun _ : M => (0:ℝ)) x = 0 := by simp [Frame.deriv,mfderiv_const]
  simp only [angleDisplacement,physicalDifference,hz,neg_zero,zero_add,circlePhase,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_smul]
  rfl

private theorem angleDisplacement_gauge (r s : ℝ) (u w : Configuration I M) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (x : M) :
    angleDisplacement g r u s w θ x =
      physicalDifference g r u s (gaugeChange (circlePhase_smooth.contMDiff.comp hθ) w) x := by
  apply Prod.ext
  · funext j
    change -g.frame.deriv j θ x + (_-_) = g.frame.components w.potential x j +
      g.frame.components (phaseConnection (circlePhase_smooth.contMDiff.comp hθ)) x j - _
    rw [angle_connection g.frame hθ]
    abel
  · refine Prod.ext ?_ rfl
    exact congrArg (· - Real.sqrt (2*r) • u.spinor x) (smul_comm (circlePhase (θ x)) (Real.sqrt (2*s)) _)

private theorem physical_separate (b : Fin 3 → ℝ) (z : Spinor) :
    inner ℝ (fiberEquiv (b,0,0)) (fiberEquiv (b,0,0)) +
    inner ℝ (fiberEquiv (0,z,0)) (fiberEquiv (0,z,0)) = ‖fiberEquiv (b,z,0)‖^2 := by
  rw [physical_inner_pair,physical_inner_pair,physical_norm_sq,fiberPair_apply]
  simp [variationPair,realPair]

private theorem sum_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (B R : Lp Fiber 2 μ) :
    ‖B‖^2 + ‖R‖^2 = ∫ x, inner ℝ (B x) (B x) + inner ℝ (R x) (R x) ∂μ := by
  calc
    _ = inner ℝ B B + inner ℝ R R := congrArg₂ (·+·) (real_inner_self_eq_norm_sq B).symm (real_inner_self_eq_norm_sq R).symm
    _ = _ := (integral_add (L2.integrable_inner (𝕜 := ℝ) B B) (L2.integrable_inner (𝕜 := ℝ) R R)).symm

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M]

private theorem smooth_gauge_energy [IsFiniteMeasure g.vol]
    (r s : ℝ) (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor)
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) :
    gaugeEnergy g hu (connectionDifference g u w) (spinMap r hu) (spinMap s hw) (scalarTest g hu hθ) =
      ∫ x, ‖fiberEquiv (angleDisplacement g r u s w θ x)‖^2 ∂g.vol := by
  let b := connectionDifference g u w
  let d := scalarTest g hu hθ
  let P := spinMap r hu
  let Q := spinMap s hw
  let R := rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) (ContinuousMap.toLp ⊤ g.vol ℝ Q) (scalarValue g hu d)
  let B := scalarAction g hu d + smoothAsLp g b
  change ‖B‖^2 + ‖R‖^2 = _
  rw [sum_norm_sq B R]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (scalarAction g hu d) (smoothAsLp g b), scalarTest_action g hu hθ,
    smoothAsLp_ae g b,rotatedField_ae g.vol (ContinuousMap.toLp 2 g.vol ℝ P)
      (ContinuousMap.toLp ⊤ g.vol ℝ Q) (scalarValue g hu d),scalarTest_value g hu hθ,
    P.coeFn_toLp (p := 2) g.vol (𝕜 := ℝ),Q.coeFn_toLp (p := ⊤) g.vol (𝕜 := ℝ)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change inner ℝ (B x) (B x) + inner ℝ (R x) (R x) = _
  have hb : B x = fiberEquiv (fun j => -g.frame.deriv j θ x +
      (g.frame.components w.potential x j - g.frame.components u.potential x j),0,0) := by
    rw [show B x = scalarAction g hu d x + smoothAsLp g b x from h₁,h₂,h₃,← map_add]
    apply congrArg fiberEquiv
    change (_, (0:Spinor)+0,(0:ℝ)+0) = _
    simp only [add_zero]
    rfl
  have hs : R x = fiberEquiv (0,circlePhase (θ x) • Q x - P x,0) := by
    change rotatedField _ _ _ _ x = _
    rw [h₄,h₅,h₆,h₇,angleRow,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hb,hs]
  exact physical_separate .. 

variable [ConnectedSpace M] [I.Boundaryless]

/-- A smooth phase representative with the centered gauge row zero has at most
the physical distance of the original field. -/
theorem centered_gauge_minimum (hu : Solves g h r u) (hw : Solves g h s w) :
    ∃ v, PhaseRelated w v ∧ Solves g h s v ∧
      (∀ x, (hessian g r u 1 (physicalDifference g r u s v) x).2.2 = 0) ∧
      distanceSq g r u s v ≤ distanceSq g r u s w := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let b := connectionDifference g u w
  let A := operator g hu.1 0 0
  let P := spinMap r hu.1
  let Q := spinMap s hw.1
  obtain ⟨θ,hθ,hle,hrow⟩ := exists_minimizing_angle g hu.1 b (spinMap_smooth r hu.1) (spinMap_smooth s hw.1)
  let q := fun y => circlePhase (θ y)
  have hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q := circlePhase_smooth.contMDiff.comp hθ
  have hq1 (x) : q x * star (q x) = 1 := circlePhase_unit _
  let v := gaugeChange hq w
  refine ⟨v,⟨q,hq,hq1,rfl,fun _ => rfl,fun _ _ => rfl⟩,solves_gaugeChange g hq hq1 hw,?_,?_⟩
  · let d := scalarDomain g hθ
    have hform : (fun x => (field g (A d + b) x).1) = fun x => (physicalDifference g r u s v x).1 := by
      funext x
      rw [← angleDisplacement_gauge g r s u w hθ, map_add]
      change (hessian g 0 u 0 (fun y => (0,0,θ y)) x).1 + _ = _
      rw [scalar_hessian]
      rfl
    intro x
    have hh := hrow x
    change (hessian g 0 u 0 (field g (A d+b)) x).2.2 + _ = 0 at hh
    rw [hessian_at_zero] at hh
    change g.frame.divergence (fun y => (field g (A d+b) y).1) x +
      realPair (Complex.I • P x) (q x • Q x-P x) = 0 at hh
    rw [hform] at hh
    change g.frame.divergence _ x + realPair (Complex.I • ((1 * Real.sqrt (2*r)) • u.spinor x))
      (Real.sqrt (2*s) • (q x • w.spinor x) - P x) = 0
    rw [one_mul,smul_comm (Real.sqrt (2*s)) (q x)]
    exact hh
  · change gaugeEnergy g hu.1 (connectionDifference g u w) (spinMap r hu.1) (spinMap s hw.1) _ ≤ _ at hle
    rw [smooth_gauge_energy,smooth_gauge_energy] at hle
    simp_rw [angleDisplacement_gauge g r s u w hθ,angleDisplacement_zero] at hle
    exact hle

/-- Every sufficiently close smooth solution admits a phase gauge in the
prescribed centered Coulomb graph ball. -/
theorem tube_coulomb_slice (hr : 0 < r) (hu : Solves g h r u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ s in 𝓝 r, ∀ w : Configuration I M, IrreducibleAt g h s w →
      InTube g.frame u w δ → ∃ v, PhaseRelated w v ∧ InGraphSlice g r u s v ε := by
  obtain ⟨δ,hδ,hs⟩ := graphSlice_of_distance_le g hu hr hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs] with s hball
  intro w hw htube
  obtain ⟨v,hphase,hsol,hrow,hle⟩ := centered_gauge_minimum g hu hw.1
  exact ⟨v,hphase,hball w v htube hphase hsol hrow hle⟩

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
