-- Adapted from this LOT tree, o070/x0183 at fb27250, PhaseTests.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, PhaseTests.lean.
-- Adapted from this LOT tree, o060/x0156 at 36a9027, PhaseTests.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticWeak

/-! # Weak phase tests for locally convergent physical fields -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PhaseTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onMeasured scalarBlock)
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology NNReal RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "P" => onMeasured g scalarBlock

/-- In a weak test the spinor multiplication may be put on the fixed test field.
The essential bound is required only on that smooth test. -/
theorem skew_test {F Z : ℝ × M → Variation} (hF : TimePath.Smooth I F) (hZ : TimePath.Smooth I Z)
    (t : ℝ) {S : ℝ≥0} (cap : path g hZ t ∈ CappedSource.cap g.vol S) :
    ⟪path g (smooth_phase hF) t,path g hZ t⟫ =
      -⟪CappedSource.pair g.vol S ⟨path g hZ t,cap⟩ (P (path g hF t)),path g hF t⟫ := by
  let U := fun p : ℝ × M => ((0:Fin 3 → ℝ),(Z p).2.1,(F p).2.2)
  have hU : TimePath.Smooth I U := contMDiff_const.prodMk_space
    ((spinPart.contDiff.contMDiff.comp hZ).prodMk_space (gaugePart.contDiff.contMDiff.comp hF))
  let d := TimePath.sectionAt g hF t
  have ps : P (path g hF t) = smoothAsLp g (ScalarRow.project g d) := by rw [at_slice,scalar_measured]
  have eqn : CappedSource.pair g.vol S ⟨path g hZ t,cap⟩ (P (path g hF t)) = path g (smooth_phase hU) t := by
    apply Lp.ext
    filter_upwards [CappedSource.pair_ae g.vol S (⟨path g hZ t,cap⟩ : CappedSource.cap g.vol S) (P (path g hF t)),
      CylinderCore.measured_ae g hZ.continuous t,smoothAsLp_ae g (ScalarRow.project g d),
      CylinderCore.measured_ae g (smooth_phase hU).continuous t] with x q z sc w
    change CappedSource.pair g.vol S ⟨path g hZ t,cap⟩ (P (path g hF t)) x = _
    change path g hZ t x = _ at z
    change path g (smooth_phase hU) t x = _ at w
    rw [q,ps,z,sc,w,ScalarRow.value]
    simp only [ContinuousLinearEquiv.symm_apply_apply,quadraticFiber_apply]
    apply congrArg fiberEquiv
    apply Prod.ext
    · funext j
      change (1/2:ℝ)*realPair (Complex.I • cliff j (Z (t,x)).2.1) (0:Spinor) = 0
      simp [realPair]
    · simp [KineticTests.phase]
      rfl
  rw [eqn,at_slice,at_slice,at_slice,at_slice,inner_measured,inner_measured,inner_eq,inner_eq]
  unfold l2Pair
  rw [← integral_neg]
  apply integral_congr_ae (.of_forall fun x => ?_)
  change fiberPair (0,(Complex.I*((F (t,x)).2.2:ℂ)) • (F (t,x)).2.1,0) (Z (t,x)) =
    -fiberPair (0,(Complex.I*((F (t,x)).2.2:ℂ)) • (Z (t,x)).2.1,0) (F (t,x))
  simp [fiberPair_apply,variationPair,realPair,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

/-- Local physical L² convergence suffices for the quadratic scalar-spinor term
tested against any fixed smooth field. -/
theorem integral_limit {F : ℕ → ℝ × M → Variation} {W Z : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W) (hZ : TimePath.Smooth I Z)
    (hc : Tendsto (fun n => path g (hF n)) atTop (𝓝 (path g hW))) (l r : ℝ) (hlr : l ≤ r) :
    Tendsto (fun n => ∫ t in l..r, ⟪path g (smooth_phase (hF n)) t,path g hZ t⟫) atTop
      (𝓝 (∫ t in l..r, ⟪path g (smooth_phase hW) t,path g hZ t⟫)) := by
  let clamp := fun t : ℝ => max l (min r t)
  have clamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have inside (t : ℝ) : clamp t ∈ Icc l r := ⟨le_max_left ..,max_le hlr (min_le_left ..)⟩
  have fixed (t : ℝ) (ht : t ∈ Icc l r) : clamp t = t := by
    simp only [clamp,min_eq_right ht.2,max_eq_right ht.1]
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := l) (b := r) |>.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (f := fun z => (Z z).2.1) hZ.continuous.snd.fst.continuousOn
  let S := B.toNNReal
  have cap (t : ℝ) (ht : t ∈ Icc l r) : path g hZ t ∈ CappedSource.cap g.vol S := by
    filter_upwards [CylinderCore.measured_ae g hZ.continuous t] with x hx
    change path g hZ t x = _ at hx
    rw [hx,ContinuousLinearEquiv.symm_apply_apply]
    exact (hB (t,x) ⟨ht,Set.mem_univ _⟩).trans (Real.le_coe_toNNReal _)
  let z : C(ℝ,CappedSource.cap g.vol S) := ⟨fun t => ⟨path g hZ (clamp t),cap _ (inside t)⟩,
    ((path g hZ).continuous.comp clamp_cont).subtype_mk _⟩
  let evaluate (y : C(ℝ,SectionL2 g)) (t : ℝ) := -⟪CappedSource.pair g.vol S (z t) (P (y t)),y t⟫
  have ce : Continuous (fun p : C(ℝ,SectionL2 g) × ℝ => evaluate p.1 p.2) :=
    (((CappedSource.continuous_pair g.vol S).comp ((z.continuous.comp continuous_snd).prodMk
      ((onMeasured g scalarBlock).continuous.comp continuous_eval))).inner (𝕜 := ℝ) continuous_eval).neg
  have cont : Continuous (fun y => ∫ t in l..r, evaluate y t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ce l r
  have identity {U : ℝ × M → Variation} (hU : TimePath.Smooth I U) :
      (∫ t in l..r, evaluate (path g hU) t) = ∫ t in l..r, ⟪path g (smooth_phase hU) t,path g hZ t⟫ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlr] at ht
    have hz : z t = ⟨path g hZ t,cap t ht⟩ := Subtype.ext (congrArg (path g hZ) (fixed t ht))
    simpa only [evaluate,hz] using (skew_test g hU hZ t (cap t ht)).symm
  have lim := (cont.tendsto (path g hW)).comp hc
  change Tendsto (fun n => ∫ t in l..r, evaluate (path g (hF n)) t) atTop
    (𝓝 (∫ t in l..r, evaluate (path g hW) t)) at lim
  simpa only [identity] using lim

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PhaseTests
