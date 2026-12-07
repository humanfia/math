import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.CenterChart

/-! # The spin Dirac operator on parameterized columns -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)
  {P H' N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {J : ModelWithCorners ℝ P H'} [IsManifold J ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A spatial frame derivative of a smooth family is smooth in its parameters
and base point. -/
theorem frame_deriv_parameter {F : N → M → V} {q : N → M} {p : N}
    (hF : ContMDiffAt (J.prod I) 𝓘(ℝ,V) ∞ (Function.uncurry F) (p,q p))
    (hq : ContMDiffAt J I ∞ q p) (j : Fin 3) :
    ContMDiffAt J 𝓘(ℝ,V) ∞ (fun z => f.deriv j (F z) (q z)) p := by
  have hd := hF.mfderiv F q hq (m := ∞) (by simp)
  have hv := ((f.vec j).contMDiff (q p)).comp p hq
  have hb := hF.comp p (contMDiffAt_id.prodMk hq)
  have htotal := ContMDiffAt.clm_apply_of_inCoordinates hd hv hb
  exact (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ,V)).contMDiffAt.comp p htotal

/-- Apply the spin Dirac operator to an endomorphism field, column by column. -/
def matrixDirac (Q : OneForm I (M := M)) (K : M → SpinEnd) (y : M) : SpinEnd :=
  (∑ j, (cliffL j).comp (f.deriv j K y + imagCoeff (f.components Q y j) • K y)) +
    (diracCorrection f y).comp (K y)

theorem matrixDirac_apply (Q : OneForm I (M := M)) {K : M → SpinEnd}
    (hK : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ K) (y : M) (v : Spinor) :
    matrixDirac f Q K y v = f.dirac (f.components Q) (fun y' => K y' v) y := by
  have hd (j : Fin 3) : f.deriv j (fun y' => K y' v) y = f.deriv j K y v :=
    frame_deriv_linear f (spinEval.flip v) hK j y
  simp only [matrixDirac,dirac_decomposition,diracPrincipal,spinCov,hd,
    add_apply,sum_apply,ContinuousLinearMap.comp_apply,smul_apply]

theorem matrixDirac_square_apply (Q : OneForm I (M := M)) {K : M → SpinEnd}
    (hK : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ K) (hD : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ (matrixDirac f Q K))
    (y : M) (v : Spinor) :
    matrixDirac f Q (matrixDirac f Q K) y v = f.dirac (f.components Q)
      (f.dirac (f.components Q) (fun w => K w v)) y := by
  rw [matrixDirac_apply f Q hD]
  apply congrArg (fun a : M → Spinor => f.dirac (f.components Q) a y)
  exact funext fun w => matrixDirac_apply f Q hK w v

private theorem spin_comp_smooth : ContDiff ℝ ∞ (fun p : SpinEnd × SpinEnd => p.1.comp p.2) :=
  (show ContDiff ℂ ∞ (fun p : SpinEnd × SpinEnd => p.1.comp p.2) from
    contDiff_fst.clm_comp contDiff_snd).restrict_scalars ℝ

/-- Joint smoothness of the actual matrix Dirac derivative in a family. -/
theorem matrixDirac_joint [CompleteSpace E] (Q : OneForm I (M := M))
    {K : N → M → SpinEnd} {p : N} {y : M}
    (hK : ContMDiffAt (J.prod I) 𝓘(ℝ,SpinEnd) ∞ (Function.uncurry K) (p,y)) :
    ContMDiffAt (J.prod I) 𝓘(ℝ,SpinEnd) ∞ (fun a : N × M => matrixDirac f Q (K a.1) a.2) (p,y) := by
  let F (a : N × M) (w : M) := K a.1 w
  have hF : ContMDiffAt ((J.prod I).prod I) 𝓘(ℝ,SpinEnd) ∞ (Function.uncurry F) ((p,y),y) :=
    hK.comp (f := fun a : (N × M) × M => (a.1.1,a.2)) ((p,y),y)
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hQ (j : Fin 3) : ContMDiffAt (J.prod I) 𝓘(ℝ,ℂ) ∞
      (fun a : N × M => imagCoeff (f.components Q a.2 j)) (p,y) := by
    have hc : ContMDiff I 𝓘(ℝ) ∞ (fun w => f.components Q w j) :=
      Submission.Lib.ReebFlow.contMDiff_oneForm_apply Q (f.vec j)
    exact (imagCoeff.contDiff.contMDiff.comp hc).contMDiffAt.comp (p,y) contMDiffAt_snd
  apply ContMDiffAt.add
  · apply ContMDiffAt.sum
    intro j _
    have hv : ContMDiffAt (J.prod I) 𝓘(ℝ,SpinEnd) ∞ (fun a : N × M =>
        imagCoeff (f.components Q a.2 j) • K a.1 a.2) (p,y) :=
      (ContinuousLinearMap.lsmul ℝ ℂ (E := SpinEnd)).isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt.comp
        (p,y) ((hQ j).prodMk_space hK)
    have hder := frame_deriv_parameter f hF (q := Prod.snd) contMDiffAt_snd j
    exact spin_comp_smooth.contMDiff.contMDiffAt.comp (p,y)
      ((contMDiffAt_const (c := cliffL j)).prodMk_space (hder.add hv))
  · have hZ : ContMDiffAt (J.prod I) 𝓘(ℝ,SpinEnd) ∞
        (fun a : N × M => diracCorrection f a.2) (p,y) :=
      (smooth_diracCorrection f y).comp (f := Prod.snd) (p,y) contMDiffAt_snd
    exact spin_comp_smooth.contMDiff.contMDiffAt.comp (p,y) (hZ.prodMk_space hK)

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
