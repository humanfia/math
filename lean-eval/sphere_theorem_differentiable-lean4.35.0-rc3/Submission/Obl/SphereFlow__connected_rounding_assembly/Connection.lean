import Submission.Obl.SphereFlow__connected_rounding_assembly.Open
import Submission.Obl.SphereFlow__connection_regularity

set_option linter.unusedSectionVars false

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connected_rounding_assembly

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]
  (U : Opens M)

def restrictCov (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I E (TangentSpace I : U → Type _) where
  toFun X x := cov (extendField U X) x.val
  isCovariantDerivativeOnUniv := {
    add := by
      intro X Y x hX hY _
      change cov (extendField U (X + Y)) x.val = _
      rw [extendField_add]
      exact cov.isCovariantDerivativeOnUniv.add
        (mdifferentiableAt_extendField U X x hX) (mdifferentiableAt_extendField U Y x hY)
    leibniz := by
      intro X f x hX hf _
      have hf' := mdifferentiableAt_extendFun U f x hf
      have hd : mvfderiv I (extendFun U f) x.val = mvfderiv I f x := by
        have h := (mvfderiv_restrict U (extendFun U f) x hf').symm
        simp only [extendFun_val] at h
        exact h
      change cov (extendField U (f • X)) x.val = _
      rw [extendField_smul]
      have h := cov.isCovariantDerivativeOnUniv.leibniz
        (mdifferentiableAt_extendField U X x hX) hf'
      simp only [extendFun_val, extendField_val, hd] at h
      exact h }

lemma restrictCov_restrict (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : (x : M) → TangentSpace I x) (x : U)
    (hX : MDifferentiableAt I I.tangent (T% X) x.val) :
    restrictCov U cov (fun y ↦ X y.val) x = cov X x.val := by
  apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
  · exact mdifferentiableAt_extendField U _ x ((mdifferentiableAt_restrict_iff U X x).mpr hX)
  · exact hX
  · exact Filter.univ_mem
  · exact extendField_restrict U X x

lemma restrictCov_torsion (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (ht : cov.torsion = 0) : (restrictCov U cov).torsion = 0 := by
  apply (restrictCov U cov).torsion_eq_zero_iff.mpr
  intro X Y x hX hY
  have hX' := mdifferentiableAt_extendField U X x hX
  have hY' := mdifferentiableAt_extendField U Y x hY
  have h := cov.torsion_eq_zero_iff.mp ht hX' hY'
  have hb := mlieBracket_restrict U (extendField U X) (extendField U Y) x hX' hY'
  simp only [extendField_val] at h hb
  exact h.trans hb.symm

lemma restrictCov_curv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (X Y Z : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : U) :
    LeanEval.Geometry.SphereTheorem.curv (restrictCov U cov)
      (fun y ↦ X y.val) (fun y ↦ Y y.val) (fun y ↦ Z y.val) x =
      LeanEval.Geometry.SphereTheorem.curv cov X Y Z x.val := by
  have hcZ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov Z y)) := by
    exact contMDiffOn_univ.mp (hc.contMDiff.contMDiff (by simpa using hZ.contMDiffOn))
  have hZY : ContMDiff I I.tangent ∞ (T% (fun y ↦ cov Z y (Y y))) :=
    hcZ.clm_bundle_apply hY
  have hZX : ContMDiff I I.tangent ∞ (T% (fun y ↦ cov Z y (X y))) :=
    hcZ.clm_bundle_apply hX
  have hresZ : (fun y : U ↦ restrictCov U cov (fun z ↦ Z z.val) y) =
      (fun y : U ↦ cov Z y.val) := by
    funext y
    exact restrictCov_restrict U cov Z y ((hZ y.val).mdifferentiableAt (by simp))
  unfold LeanEval.Geometry.SphereTheorem.curv
  simp only [hresZ]
  have h1 := congrArg (fun L : E →L[ℝ] E ↦ L (X x.val))
    (restrictCov_restrict U cov (fun y ↦ cov Z y (Y y)) x
      ((hZY x.val).mdifferentiableAt (by simp)))
  have h2 := congrArg (fun L : E →L[ℝ] E ↦ L (Y x.val))
    (restrictCov_restrict U cov (fun y ↦ cov Z y (X y)) x
      ((hZX x.val).mdifferentiableAt (by simp)))
  have h3 := congrArg (fun v : E ↦ cov Z x.val v)
    (mlieBracket_restrict U X Y x ((hX x.val).mdifferentiableAt (by simp))
      ((hY x.val).mdifferentiableAt (by simp)))
  exact congrArg₂ (fun a b : E ↦ a - b) (congrArg₂ (fun a b : E ↦ a - b) h1 h2) h3

end
end Submission.Obl.SphereFlow__connected_rounding_assembly
