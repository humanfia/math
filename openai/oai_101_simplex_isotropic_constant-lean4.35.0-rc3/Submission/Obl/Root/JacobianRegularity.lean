import Submission.Obl.Root.WeakJacobianLimit

open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

lemma contDiff_coordinateJacobian {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (coordinateJacobian F) := by
  let J : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
      Matrix (Fin m) (Fin m) ℝ :=
    { toLinearMap :=
        { toFun := fun L i j => (L (PiLp.single 2 j 1)) i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := by
        apply continuous_pi
        intro i
        apply continuous_pi
        intro j
        exact (EuclideanSpace.proj i).continuous.comp
          (continuous_id.clm_apply continuous_const) }
  exact J.contDiff.comp (hF.fderiv_right (by norm_num))

lemma contDiff_matrix_inv {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ 1 A) (hu : ∀ x, IsUnit (A x)) :
    ContDiff ℝ 1 (fun x => (A x)⁻¹) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  have hi : ContDiffAt ℝ 1 (Ring.inverse : Matrix ι ι ℝ → _) (A x) := by
    simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse ℝ (hu x).unit
  have h := hi.comp x hA.contDiffAt
  convert h using 1
  funext y
  exact Matrix.nonsing_inv_eq_ringInverse _

lemma contDiff_inverseJacobian_entries {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 2 F) (hJ : ∀ x, (coordinateJacobian F x).PosDef) (i j : Fin m) :
    ContDiff ℝ 1 (fun x => (coordinateJacobian F x)⁻¹ i j) := by
  let ev : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M => M i j
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact ev.contDiff.comp
    (contDiff_matrix_inv (contDiff_coordinateJacobian hF) (fun x => (hJ x).isUnit))

end Submission.Obl.Root
