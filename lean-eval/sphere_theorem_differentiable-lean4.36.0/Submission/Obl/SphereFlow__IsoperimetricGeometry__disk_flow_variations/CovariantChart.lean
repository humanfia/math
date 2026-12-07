import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ChartVectorField

open Set Filter Bundle CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (partialChartField contMDiffOn_partialChartField partialChartField_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

noncomputable def chartConnectionTerm (p v w : ℝ × ℝ) : TangentSpace I (φ p) :=
  w.1 • cov (partialChartField φ (1, 0)) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) +
    w.2 • cov (partialChartField φ (0, 1)) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)

set_option backward.isDefEq.respectTransparency false in
theorem cov_planarChartField {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v : ℝ × ℝ) :
    cov (planarChartField φ X) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (fderiv ℝ X p v) + chartConnectionTerm cov φ p v (X p) := by
  let P := partialChartField φ ((1, 0) : ℝ × ℝ)
  let Q := partialChartField φ ((0, 1) : ℝ × ℝ)
  let a : M → ℝ := fun x => (X (φ.symm x)).1
  let b : M → ℝ := fun x => (X (φ.symm x)).2
  let L : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ p) := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
  have hx := φ.open_target.mem_nhds (φ.map_source hp)
  have hP := ((contMDiffOn_partialChartField φ (1, 0)).contMDiffAt hx).mdifferentiableAt (by simp)
  have hQ := ((contMDiffOn_partialChartField φ (0, 1)).contMDiffAt hx).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt I 𝓘(ℝ) a (φ p) :=
    ((hX.fst.contMDiff.comp_contMDiffOn φ.contMDiffOn_invFun).contMDiffAt hx).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt I 𝓘(ℝ) b (φ p) :=
    ((hX.snd.contMDiff.comp_contMDiffOn φ.contMDiffOn_invFun).contMDiffAt hx).mdifferentiableAt (by simp)
  have he : φ.symm (φ p) = p := φ.left_inv hp
  have hae : a (φ p) = (X p).1 := congrArg (fun q => (X q).1) he
  have hbe : b (φ p) = (X p).2 := congrArg (fun q => (X q).2) he
  have hda : mvfderiv I a (φ p) (L v) = (fderiv ℝ X p v).1 := by
    exact (mvfderiv_partialChart_inverse φ hX.fst hp v).trans
      (DFunLike.congr_fun (hX.differentiable (by simp)).differentiableAt.hasFDerivAt.fst.fderiv v)
  have hdb : mvfderiv I b (φ p) (L v) = (fderiv ℝ X p v).2 := by
    exact (mvfderiv_partialChart_inverse φ hX.snd hp v).trans
      (DFunLike.congr_fun (hX.differentiable (by simp)).differentiableAt.hasFDerivAt.snd.fderiv v)
  have hL : L (fderiv ℝ X p v) =
      (fderiv ℝ X p v).1 • P (φ p) + (fderiv ℝ X p v).2 • Q (φ p) := by
    have hPval : P (φ p) = L (1, 0) := partialChartField_apply φ hp (1, 0)
    have hQval : Q (φ p) = L (0, 1) := partialChartField_apply φ hp (0, 1)
    rw [hPval, hQval]
    have hv : fderiv ℝ X p v = (fderiv ℝ X p v).1 • ((1, 0) : ℝ × ℝ) +
        (fderiv ℝ X p v).2 • (0, 1) := by ext <;> simp
    calc
      _ = L ((fderiv ℝ X p v).1 • ((1, 0) : ℝ × ℝ) +
          (fderiv ℝ X p v).2 • (0, 1)) := congrArg L hv
      _ = _ := by rw [map_add, map_smul, map_smul]
  change cov (a • P + b • Q) (φ p) (L v) = L (fderiv ℝ X p v) + _
  rw [cov.isCovariantDerivativeOnUniv.add (ha.smul_section hP) (hb.smul_section hQ),
    cov.isCovariantDerivativeOnUniv.leibniz hP ha,
    cov.isCovariantDerivativeOnUniv.leibniz hQ hb]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hda, hdb, hae, hbe, hL]
  change ((X p).1 • cov P (φ p) (L v) + (fderiv ℝ X p v).1 • P (φ p)) +
      ((X p).2 • cov Q (φ p) (L v) + (fderiv ℝ X p v).2 • Q (φ p)) =
    ((fderiv ℝ X p v).1 • P (φ p) + (fderiv ℝ X p v).2 • Q (φ p)) +
      ((X p).1 • cov P (φ p) (L v) + (X p).2 • cov Q (φ p) (L v))
  abel

set_option backward.isDefEq.respectTransparency false in
lemma partialChartField_linear_combination (v : ℝ × ℝ) :
    partialChartField φ v = v.1 • partialChartField φ (1, 0) + v.2 • partialChartField φ (0, 1) := by
  funext x
  change (mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm x).inverse v = _
  let L : (ℝ × ℝ) →L[ℝ] TangentSpace I x := (mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm x).inverse
  change L v = v.1 • L (1, 0) + v.2 • L (0, 1)
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
  calc
    _ = L (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1)) := congrArg L hv
    _ = _ := by rw [map_add, map_smul, map_smul]

set_option backward.isDefEq.respectTransparency false in
lemma cov_partialChartField {p : ℝ × ℝ} (hp : p ∈ φ.source) (v w : ℝ × ℝ) :
    cov (partialChartField φ w) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) =
      chartConnectionTerm cov φ p v w := by
  have hx := φ.open_target.mem_nhds (φ.map_source hp)
  have hP := ((contMDiffOn_partialChartField φ (1, 0)).contMDiffAt hx).mdifferentiableAt (by simp)
  have hQ := ((contMDiffOn_partialChartField φ (0, 1)).contMDiffAt hx).mdifferentiableAt (by simp)
  rw [partialChartField_linear_combination φ w,
    cov.isCovariantDerivativeOnUniv.add (hP.smul_const_section (a := w.1))
      (hQ.smul_const_section (a := w.2)),
    cov.isCovariantDerivativeOnUniv.smul_const w.1 hP,
    cov.isCovariantDerivativeOnUniv.smul_const w.2 hQ]
  rfl

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
