import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PartialChart
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameConnection

open Set Filter Bundle CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (partialChartField contMDiffOn_partialChartField partialChartField_apply fderiv_comp_partialChart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

noncomputable def planarChartField (X : ℝ × ℝ → ℝ × ℝ) : (x : M) → TangentSpace I x :=
  fun x => (X (φ.symm x)).1 • partialChartField φ (1, 0) x +
    (X (φ.symm x)).2 • partialChartField φ (0, 1) x

theorem contMDiffOn_planarChartField {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (planarChartField φ X x)) φ.target := by
  have ha : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (X (φ.symm x)).1) φ.target :=
    hX.fst.contMDiff.comp_contMDiffOn φ.contMDiffOn_invFun
  have hb : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (X (φ.symm x)).2) φ.target :=
    hX.snd.contMDiff.comp_contMDiffOn φ.contMDiffOn_invFun
  exact (ha.smul_section (contMDiffOn_partialChartField φ (1, 0))).add_section
    (hb.smul_section (contMDiffOn_partialChartField φ (0, 1)))

set_option backward.isDefEq.respectTransparency false in
lemma planarChartField_apply {X : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    planarChartField φ X (φ p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (X p) := by
  let L : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ p) := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
  have he : φ.symm (φ p) = p := φ.left_inv hp
  change (X (φ.symm (φ p))).1 • partialChartField φ (1, 0) (φ p) +
    (X (φ.symm (φ p))).2 • partialChartField φ (0, 1) (φ p) = L (X p)
  rw [he, partialChartField_apply φ hp, partialChartField_apply φ hp]
  have hx : X p = (X p).1 • ((1, 0) : ℝ × ℝ) + (X p).2 • (0, 1) := by ext <;> simp
  change (X p).1 • L (1, 0) + (X p).2 • L (0, 1) = L (X p)
  calc
    _ = L ((X p).1 • ((1, 0) : ℝ × ℝ) + (X p).2 • (0, 1)) := by
      rw [map_add, map_smul, map_smul]
    _ = _ := congrArg L hx.symm

lemma mvfderiv_partialChart_inverse {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v : ℝ × ℝ) :
    mvfderiv I (f ∘ φ.symm) (φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v) = fderiv ℝ f p v := by
  have hg : ContMDiffOn I 𝓘(ℝ) ∞ (f ∘ φ.symm) φ.target :=
    hf.contMDiff.comp_contMDiffOn φ.contMDiffOn_invFun
  have he : ((f ∘ φ.symm) ∘ φ) =ᶠ[𝓝 p] f := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    exact congrArg f (show φ.symm (φ q) = q from φ.left_inv hq)
  calc
    _ = mvfderiv I (f ∘ φ.symm) (φ p) (partialChartField φ v (φ p)) :=
      congrArg (mvfderiv I (f ∘ φ.symm) (φ p)) (partialChartField_apply φ hp v).symm
    _ = fderiv ℝ ((f ∘ φ.symm) ∘ φ) p v :=
      (fderiv_comp_partialChart φ hp
        ((hg.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).mdifferentiableAt (by simp)) v).symm
    _ = _ := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
