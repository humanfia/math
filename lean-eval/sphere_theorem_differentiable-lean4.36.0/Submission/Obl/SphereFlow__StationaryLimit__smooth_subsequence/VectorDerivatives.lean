import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart

open Set Filter Topology Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
open Submission.Obl.SphereFlow__connection_regularity

namespace Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

noncomputable def chartField (a : M) (X : Π y : M, TangentSpace I y) (z : E) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I a) ((extChartAt I a).symm z)
    (X ((extChartAt I a).symm z))

lemma chartField_contDiffAt {a x : M} (hx : x ∈ (extChartAt I a).source)
    {X : Π y : M, TangentSpace I y} (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContDiffAt ℝ ∞ (chartField a X) (extChartAt I a x) := by
  have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) x :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  have hφi : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I a).symm (extChartAt I a x) :=
    ((contMDiffOn_extChartAt_symm a) _ ((extChartAt I a).map_source hx)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ((extChartAt I a).map_source hx))
  exact ((contMDiffAt_mvfderiv_apply hφ (hX x)).comp_of_eq hφi
    ((extChartAt I a).left_inv hx)).contDiffAt

/-- The mixed second directional derivative in an arbitrary chart containing the point. -/
lemma second_mvfderiv_chart {a x : M} (hx : x ∈ (extChartAt I a).source)
    {X : Π y : M, TangentSpace I y} (hX : ContMDiff I I.tangent ∞ (T% X))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (v : TangentSpace I x) :
    mvfderiv I (fun y => mvfderiv I f y (X y)) x v =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I a).symm)) (extChartAt I a x)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) x v) (chartField a X (extChartAt I a x)) +
      fderiv ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a x)
        (fderiv ℝ (chartField a X) (extChartAt I a x)
          (mfderiv I 𝓘(ℝ, E) (extChartAt I a) x v)) := by
  set φ := extChartAt I a
  set z := φ x
  have hxt : z ∈ φ.target := φ.map_source hx
  have hU : IsOpen φ.target := isOpen_extChartAt_target a
  have hfh : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
    contDiffOn_comp_extChartAt_symm a hf
  have hfd : ∀ y ∈ φ.target, DifferentiableAt ℝ (f ∘ φ.symm) y := fun y hy =>
    (hfh.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  let g : M → ℝ := fun y => mvfderiv I f y (X y)
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := fun y =>
    contMDiffAt_mvfderiv_apply (hf y) (hX y)
  have hgh := contDiffOn_comp_extChartAt_symm a hg
  have heq : (g ∘ φ.symm) =ᶠ[𝓝 z] fun y => fderiv ℝ (f ∘ φ.symm) y (chartField a X y) := by
    filter_upwards [hU.mem_nhds hxt] with y hy
    have hys : φ.symm y ∈ φ.source := φ.map_target hy
    have he := mvfderiv_eq_fderiv_chart a hys
      (by rw [φ.right_inv hy]; exact hfd y hy) (X (φ.symm y))
    change mvfderiv I f (φ.symm y) (X (φ.symm y)) =
      fderiv ℝ (f ∘ φ.symm) (φ (φ.symm y)) (chartField a X y) at he
    simpa only [φ.right_inv hy, Function.comp_def, g] using he
  rw [mvfderiv_eq_fderiv_chart a hx
    ((hgh.contDiffAt (hU.mem_nhds hxt)).differentiableAt (by simp)), heq.fderiv_eq]
  have hD : DifferentiableAt ℝ (fderiv ℝ (f ∘ φ.symm)) z :=
    ((hfh.contDiffAt (hU.mem_nhds hxt)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  rw [fderiv_clm_apply hD ((chartField_contDiffAt hx hX).differentiableAt (by simp))]
  exact add_comm _ _

lemma tendsto_mvfderiv_of_jets {a x : M} (hx : x ∈ (extChartAt I a).source)
    (f : ℕ → M → ℝ) (u : M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f j)) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hjet : ∀ m, Tendsto (fun j => iteratedFDeriv ℝ m (f j ∘ (extChartAt I a).symm)
      (extChartAt I a x)) atTop
      (𝓝 (iteratedFDeriv ℝ m (u ∘ (extChartAt I a).symm) (extChartAt I a x)))) :
    (∀ v : TangentSpace I x, Tendsto (fun j => mvfderiv I (f j) x v) atTop
      (𝓝 (mvfderiv I u x v))) ∧
    ∀ X : Π y : M, TangentSpace I y, ContMDiff I I.tangent ∞ (T% X) →
      ∀ v : TangentSpace I x, Tendsto
        (fun j => mvfderiv I (fun y => mvfderiv I (f j) y (X y)) x v) atTop
        (𝓝 (mvfderiv I (fun y => mvfderiv I u y (X y)) x v)) := by
  have h1 : ∀ w : E, Tendsto
      (fun j => fderiv ℝ (f j ∘ (extChartAt I a).symm) (extChartAt I a x) w) atTop
      (𝓝 (fderiv ℝ (u ∘ (extChartAt I a).symm) (extChartAt I a x) w)) := by
    intro w
    have hc : Continuous (fun A : E [×1]→L[ℝ] ℝ => A (fun _ => w)) := by fun_prop
    simpa only [Function.comp_def, iteratedFDeriv_one_apply] using hc.continuousAt.tendsto.comp (hjet 1)
  have h2 : ∀ w z : E, Tendsto
      (fun j => fderiv ℝ (fderiv ℝ (f j ∘ (extChartAt I a).symm)) (extChartAt I a x) w z)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ (u ∘ (extChartAt I a).symm)) (extChartAt I a x) w z)) := by
    intro w z
    have hc : Continuous (fun A : E [×2]→L[ℝ] ℝ => A ![w,z]) := by fun_prop
    simpa only [Function.comp_def, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using hc.continuousAt.tendsto.comp (hjet 2)
  have hc : ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → ∀ v : TangentSpace I x,
      mvfderiv I g x v = fderiv ℝ (g ∘ (extChartAt I a).symm) (extChartAt I a x)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) x v) := by
    intro g hg v
    exact mvfderiv_eq_fderiv_chart a hx
      (((contDiffOn_comp_extChartAt_symm a hg).contDiffAt
        ((isOpen_extChartAt_target a).mem_nhds ((extChartAt I a).map_source hx))).differentiableAt
          (by simp)) v
  constructor
  · intro v
    simp_rw [hc _ hu v, hc _ (hf _) v]
    exact h1 _
  · intro X hX v
    simp_rw [second_mvfderiv_chart hx hX _ hu v, second_mvfderiv_chart hx hX _ (hf _) v]
    exact (h2 _ _).add (h1 _)

end Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
