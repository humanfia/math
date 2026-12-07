/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.MultilinearCovariantDerivative

/-! Regularity of arbitrary covariant tensors from their fixed-chart coefficients. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma multilinear_basis_expansion {n k : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (A : TensorNorm.Covariant (E := E) k) (v : Fin k → E) :
    A v = ∑ a : Fin k → Fin n, (∏ i, b.repr (v i) (a i)) * A (fun i => b (a i)) := by
  classical
  have he : v = fun i => ∑ j, b.repr (v i) j • b j := funext fun i => (b.sum_repr (v i)).symm
  conv_lhs => rw [he]
  rw [A.map_sum]
  simp only [A.map_smul_univ, smul_eq_mul, RingHom.id_apply]

variable [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]

/-- The underlying model-space representation used for coordinate pullback. -/
def nativeTensorField {k : ℕ}
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ) :
    M → TensorNorm.Covariant (E := E) k := fun y => A y

lemma tensorMDifferentiableAt_of_chart {n k : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ) (x : M)
    (hA : ∀ a : Fin k → Fin n, DifferentiableAt ℝ
      (fun z => chartTensor (I := I) (nativeTensorField (I := I) A) x z (fun i => b (a i))) (extChartAt I x x)) :
    TensorMDifferentiableAt (I := I) A x := by
  classical
  intro Y hY
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hYc (i : Fin k) := (e.mdifferentiableAt_section_iff I (Y i) hx).mp (hY i)
  let yc := fun (i : Fin k) (y : M) => (e ⟨y, Y i y⟩).2
  have hyc (i : Fin k) (j : Fin n) :
      MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) (fun y => b.repr (yc i y) j) x := by
    exact ((b.coord j).toContinuousLinearMap.differentiableAt.mdifferentiableAt).comp x (hYc i)
  have hc (a : Fin k → Fin n) : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y => chartTensor (I := I) (nativeTensorField (I := I) A) x (extChartAt I x y) (fun i => b (a i))) x :=
    (hA a).mdifferentiableAt.comp x (mdifferentiableAt_extChartAt (mem_chart_source H x))
  have hp (a : Fin k → Fin n) : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y => ∏ i, b.repr (yc i y) (a i)) x := by
    have hh := MDifferentiableAt.prod (t := Finset.univ)
      (f := fun i y => b.repr (yc i y) (a i)) (fun i _ => hyc i (a i))
    have he : (∏ i, fun y => b.repr (yc i y) (a i)) =
        (fun y => ∏ i, b.repr (yc i y) (a i)) := by funext y; simp only [Finset.prod_apply]
    rw [he] at hh
    exact hh
  have hs : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y => ∑ a : Fin k → Fin n, (∏ i, b.repr (yc i y) (a i)) *
        chartTensor (I := I) (nativeTensorField (I := I) A) x (extChartAt I x y) (fun i => b (a i))) x := by
    have hh := MDifferentiableAt.sum (t := Finset.univ)
      (f := fun a y => (∏ i, b.repr (yc i y) (a i)) *
        chartTensor (I := I) (nativeTensorField (I := I) A) x (extChartAt I x y) (fun i => b (a i)))
      (fun a _ => (hp a).mul (hc a))
    have he : (∑ a : Fin k → Fin n, fun y => (∏ i, b.repr (yc i y) (a i)) *
        chartTensor (I := I) (nativeTensorField (I := I) A) x (extChartAt I x y) (fun i => b (a i))) =
        (fun y => ∑ a : Fin k → Fin n, (∏ i, b.repr (yc i y) (a i)) *
        chartTensor (I := I) (nativeTensorField (I := I) A) x (extChartAt I x y) (fun i => b (a i))) := by
      funext y; simp only [Finset.sum_apply]
    rw [he] at hh
    exact hh
  apply hs.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  rw [← multilinear_basis_expansion b (chartTensor (I := I) (nativeTensorField (I := I) A) x (extChartAt I x y))
    (fun i => yc i y)]
  change A y (fun i => Y i y) = A ((extChartAt I x).symm (extChartAt I x y))
    (fun i => frameMap I x ((extChartAt I x).symm (extChartAt I x y)) (yc i y))
  rw [(extChartAt I x).left_inv (by simpa using hy)]
  congr 1
  funext i
  have hb := mem_baseSet_of_mem_chart (I := I) hy
  simp only [yc, frameMap, e, Trivialization.symmL_apply _ hb,
    Trivialization.symm_apply_apply_mk _ hb]

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
