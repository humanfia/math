/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.MultilinearChartGeometry
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.CoordinateConnectionGeometry

/-! Fixed-chart formula for the covariant derivative of a tensor of any rank. -/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

lemma tensorCovariantDerivative_chart {n k : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      ∞ (fun y => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g.inner y)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (A : (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (x q : M) (hq : q ∈ (chartAt H x).source)
    (hA : TensorMDifferentiableAt (I := I) A q)
    (hAc : ∀ a : Fin k → Fin n, DifferentiableAt ℝ
      (fun z => chartTensor (I := I) (nativeTensorField (I := I) A) x z (fun l => b (a l))) (extChartAt I x q))
    (i : Fin n) (a : Fin k → Fin n) :
    tensorCovariantDerivative A cov q
      (Fin.cons (frameMap I x q (b i)) (fun l => frameMap I x q (b (a l)))) =
      fderiv ℝ (fun z => chartTensor (I := I) (nativeTensorField (I := I) A) x z (fun l => b (a l)))
        (extChartAt I x q) (b i) -
      ∑ l, ∑ j, chartChristoffel b g x j i (a l) (extChartAt I x q) *
        chartTensor (I := I) (nativeTensorField (I := I) A) x (extChartAt I x q) (fun r => b (update a l j r)) := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  let Y := fun (l : Fin k) (y : M) => frameMap I x y (b (a l))
  have hY (l : Fin k) : MDifferentiableAt I I.tangent (fun y => TotalSpace.mk' E y (Y l y)) q :=
    (crl_contMDiffAt_frame (I := I) hq (b (a l))).mdifferentiableAt (by simp)
  rw [tensorCovariantDerivative_apply A cov q hA _ Y hY]
  unfold multilinearCovariantExpression
  have he : (fun y => A y (fun l => Y l y)) =ᶠ[𝓝 q]
      (fun z => chartTensor (I := I) (nativeTensorField (I := I) A) x z (fun l => b (a l))) ∘ extChartAt I x := by
    filter_upwards [(chartAt H x).open_source.mem_nhds hq] with y hy
    change A y (fun l => Y l y) = A ((extChartAt I x).symm (extChartAt I x y))
      (fun l => frameMap I x ((extChartAt I x).symm (extChartAt I x y)) (b (a l)))
    rw [(extChartAt I x).left_inv (by simpa using hy)]
  rw [crl_mvfderiv_frame (I := I) hq (hAc a) he]
  congr 1
  unfold TensorCalculus.firstVariation
  rw [show (fun a b : Fin k => Classical.propDecidable (a = b)) = instDecidableEqFin k from
    Subsingleton.elim _ _]
  apply Finset.sum_congr rfl
  intro l _
  have hc := cov_frame_eq_sum b g hg cov htor hmet x q hq i (a l)
  change cov (Y l) q (frameMap I x q (b i)) = _ at hc
  change A q (update (fun r => Y r q) l (cov (Y l) q (frameMap I x q (b i)))) = _
  rw [hc, (A q).map_update_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(A q).map_update_smul]
  change _ * A q (update (fun r => Y r q) l (frameMap I x q (b j))) = _
  congr 1
  have hv : update (fun r => Y r q) l (frameMap I x q (b j)) =
      fun r => frameMap I x q (b (update a l j r)) := by
    funext r
    by_cases hr : r = l
    · subst r; simp
    · simp [Y, hr]
  rw [hv]
  change _ = A ((extChartAt I x).symm (extChartAt I x q))
    (fun r => frameMap I x ((extChartAt I x).symm (extChartAt I x q)) (b (update a l j r)))
  rw [(extChartAt I x).left_inv (by simpa using hq)]

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
