/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorNormGeometry

/-! The given Levi-Civita connection in the fixed coordinate frame. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

section Metric

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Koszul determines the vector-valued derivative of a coordinate frame. -/
lemma crl_cov_eq_sum {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x : M)
    (X : Fin n → (y : M) → TangentSpace I y)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hX : ∀ a, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X a y)))
    {q : M} (h : CrlGood b x X q) (i j : Fin n) :
    cov (X j) q (X i q) = ∑ k,
      christ (fun a f z => fderiv ℝ f z (b a)) (fun a c => crlG I x (b a) (b c))
        (invMat fun a c => crlG I x (b a) (b c)) k i j (extChartAt I x q) • X k q := by
  let e : Module.Basis (Fin n) ℝ (TangentSpace I q) := b.map (frameEquiv (I := I) x q h.mem)
  have he : ∀ a, e a = X a q := by
    intro a
    rw [Module.Basis.map_apply, frameEquiv_apply, h.eq b]
  have hsymm : (Matrix.of fun a c => inner ℝ (e a) (e c)).IsSymm := by
    ext a c
    change inner ℝ (e c) (e a) = inner ℝ (e a) (e c)
    exact real_inner_comm (e a) (e c)
  apply ext_inner_right ℝ
  intro w
  rw [crl_inner_eq_sum e (cov (X j) q (X i q)) w]
  have hp (a c : Fin n) :
      (Matrix.of fun a c => crlG I x (b a) (b c) (extChartAt I x q))⁻¹ a c =
      (Matrix.of fun a c => crlG I x (b a) (b c) (extChartAt I x q))⁻¹ c a := by
    have hh := hsymm.inv.apply c a
    simpa only [he, h.inner_frame b] using hh
  simp only [he, h.inner_frame b, h.koszul b cov htor hmet hX, christ,
    Finset.sum_apply, Pi.mul_apply, invMat, sum_inner, real_inner_smul_left, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [hp, real_inner_comm w]

end Metric

/-- Christoffel symbols computed directly from a spatial slice of the metric. -/
noncomputable def chartChristoffel {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    Fin n → Fin n → Fin n → E → ℝ :=
  christ (fun a f z => fderiv ℝ f z (b a)) (fun a c z => coordMetric1 g x z (b a) (b c))
    (invMat fun a c z => coordMetric1 g x z (b a) (b c))

/-- The coordinate formula holds for the actual supplied connection, even
though coordinate frame fields are only smooth on their chart. -/
lemma cov_frame_eq_sum {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      ∞ (fun y => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g.inner y)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g) cov)
    (x q : M) (hq : q ∈ (chartAt H x).source) (i j : Fin n) :
    cov (fun y => frameMap I x y (b j)) q (frameMap I x q (b i)) =
      ∑ k, chartChristoffel b g x k i j (extChartAt I x q) • frameMap I x q (b k) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  choose X hX hXe using fun a : Fin n => crl_exists_field (I := I) x q hq (b a)
  have hgood : CrlGood b x X q := by
    filter_upwards [(chartAt H x).open_source.mem_nhds hq, eventually_all.mpr hXe]
      with y hy hY using ⟨hy, hY⟩
  have he := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hX j q).mdifferentiableAt (by simp))
    ((crl_contMDiffAt_frame hq (b j)).mdifferentiableAt (by simp))
    (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 q) (hXe j)
  rw [← he, ← hgood.eq b i, crl_cov_eq_sum b x X cov htor hmet hX hgood i j]
  apply Finset.sum_congr rfl
  intro k _
  rw [hgood.eq b k]
  rfl

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
