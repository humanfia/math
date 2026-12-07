import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.Algebra
import Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension.MetricBounds
import Submission.Obl.constant_curvature_sphere.MetricCurvature

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

open Bundle
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow (Flow)
open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {T B : ℝ}
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- A time slice of the jointly smooth metric is a smooth metric section. -/
lemma flow_metric_slice (hF : Flow I M T g c R) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g t).inner x)) := by
  have hslice : ContMDiff I ((modelWithCornersSelf ℝ ℝ).prod I) ∞
      (fun x : M => (t, x)) := contMDiff_const.prodMk contMDiff_id
  exact hF.1.comp_contMDiff hslice
    (fun _ => ⟨⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩, Set.mem_univ _⟩)

variable [T2Space M]

/-- The flow's pointwise curvature representative vanishes on three equal arguments. -/
lemma flow_curvature_diag (hF : Flow I M T g c R) {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (x : M) (v : TangentSpace I x) : R t x v v v = 0 := by
  obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  have hR := (hF.2 t ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩).2.2.2.1
  rw [← hVx, hR V V V hV hV hV x]
  exact curv_self (c t) V V x

/-- The two orientations of a tangent plane have the same sectional curvature. -/
lemma flow_curvature_section_swap (hF : Flow I M T g c R) {t : ℝ}
    (ht : t ∈ Set.Ico 0 T) (x : M) (u v : TangentSpace I x) :
    (g t).inner x (R t x u v v) u = (g t).inner x (R t x v u u) v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, flow_metric_slice hF ht, fun _ _ _ => rfl⟩
  obtain ⟨hc, htor, hmet, hR, _⟩ := hF.2 t ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞ := hc
  obtain ⟨U, hU, hUx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u
  obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  rw [← hUx, ← hVx, hR U V V hU hV hV x, hR V U U hV hU hU x]
  exact inner_curv_pair_symmetry (c t) hmet htor hU hV hV hU x

/-- The frozen Ricci bound supplies a uniform sectional bound in dimension three. -/
lemma flow_sectional_bound (hF : Flow I M T g c R) (hdim : Module.finrank ℝ E = 3)
    (hb : ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : M) (u v : TangentSpace I x)
    (hu : (g t).inner x u u = 1) (hv : (g t).inner x v v = 1)
    (huv : (g t).inner x u v = 0) :
    |(g t).inner x (R t x u v v) u| ≤ 3 * B / 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  exact sectional_bound_of_ricci_bound (V := TangentSpace I x) (R t x) hdim
    (flow_curvature_diag hF ht x) (flow_curvature_section_swap hF ht x)
    (hb t ht x) hu hv huv

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
