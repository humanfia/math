import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.InverseMetricCoordinateBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorCoordinateDecay
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalArrayCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciChartAlgebra

/-! Fixed-coordinate bounds for the local metric and inverse metric arrays. -/

open Bundle Set Filter Finset
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))

lemma gco_power_bound (x : M) {K : Set E}
    (hg : EndpointJet.Bounded T K (fun t z => (4*(T-t))⁻¹ • chartMetricForm (g t) x z)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ i j,
      |gco b g x i j (t,z)| ≤ D*(T-t) := by
  classical
  obtain ⟨C,hC,hc⟩ := hg
  let S : ℝ := ∑ i : Fin n, ‖b i‖^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨4*C*S,by positivity,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with t ht htT z hz i j
  have hr : 0 < T-t := sub_pos.mpr htT
  let H := (4*(T-t))⁻¹ • chartMetricForm (g t) x z
  have hi : ‖b i‖^2 ≤ S := single_le_sum (fun j _ => sq_nonneg ‖b j‖) (mem_univ i)
  have hj : ‖b j‖^2 ≤ S := single_le_sum (fun j _ => sq_nonneg ‖b j‖) (mem_univ j)
  have hp : ‖b i‖*‖b j‖ ≤ S := by nlinarith [sq_nonneg (‖b i‖-‖b j‖)]
  have hH : |H (b i) (b j)| ≤ C*S := by
    calc
      _ ≤ ‖H‖*‖b i‖*‖b j‖ := H.le_opNorm₂ _ _
      _ ≤ C*(‖b i‖*‖b j‖) := by
        have h := mul_le_mul_of_nonneg_right (ht z hz) (mul_nonneg (norm_nonneg (b i)) (norm_nonneg (b j)))
        simpa only [mul_assoc] using h
      _ ≤ C*S := mul_le_mul_of_nonneg_left hp hC
  have he : gco b g x i j (t,z) = (4*(T-t))*H (b i) (b j) := by
    change _ = (4*(T-t))*((4*(T-t))⁻¹*gco b g x i j (t,z))
    rw [mul_inv_cancel_left₀ (by positivity)]
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 4*(T-t))]
  calc
    _ ≤ (4*(T-t))*(C*S) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by ring

variable (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))

lemma local_chart_metric_inverse_bounds (hn : Module.finrank ℝ E = n) (hn0 : 0 < n)
    (hT : 0 < T) {κ : ℝ} (hκ : 0 < κ)
    (hlower : ∀ t ∈ Ico 0 T, ∀ y (v : TangentSpace I y),
      κ*(g 0).inner y v v ≤ (4*(T-t))⁻¹*(g t).inner y v v)
    (x : M) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (extChartAt I x).target)
    (hg : EndpointJet.Bounded T K (fun t z => (4*(T-t))⁻¹ • chartMetricForm (g t) x z)) :
    ∃ G Q : ℝ, 0 ≤ G ∧ 0 ≤ Q ∧ ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ i j,
      |localArray (Function.uncurry (chartMetricLocal b T g hsm x)) (t,z) (i,j)| ≤ G*(T-t) ∧
      |localArray (Function.uncurry (chartInverseLocal b T g hsm x)) (t,z) (i,j)| ≤ Q/(T-t) := by
  obtain ⟨G,hG,hGb⟩ := gco_power_bound b T g x hg
  obtain ⟨Q,hQ,hQb⟩ := inverse_chart_metric_power_bound T g hsm hn hn0 b hT hκ hlower x hK hKU
  refine ⟨G,Q,hG,hQ,?_⟩
  filter_upwards [hGb,hQb,Ioo_mem_nhdsLT hT] with t hGt hQt ht z hz i j
  have hp : (t,z) ∈ flowChartOpen (I := I) T x := ⟨ht,hKU hz⟩
  have heG : localArray (Function.uncurry (chartMetricLocal b T g hsm x)) (t,z) (i,j) =
      gco b g x i j (t,z) := by
    rw [localArray_eval _ ⟨(t,z),hp⟩]
    exact congrFun (val_chartMetricLocal b T g hsm x i j) ⟨(t,z),hp⟩
  have heQ : localArray (Function.uncurry (chartInverseLocal b T g hsm x)) (t,z) (i,j) =
      invMat (gco b g x) i j (t,z) := by
    rw [localArray_eval _ ⟨(t,z),hp⟩]
    exact congrFun (val_chartInverseLocal b T g hsm x i j) ⟨(t,z),hp⟩
  rw [heG,heQ]
  exact ⟨hGt z hz i j,by simpa only [div_eq_mul_inv] using hQt z hz i j⟩

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
