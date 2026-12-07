import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorNormBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorFlowRegularity
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricCoordinateBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciGradientGeometry

/-! Extinction power bounds on covariant tensors give bounds in a fixed coordinate frame. -/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (T : ℝ)
  (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))

lemma gco_diagonal_power_bound (x : M) {K : Set E}
    (hg : EndpointJet.Bounded T K (fun t z => (4*(T-t))⁻¹ • chartMetricForm (g t) x z)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ i, gco b g x i i (t,z) ≤ D*(T-t) := by
  classical
  obtain ⟨C,hC,hc⟩ := hg
  let S : ℝ := ∑ i : Fin n, ‖b i‖^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨4*C*S, by positivity, ?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with t ht htT z hz i
  have hr : 0 < T-t := sub_pos.mpr htT
  let H := (4*(T-t))⁻¹ • chartMetricForm (g t) x z
  have hi : ‖b i‖^2 ≤ S := Finset.single_le_sum (fun j _ => sq_nonneg ‖b j‖) (Finset.mem_univ i)
  have hH : (4*(T-t))⁻¹*gco b g x i i (t,z) ≤ C*S := by
    change H (b i) (b i) ≤ _
    calc
      _ ≤ |H (b i) (b i)| := le_abs_self _
      _ ≤ ‖H‖ * ‖b i‖ * ‖b i‖ := H.le_opNorm₂ _ _
      _ ≤ C * ‖b i‖^2 := by
        have hnorm : ‖H‖ ≤ C := ht z hz
        nlinarith [sq_nonneg ‖b i‖]
      _ ≤ C*S := mul_le_mul_of_nonneg_left hi hC
  calc
    gco b g x i i (t,z) = (4*(T-t))*((4*(T-t))⁻¹*gco b g x i i (t,z)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (4*(T-t))*(C*S) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by ring

lemma tensorTimeChart_power_bound (hn : Module.finrank ℝ E = n) {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (x : M) {K : Set E} (hK : K ⊆ (extChartAt I x).target)
    {B D β : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hA : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K,
      tensorNormSq b (g t) (nativeTensorField (I := I) (A t)) ((extChartAt I x).symm z) ≤
        B*(T-t)^(β-(k:ℝ)))
    (hg : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ i, gco b g x i i (t,z) ≤ D*(T-t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ a : Fin k → Fin n,
      |tensorTimeChart b A x a (t,z)| ≤ C*(T-t)^(β/2) := by
  refine ⟨Real.sqrt (B*D^k), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hA,hg,self_mem_nhdsWithin] with t hAt hgt ht z hz a
  let q := (extChartAt I x).symm z
  exact tensor_evaluation_power_bound hn b (bil (E := E) ((g t).inner q))
    (fun v w => (g t).symm q v w) (fun v hv => (g t).pos q v hv) k
    (nativeTensorField (I := I) (A t) q) (fun i => frameMap I x q (b (a i)))
    hB hD (sub_pos.mpr ht) (hAt z hz) (fun i => hgt z hz (a i))

lemma tensorTimeChart_array_norm_bound (hn : Module.finrank ℝ E = n) {k : ℕ}
    (A : ℝ → (y : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I y) ℝ)
    (x : M) {K : Set E} (hK : K ⊆ (extChartAt I x).target)
    {B D β : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hA : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K,
      tensorNormSq b (g t) (nativeTensorField (I := I) (A t)) ((extChartAt I x).symm z) ≤
        B*(T-t)^(β-(k:ℝ)))
    (hg : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ i, gco b g x i i (t,z) ≤ D*(T-t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K,
      ‖fun a : Fin k → Fin n => tensorTimeChart b A x a (t,z)‖ ≤ C*(T-t)^(β/2) := by
  obtain ⟨C,hC,hc⟩ := tensorTimeChart_power_bound b T g hn A x hK hB hD hA hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with t ht htT z hz
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (sub_pos.mpr htT).le _))).mpr
  intro a
  exact ht z hz a

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
