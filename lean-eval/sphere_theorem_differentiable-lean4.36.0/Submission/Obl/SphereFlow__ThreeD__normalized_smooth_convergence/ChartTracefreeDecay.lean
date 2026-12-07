import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedTensorChartAlgebra
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorCoordinateDecay
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalArrayCalculus

/-! Coordinate decay of the actual iterated tracefree Ricci tensors. -/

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
  (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
  (hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞))
  (htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0)
  (hmet : ∀ t ∈ Ico 0 T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk (g t)) (c t))
  (hR : ∀ t ∈ Ico 0 T, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)




include hcs htor hmet hR in
lemma localArray_chartIteratedTracefree (x : M) (k : ℕ) (a : JetIndex (Fin n) (Fin n × Fin n) k)
    {p : ℝ × E} (hp : p ∈ flowChartOpen (I := I) T x) :
    localArray (chartIteratedTracefreeLocal b T g hsm x k) p a =
      tensorTimeChart b (iteratedTracefreeRicciTensor b g c R k) x (jetTensorTuple k a) p := by
  rw [localArray_eval _ ⟨p,hp⟩]
  exact congrFun (val_chartIteratedTracefreeLocal b T g c R hsm hcs htor hmet hR x k a) ⟨p,hp⟩

include hcs htor hmet hR in
lemma chart_iterated_tracefree_power_bound (hn : Module.finrank ℝ E = n) (x : M)
    {K : Set E} (hKU : K ⊆ (extChartAt I x).target)
    (hg : EndpointJet.Bounded T K (fun t z => (4*(T-t))⁻¹ • chartMetricForm (g t) x z))
    {β : ℝ} (k : ℕ)
    (hdecay : ∃ a ∈ Ioo 0 T, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico a T, ∀ y,
      iteratedTracefreeRicciNormSq b g c R k t y ≤ B*(T-t)^(β-2-k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K, ∀ p,
      |localArray (chartIteratedTracefreeLocal b T g hsm x k) (t,z) p| ≤ C*(T-t)^(β/2) := by
  obtain ⟨a,ha,B,hB,hdecay⟩ := hdecay
  obtain ⟨D,hD,hgD⟩ := gco_diagonal_power_bound b T g x hg
  have hA : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ K,
      tensorNormSq b (g t) (nativeTensorField (I := I) (iteratedTracefreeRicciTensor b g c R k t))
        ((extChartAt I x).symm z) ≤ B*(T-t)^(β-((k+2:ℕ):ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht z hz
    have hh := hdecay t ⟨ht.1.le,ht.2⟩ ((extChartAt I x).symm z)
    have hexp : β-((k+2:ℕ):ℝ) = β-2-k := by push_cast; ring
    rw [hexp]
    exact hh
  obtain ⟨C,hC,hbound⟩ := tensorTimeChart_power_bound b T g hn
    (iteratedTracefreeRicciTensor b g c R k) x hKU hB hD hA hgD
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,Ioo_mem_nhdsLT ha.2] with t ht ht' z hz p
  rw [localArray_chartIteratedTracefree b T g c R hsm hcs htor hmet hR x k p
    ⟨⟨ha.1.trans ht'.1,ht'.2⟩,hKU hz⟩]
  exact ht z hz (jetTensorTuple k p)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
