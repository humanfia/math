import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RicciTensorGeometry
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeDecay

/-! Extinction power decay for the invariant squared tracefree Ricci norm. -/

open Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

lemma tracefreeRicciNormSq_eq_sum {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E)
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (t : ℝ) (x : M) (e : Fin n → E)
    (he : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) :
    tracefreeRicciNormSq b g R t x =
      ∑ i, ∑ j, (ricInt (R t) x (e i) (e j) - Sint b g R t x / 3 * (g t).inner x (e i) (e j)) ^ 2 := by
  unfold tracefreeRicciNormSq tensorNormSq
  simp only [TensorNorm.pair_succ_orthonormal hn b (bil (E := E) ((g t).inner x))
    (fun u v => (g t).symm x u v) e he, TensorNorm.pair_zero,
    MultilinearMap.curryLeft_apply, tracefreeRicciTensor, TensorNorm.ofBilinear_apply,
    Fin.cons_zero, Fin.cons_succ, tracefreeRicciBilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (ricInt (R t) x (e i) (e j) - (1 / 3 : ℝ) * Sint b g R t x * (g t).inner x (e i) (e j)) *
    (ricInt (R t) x (e i) (e j) - (1 / 3 : ℝ) * Sint b g R t x * (g t).inner x (e i) (e j)) = _
  ring

lemma tracefreeRicciNormSq_le_of_frame_bound {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E)
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (t : ℝ) (x : M) (B : ℝ)
    (hB : ∀ e : Fin n → E, (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
      (∑ i, ∑ j, (ricInt (R t) x (e i) (e j) - Sint b g R t x / 3 * (g t).inner x (e i) (e j)) ^ 2) ≤ B) :
    tracefreeRicciNormSq b g R t x ≤ B := by
  obtain ⟨e, he⟩ := exists_orthonormal_of_posDef hn (bil (E := E) ((g t).inner x))
    (fun u v => (g t).symm x u v) (fun v hv => (g t).pos x v hv)
  rw [tracefreeRicciNormSq_eq_sum hn b g R t x e he]
  exact hB e he

/-- The invariant norm has the positive extinction power supplied by pinching. -/
theorem tracefreeRicciNormSq_power_decay
    (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞)
    (htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0)
    (hmet : ∀ t ∈ Ico 0 T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible
      E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t))
    (hR : ∀ t ∈ Ico 0 T, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)
    {δ C : ℝ} (hδ : 0 < δ)
    (hpin : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
        C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ))
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T,
      ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v)) :
    ∃ a B β : ℝ, a ∈ Ioo 0 T ∧ 0 ≤ B ∧ 0 < β ∧ β ≤ 2 ∧
      ∀ t ∈ Ico a T, ∀ x, tracefreeRicciNormSq b g R t x ≤ B * (T - t) ^ (β - 2) := by
  obtain ⟨a, B, β, ha, hB, hβ, hβ2, hbnd⟩ :=
    tracefree_ricci_sq_decay b T g c R hdim hsm hcs htor hmet hR hδ hpin hsec
  refine ⟨a, B, β, ha, hB, hβ, hβ2, ?_⟩
  intro t ht x
  exact tracefreeRicciNormSq_le_of_frame_bound hdim b g R t x _ (hbnd t ht x)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
