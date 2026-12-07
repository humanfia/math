import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateArrayJets

/-! Metric compatibility as a finite first-order system. -/

open Finset Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

noncomputable def metricArrayAction :
    (Fin n → Fin n → Fin n → ℝ) →ₗ[ℝ]
      (Fin n × Fin n → ℝ) →ₗ[ℝ] (Fin n → (Fin n × Fin n → ℝ)) where
  toFun Γ := {
    toFun := fun u i p => ∑ j, (Γ j i p.1 * u (j,p.2) + Γ j i p.2 * u (p.1,j))
    map_add' := by
      intro u v
      ext i p
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      ring
    map_smul' := by
      intro r u
      ext i p
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_assoc,
        mul_left_comm, mul_sum] }
  map_add' := by
    intro Γ Δ
    apply LinearMap.ext
    intro u
    funext i p
    change (∑ j, ((Γ+Δ) j i p.1 * u (j,p.2) + (Γ+Δ) j i p.2 * u (p.1,j))) =
      (∑ j, (Γ j i p.1*u (j,p.2)+Γ j i p.2*u (p.1,j))) +
        ∑ j, (Δ j i p.1*u (j,p.2)+Δ j i p.2*u (p.1,j))
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' := by
    intro r Γ
    apply LinearMap.ext
    intro u
    funext i p
    change (∑ j, ((r • Γ) j i p.1 * u (j,p.2) + (r • Γ) j i p.2 * u (p.1,j))) =
      r * ∑ j, (Γ j i p.1 * u (j,p.2) + Γ j i p.2 * u (p.1,j))
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_add, mul_assoc]

noncomputable def metricArrayCorrection :
    (Fin n → Fin n → Fin n → ℝ) →L[ℝ]
      (Fin n × Fin n → ℝ) →L[ℝ] (E →L[ℝ] (Fin n × Fin n → ℝ)) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (metricArrayAction.compr₂ (basisDerivativeReconstruction b).toLinearMap)).toContinuousLinearMap

lemma metricArrayCorrection_apply_basis (Γ : Fin n → Fin n → Fin n → ℝ)
    (u : Fin n × Fin n → ℝ) (i : Fin n) (p : Fin n × Fin n) :
    metricArrayCorrection b Γ u (b i) p =
      ∑ j, (Γ j i p.1 * u (j,p.2) + Γ j i p.2 * u (p.1,j)) := by
  change basisDerivativeReconstruction b
    (fun i p => ∑ j, (Γ j i p.1 * u (j,p.2) + Γ j i p.2 * u (p.1,j))) (b i) p = _
  rw [basisDerivativeReconstruction_apply_basis]

noncomputable def metricArrayEvaluation :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (Fin n × Fin n → ℝ) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (Fin n × Fin n → ℝ) := {
    toFun := fun S p => S (b p.1) (b p.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap

noncomputable def metricArrayReconstruction :
    (Fin n × Fin n → ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ E (Fin n → ℝ) (E →L[ℝ] ℝ))
    (basisDerivativeReconstruction b)).comp (coordinateArrayDerivative b)

lemma metricArrayReconstruction_apply_basis (u : Fin n × Fin n → ℝ) (i j : Fin n) :
    metricArrayReconstruction b u (b i) (b j) = u (i,j) := by
  change basisDerivativeReconstruction b (coordinateArrayDerivative b u (b i)) (b j) = _
  rw [basisDerivativeReconstruction_apply_basis, coordinateArrayDerivative_apply_basis]

lemma metricArrayReconstruction_evaluation (S : E →L[ℝ] E →L[ℝ] ℝ) :
    metricArrayReconstruction b (metricArrayEvaluation b S) = S := by
  have he : (metricArrayReconstruction b (metricArrayEvaluation b S)).toLinearMap =
      S.toLinearMap := by
    apply b.ext
    intro i
    have hj : ((metricArrayReconstruction b (metricArrayEvaluation b S)) (b i)).toLinearMap =
        (S (b i)).toLinearMap := by
      apply b.ext
      intro j
      exact metricArrayReconstruction_apply_basis b _ i j
    exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun hj w
  exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun he w

namespace EndpointJet

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {T : ℝ} {U K : Set E}

lemma Bounded.linear_comp (L : F →L[ℝ] G) {f : ℝ → E → F} (hf : Bounded T K f) :
    Bounded T K (fun t x => L (f t x)) := by
  apply (hf.norm.const_mul ‖L‖).of_le
  filter_upwards [] with t x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact L.le_opNorm _

lemma Bounded.linear_jets (L : F →L[ℝ] G) {f : ℝ → E → F}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hfc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (f t) U) (m : ℕ)
    (hf : Bounded T K (fun t x => iteratedFDeriv ℝ m (f t) x)) :
    Bounded T K (fun t x => iteratedFDeriv ℝ m (fun y => L (f t y)) x) := by
  apply (hf.norm.const_mul ‖L‖).of_le
  filter_upwards [hfc] with t hft x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact L.norm_iteratedFDeriv_comp_left (hft.contDiffAt (hU.mem_nhds (hKU hx))) (by simp)

end EndpointJet

lemma bounded_metric_array_jets
    (Γ : ℝ → E → (Fin n → Fin n → Fin n → ℝ))
    (u : ℝ → E → (Fin n × Fin n → ℝ))
    {T : ℝ} {U K : Set E} (hU : IsOpen U) (hKU : K ⊆ U)
    (hΓc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (Γ t) U)
    (huc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (u t) U)
    (hd : ∀ᶠ t in 𝓝[<] T, ∀ x ∈ U, ∀ i p,
      fderiv ℝ (u t) x (b i) p = ∑ j,
        (Γ t x j i p.1 * u t x (j,p.2) + Γ t x j i p.2 * u t x (p.1,j)))
    (hΓ : ∀ m, EndpointJet.Bounded T K (fun t x => iteratedFDeriv ℝ m (Γ t) x))
    (hu : EndpointJet.Bounded T K u) :
    ∀ m, EndpointJet.Bounded T K (fun t x => iteratedFDeriv ℝ m (u t) x) := by
  apply EndpointJet.bounded_jets_of_bilinear_first_derivative
    (metricArrayCorrection b) Γ u hU hKU hΓc huc _ hΓ hu
  filter_upwards [hd] with t ht x hx
  have he : (fderiv ℝ (u t) x).toLinearMap =
      (metricArrayCorrection b (Γ t x) (u t x)).toLinearMap := by
    apply b.ext
    intro i
    funext p
    exact (ht x hx i p).trans (metricArrayCorrection_apply_basis b _ _ i p).symm
  exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun he w

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
