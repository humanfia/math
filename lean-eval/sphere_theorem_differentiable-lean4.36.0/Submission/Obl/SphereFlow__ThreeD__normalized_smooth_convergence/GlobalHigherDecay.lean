import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.GlobalGradientDecay
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateHigherEnergyNamed
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedIntrinsicEnergyData
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EnergyHierarchyDecay

/-! All-order intrinsic tracefree Ricci decay under the actual frozen flow hypotheses. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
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


variable (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)


set_option maxHeartbeats 800000 in
include hsm hcs htor hmet hR hev in
lemma intrinsic_higher_energy_data (hn : Module.finrank ℝ E = 3)
    (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hdiag : ∀ v : TangentSpace I x, |ricInt (R t) x v v| ≤ (T-t)⁻¹ * (g t).inner x v v) :
    ∃ du dv Lu Lv : ℝ,
      HasDerivAt (fun s => iteratedTracefreeRicciNormSq b g c R k s x) du t ∧
      HasDerivAt (fun s => iteratedTracefreeRicciNormSq b g c R (k+1) s x) dv t ∧
      du ≤ Lu-iteratedTracefreeRicciNormSq b g c R (k+1) t x+
        higherEnergyCost k/(T-t)*iteratedTracefreeRicciNormSq b g c R k t x+
        higherEnergyCost k*(T-t)*(∑ p ∈ positiveAntidiagonal k,
          iteratedTracefreeRicciNormSq b g c R p.1 t x*iteratedTracefreeRicciNormSq b g c R p.2 t x) ∧
      dv ≤ Lv+higherEnergyCost (k+1)/(T-t)*iteratedTracefreeRicciNormSq b g c R (k+1) t x+
        higherEnergyCost (k+1)*(T-t)*(∑ p ∈ positiveAntidiagonal (k+1),
          iteratedTracefreeRicciNormSq b g c R p.1 t x*iteratedTracefreeRicciNormSq b g c R p.2 t x) ∧
      ∀ α γ : ℝ,
        (∀ y, α*iteratedTracefreeRicciNormSq b g c R k t y+
          γ*iteratedTracefreeRicciNormSq b g c R (k+1) t y ≤
          α*iteratedTracefreeRicciNormSq b g c R k t x+
          γ*iteratedTracefreeRicciNormSq b g c R (k+1) t x) → α*Lu+γ*Lv ≤ 0 := by
  classical
  obtain ⟨b',hg0⟩ := exists_orthonormal_chartMetricLocal T g hsm hn x ht
  have hr : 0 < T-t := sub_pos.mpr ht.2
  have hD : 0 ≤ (T-t)⁻¹ := inv_nonneg.mpr hr.le
  have hRc := eval_chartRicciLocal_bound b' T g c R hsm hcs htor hmet hR x ht hdiag hg0
  have hA := eval_chartTracefreeLocal_bound b' T g hsm rfl x ht hD hg0 hRc
  have heval (j : ℕ) : ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)
      (chartIteratedNormLocal b' T g hsm x j) = iteratedTracefreeRicciNormSq b g c R j t x := by
    rw [eval_chartIteratedNormLocal b' T g c R hsm hcs htor hmet hR j x ht,
      iteratedTracefreeRicciNormSq_eq_basis b' g c R b j]
  have hcoord (j : ℕ) (hj : 0 < j) := coordinate_higher_energy_inequality_named
    (chartSpaceDer (I := I) b' T x) (chartTimeDer (I := I) T x)
    (chartSpaceDer_comm b' T x) (chartTimeDer_comm b' T x)
    (chartMetricLocal b' T g hsm x) (chartInverseLocal b' T g hsm x)
    (chartMetricLocal_symm b' T g hsm x) (chartInverseLocal_symm b' T g hsm x)
    (chartMetricLocal_mul_inverse b' T g hsm x) (chartInverseLocal_mul_metric b' T g hsm x)
    (chartGammaLocal b' T g hsm x) (chartRicciLocal b' T g hsm x) (chartScalarLocal b' T g hsm x)
    (Function.uncurry (chartTracefreeLocal b' T g hsm x)) (chartIteratedNormLocal b' T g hsm x)
    rfl rfl rfl rfl (fun _ => rfl)
    (chartMetricLocal_flow b' T g c R hsm hcs htor hmet hR hev x)
    (ScalarChart.evalAt _ (flowChartPoint (I := I) T x ht)) hg0
    (eval_chartInverseLocal_orthonormal b' T g hsm x ht hg0) hr
    (fun i j => (hRc i j).trans (by simp only [div_eq_mul_inv]; linarith only [hD]))
    (fun i j => (hA i j).trans (by simp only [div_eq_mul_inv]; linarith only [hD])) j hj
  apply intrinsic_iterated_norm_data_of_local_estimates b' T g c R hsm hcs htor hmet hR hn b x ht k
    (higherEnergyCost k/(T-t)) (higherEnergyCost (k+1)/(T-t))
    (higherEnergyCost k*(T-t)*(∑ p ∈ positiveAntidiagonal k,
      iteratedTracefreeRicciNormSq b g c R p.1 t x*iteratedTracefreeRicciNormSq b g c R p.2 t x))
    (higherEnergyCost (k+1)*(T-t)*(∑ p ∈ positiveAntidiagonal (k+1),
      iteratedTracefreeRicciNormSq b g c R p.1 t x*iteratedTracefreeRicciNormSq b g c R p.2 t x))
  · have h := hcoord k hk
    simpa only [heval] using h
  · have h := hcoord (k+1) (by omega)
    simp only [heval] at h ⊢
    have hnonneg := iteratedTracefreeRicciNormSq_nonneg b g c R hn ((k+1)+1) t x
    linarith

variable [CompactSpace M]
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
          ε * ((g t).inner x u u * (g t).inner x v v))


include hsm hcs htor hmet hR hev hδ hpin hsec in
lemma all_iterated_tracefree_norm_power_decay (hn : Module.finrank ℝ E = 3) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 2 ∧ ∀ k : ℕ, 0 < k → ∃ a ∈ Ioo 0 T, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico a T, ∀ x, iteratedTracefreeRicciNormSq b g c R k t x ≤ B*(T-t)^(β-2-k) := by
  obtain ⟨a₀,B₁,β,ha₀,hB₁,hβ,hβ2,hbase⟩ := tracefreeRicciGradientNormSq_power_decay
    b T g c R hsm hcs htor hmet hR hev hδ hpin hsec hn
  obtain ⟨a₁,ha₁,hdiag⟩ := eventual_ricci_diagonal_bound T g R hn hsec
  let a := max a₀ a₁
  have ha : a ∈ Ioo 0 T := ⟨ha₀.1.trans_le (le_max_left _ _), max_lt ha₀.2 ha₁.2⟩
  have hsub : Ico a T ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ :=
    fun p hp => ⟨⟨ha.1.le.trans hp.1.1, hp.1.2⟩, trivial⟩
  have hh := all_order_decay_from_energy_hierarchy (iteratedTracefreeRicciNormSq b g c R)
    higherEnergyCost ha.2 hβ.le hβ2 hB₁ (fun j => (higherEnergyCost_pos j).le)
    (fun j => (iteratedTracefreeRicciNormSq_continuousOn b T g c R hsm hcs htor hmet hR j).mono hsub)
    (fun j t _ x => iteratedTracefreeRicciNormSq_nonneg b g c R hn j t x)
    (fun j hj t ht x => intrinsic_higher_energy_data b T g c R hsm hcs htor hmet hR hev hn j hj
      ⟨ha.1.trans ht.1,ht.2⟩ x (hdiag t ⟨(le_max_right _ _).trans ht.1.le,ht.2⟩ x))
    (by
      intro t ht x
      rw [iteratedTracefreeRicciNormSq_one b T g c R hsm hcs htor hmet hR
        ⟨ha.1.trans_le ht.1,ht.2⟩ x]
      exact hbase t ⟨(le_max_left _ _).trans ht.1,ht.2⟩ x)
  refine ⟨β,hβ,hβ2,?_⟩
  intro k hk
  obtain ⟨a',ha',B,hB,hbound⟩ := hh k hk
  exact ⟨a',⟨ha.1.trans_le ha'.1,ha'.2⟩,B,hB,hbound⟩

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
