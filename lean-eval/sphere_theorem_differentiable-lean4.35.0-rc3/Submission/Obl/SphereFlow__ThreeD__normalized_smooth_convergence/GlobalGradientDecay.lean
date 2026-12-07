import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IntrinsicEnergyDecay

/-! Global first derivative power decay from Ricci pinching. -/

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
lemma tracefreeRicciGradientNormSq_power_decay (hn : Module.finrank ℝ E = 3) :
    ∃ a B β : ℝ, a ∈ Ioo 0 T ∧ 0 ≤ B ∧ 0 < β ∧ β ≤ 2 ∧
      ∀ t ∈ Ico a T, ∀ x, tracefreeRicciGradientNormSq b g c R t x ≤ B * (T-t)^(β-3) := by
  obtain ⟨a₀,B,β,ha₀,hB,hβ,hβ2,hU⟩ :=
    tracefreeRicciNormSq_power_decay b T g c R hn hsm hcs htor hmet hR hδ hpin hsec
  obtain ⟨a₁,ha₁,hdiag⟩ := eventual_ricci_diagonal_bound T g R hn hsec
  let a := max a₀ a₁
  have ha : a ∈ Ioo 0 T := ⟨ha₀.1.trans_le (le_max_left _ _), max_lt ha₀.2 ha₁.2⟩
  have hsub : Ico a T ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ :=
    fun p hp => ⟨⟨ha.1.le.trans hp.1.1, hp.1.2⟩, trivial⟩
  have hh := bernstein_extinction_power_of_pointwise_data
    (tracefreeRicciNormSq b g R) (tracefreeRicciGradientNormSq b g c R)
    (a := a) (T := T) (B := B) (C := 2400000) (β := β) hB (by norm_num) hβ2
    ((tracefreeRicciNormSq_continuousOn b T g c R hsm hcs htor hmet hR).mono hsub)
    ((tracefreeRicciGradientNormSq_continuousOn b T g c R hsm hcs htor hmet hR).mono hsub)
    (fun t ht x => ⟨tracefreeRicciNormSq_nonneg b g R hn t x,
      hU t ⟨(le_max_left _ _).trans ht.1, ht.2⟩ x⟩)
    (fun t ht x => tracefreeRicciGradientNormSq_nonneg b g c R hn t x)
    (fun t ht x => intrinsic_energy_data b T g c R hsm hcs htor hmet hR hev hn
      ⟨ha.1.trans ht.1, ht.2⟩ x (hdiag t ⟨(le_max_right _ _).trans ht.1.le, ht.2⟩ x))
  refine ⟨(a+T)/2, (1+2400000)^2*B, β, ⟨?_,?_⟩, ?_, hβ, hβ2, hh⟩
  · linarith [ha.1, ha.2]
  · linarith [ha.2]
  · positivity

include hsm hcs htor hmet hR hev hδ hpin hsec in
lemma scalar_gradient_power_decay (hn : Module.finrank ℝ E = 3) :
    ∃ a B β : ℝ, a ∈ Ico 0 T ∧ 0 ≤ B ∧ 0 < β ∧
      ∀ t ∈ Ico a T, ∀ x (v : TangentSpace I x),
        (mvfderiv I (Sint b g R t) x v)^2 ≤ B * (T-t)^(β-3) * (g t).inner x v v := by
  obtain ⟨a,B,β,ha,hB,hβ,_,hV⟩ := tracefreeRicciGradientNormSq_power_decay b T g c R
    hsm hcs htor hmet hR hev hδ hpin hsec hn
  refine ⟨a,108*B,β,⟨ha.1.le,ha.2⟩,by positivity,hβ,?_⟩
  intro t ht x v
  have hg : 0 ≤ (g t).inner x v v := by
    by_cases hv : v = 0
    · rw [hv]; simp
    · exact ((g t).pos x v hv).le
  calc
    _ ≤ 108 * tracefreeRicciGradientNormSq b g c R t x * (g t).inner x v v :=
      intrinsic_scalar_gradient_sq_le b T g c R hsm hcs htor hmet hR hn
        ⟨ha.1.trans_le ht.1,ht.2⟩ x v
    _ ≤ 108 * (B * (T-t)^(β-3)) * (g t).inner x v v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hV t ht x) (by norm_num)) hg
    _ = _ := by ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
