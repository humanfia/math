import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.Trace

/-!
The contracted Bianchi identity in a smooth frame orthonormal near the evaluation point.
Smoothness of the metric makes the compatible torsion-free connection smooth. The
smooth-field second Bianchi identity is then contracted twice; the skew connection
coefficients cancel every differentiated-frame term.
-/

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

open Submission.Obl.SphereFlow__quarter_pinched_pic2

theorem _root_.Submission.SphereFlow.ScalarEvolution.contracted_bianchi : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : CovariantDerivative I E (TangentSpace I : M → Type _)), D.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) D → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => g.inner x (X x) (Y x))) → ∀ f : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) f → (∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) → f x = ∑ i, ∑ j, g.inner x (LeanEval.Geometry.SphereTheorem.curv D (e i) (e j) (e j) x) (e i x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, Filter.Eventually (fun y : M => ∀ i j, g.inner y (e i y) (e j y) = if i = j then 1 else 0) (nhds x) → ∀ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → (fun (ric : ((x : M) → TangentSpace I x) → ((x : M) → TangentSpace I x) → M → ℝ) => (∑ i, (mvfderiv I (fun y : M => ric (e i) X y) x (e i x) - ric (fun y : M => D (e i) y (e i y)) X x - ric (e i) (fun y : M => D X y (e i y)) x)) = (1 / 2 : ℝ) * mvfderiv I f x (X x)) (fun (A B : (x : M) → TangentSpace I x) (y : M) => ∑ k, g.inner y (LeanEval.Geometry.SphereTheorem.curv D (e k) A B y) (e k y)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ g D htor hmet hg f hf htrace e he x hx X hX
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    Submission.Obl.constant_curvature_sphere.smooth_tangentMetric_of_weak g hg
  let : D.ContMDiffCovariantDerivative ∞ :=
    Submission.Obl.SphereFlow__connection_regularity.contMDiffCovariantDerivative_of_leviCivita
      (Submission.Seed.SphereBridge.isLeviCivitaConnection D htor hmet)
  let ee : Fin (Module.finrank ℝ E) → Fields I M := fun i => ⟨e i, he i⟩
  let XX : Fields I M := ⟨X, hX⟩
  have horth : ∀ᶠ y in 𝓝 x, ∀ i j,
      inner ℝ (ee i y) (ee j y) = if i = j then 1 else 0 := hx
  have hB := bianchi_fields D htor hmet ee x horth XX
  have hs : ⇑(∑ i, ric D ee (ee i) (ee i)) =ᶠ[𝓝 x] f := by
    filter_upwards [hx] with y hy
    rw [htrace e he y hy]
    simp only [scalar_sum_apply, coe_ric D htor]
    change (∑ i, ∑ k, g.inner y
      (LeanEval.Geometry.SphereTheorem.curv D (e k) (e i) (e i) y) (e k y)) = _
    exact Finset.sum_comm
  have hd : dir XX (∑ i, ric D ee (ee i) (ee i)) x = mvfderiv I f x (X x) := by
    change mvfderiv I _ x (X x) = _
    unfold mvfderiv
    rw [hs.mfderiv_eq, hs.self_of_nhds]
    rfl
  rw [hd] at hB
  have hinner (y : M) (v w : TangentSpace I y) : inner ℝ v w = g.inner y v w := rfl
  simpa only [dir_apply, coe_ric D htor, hinner, ee, XX, nabla,
    LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coeFn_mk] using hB

end Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
