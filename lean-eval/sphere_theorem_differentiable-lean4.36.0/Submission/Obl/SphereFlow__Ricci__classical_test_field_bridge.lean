import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Smooth
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Algebra
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Geometry

/-!
Convert a classical Ricci flow to its scalar test-field formulation. The metric
section gives smooth scalar pairings; polarization of the diagonal equation and
the orthonormal-basis trace formula give its mixed evolution equation. At time
zero we use the prescribed connection, whose curvature agrees on smooth fields
by Levi-Civita uniqueness.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge

theorem finish : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) (testFlow : ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ cov₀ : CovariantDerivative I E (TangentSpace I : M → Type _), CovariantDerivative.ContMDiffCovariantDerivative cov₀ (⊤ : ℕ∞) → cov₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g 0)) cov₀ → ∃ D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _), D 0 = cov₀ ∧ testFlow T g D ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x) = (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x))) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) (fun T g D => (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ T hT g c R hflow cov₀ hcov₀ htor₀ hmet₀
  classical
  dsimp only at hflow ⊢
  have hJ : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} = Ico 0 T := by
    ext t
    simp
  rw [hJ] at hflow
  obtain ⟨hg, hc⟩ := hflow
  let D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _) :=
    fun t => if t = 0 then cov₀ else c t
  have hcurv (t : ℝ) (ht : t ∈ Ico 0 T)
      (X Y Z : (x : M) → TangentSpace I x)
      (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
      (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)))
      (hZ : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x))) (x : M) :
      LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x =
        LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x := by
    by_cases ht₀ : t = 0
    · subst t
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g 0⟩
      let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
        ⟨(g 0).inner, metric_slice_smooth g (Ico 0 T) hg ht, fun _ _ _ => rfl⟩
      let : CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞ := hcov₀
      let : CovariantDerivative.ContMDiffCovariantDerivative (c 0) ∞ := (hc 0 ht).1
      have h₀ := Submission.Seed.SphereBridge.isLeviCivitaConnection cov₀ htor₀ hmet₀
      have hc₀ := Submission.Seed.SphereBridge.isLeviCivitaConnection (c 0)
        (hc 0 ht).2.1 (hc 0 ht).2.2.1
      simp only [D, ite_eq_left rfl]
      exact Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive.curv_eq_of_leviCivita
        cov₀ (c 0) h₀ hc₀ ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ x
    · simp only [D, ite_eq_right ht₀]
  refine ⟨D, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [D]
  · intro t ht
    by_cases ht₀ : t = 0
    · subst t
      simpa only [D, ite_eq_left rfl] using And.intro htor₀ hmet₀
    · simpa only [D, ite_eq_right ht₀] using And.intro (hc t ht).2.1 (hc t ht).2.2.1
  · intro X Y hX hY
    exact metric_pairing_smooth g (Ico 0 T) hg X Y hX hY
  · intro t ht X Y hX hY e he x hframe
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
    let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
      ⟨(g t).inner, metric_slice_smooth g (Ico 0 T) hg ht, fun _ _ _ => rfl⟩
    let : CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞ := (hc t ht).1
    have hsym := tensor_inner_mixed_symm (c t) (hc t ht).2.1 (hc t ht).2.2.1
      (R t) (hc t ht).2.2.2.1 x
    have hd := mixed_derivative (V := TangentSpace I x) (fun s => (g s).inner x)
      (fun s => (g s).symm x) (R t x) (fun i => e i x) hframe
      (fun i => hsym (e i x)) (Ico 0 T) t ((hc t ht).2.2.2.2 x) (X x) (Y x)
    convert hd using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x) =
      (g t).inner x (R t x (e i x) (X x) (Y x)) (e i x)
    rw [hcurv t ht (e i) X Y (he i) hX hY x,
      (hc t ht).2.2.2.1 (e i) X Y (he i) hX hY x]
  · intro t ht X Y hX hY x
    rw [hcurv t ht X Y Y hX hY hY x]

end Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge

theorem Submission.SphereFlow.Ricci.classical_test_field_bridge : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) (testFlow : ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → Prop) => ∀ T : ℝ, 0 < T → ∀ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), flow (T : WithTop ℝ) g c R → ∀ cov₀ : CovariantDerivative I E (TangentSpace I : M → Type _), CovariantDerivative.ContMDiffCovariantDerivative cov₀ (⊤ : ℕ∞) → cov₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g 0)) cov₀ → ∃ D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _), D 0 = cov₀ ∧ testFlow T g D ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x) = (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x))) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) (fun T g D => (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t)) :=
  Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.finish
