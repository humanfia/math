import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.ThreeD.positive_ricci_finite_lifetime`

A classical Ricci flow on a compact connected three-manifold whose initial Ricci form is positive
cannot exist for all time. The scalar curvature `S` is positive at time `0` and satisfies
`∂ₜ S = Δ S + 2 |Ric|² ≥ Δ S + (2/3) S²`; by the maximum principle its minimum blows up in
finite time, while an immortal flow would keep it continuous on every compact time interval.

* `Defs`: the curvature formulas in coordinates;
* `Ring`: `∂ₜ S = Δ S + 2 |Ric|²` and the symmetry of Ricci as differential-ring identities;
* `Germ`: these identities for smooth functions at interior points;
* `Bridge`: the curvature of the flow's connection in coordinates;
* `Smooth`, `Calc`, `LinAlg`: smoothness in charts, calculus on `[0, ∞) × U`, linear algebra;
* `MaxPrinciple`: the comparison argument;
* `Glue`: the assembly at a spatial minimum.
-/

open Set Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

theorem Submission.SphereFlow.ThreeD.positive_ricci_finite_lifetime : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ (L : WithTop ℝ) (g : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), Module.finrank ℝ E = 3 → 0 < L → flow L g c R → (∀ x (v : TangentSpace I x), v ≠ 0 → 0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v)) → ∃ T : ℝ, L = T) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ L g c R hdim hL hflow hpos
  induction L using WithTop.recTopCoe with
  | coe T => exact ⟨T, rfl⟩
  | top =>
    exfalso
    have hD : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < ⊤} = Ici 0 := by
      ext t; simp
    simp only [hD] at hflow
    obtain ⟨hsm, hper⟩ := hflow
    let b : Module.Basis (Fin 3) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
    have hcs : ∀ t, 0 ≤ t → CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) :=
      fun t ht => (hper t ht).1
    have htor : ∀ t, 0 ≤ t → (c t).torsion = 0 := fun t ht => (hper t ht).2.1
    have hmet := fun t (ht : 0 ≤ t) => (hper t ht).2.2.1
    have hR := fun t (ht : 0 ≤ t) => (hper t ht).2.2.2.1
    have hev := fun t (ht : 0 ≤ t) => (hper t ht).2.2.2.2
    exact maxPrinciple_contradiction (Sint b g R) (2 / 3) (by norm_num)
      (Sint_continuousOn b g hsm c R hcs htor hmet hR)
      (Sint_pos_zero b g R (by norm_num) hpos)
      (fun t ht x hx => Sint_min b g hsm c R hcs htor hmet hR hev rfl ht x hx)
