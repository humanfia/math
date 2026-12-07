import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Flow

/-!
An intrinsic Ricci quadratic form for smooth metrics. The final assembly theorem
reduces the frozen flow interface to the metric evolution equation for this form.
-/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

section Independence

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The choice of compatible torsion-free connection does not affect curvature on
smooth fields; no equality on nonsmooth sections is asserted. -/
lemma curvature_connection_independent
    (c c' : CovariantDerivative I E (TangentSpace I : M → Type _))
    [c.ContMDiffCovariantDerivative ∞] [c'.ContMDiffCovariantDerivative ∞]
    (htor : c.torsion = 0) (htor' : c'.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible c)
    (hmet' : LeanEval.Geometry.SphereTheorem.IsMetricCompatible c')
    (X Y Z : Fields I M) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv c X Y Z x =
      LeanEval.Geometry.SphereTheorem.curv c' X Y Z x := by
  have hn : nabla c = nabla c' := by
    ext U V y
    exact (Submission.Seed.SphereBridge.isLeviCivitaConnection c htor hmet).uniqueness I
      (Submission.Seed.SphereBridge.isLeviCivitaConnection c' htor' hmet')
      V.mdifferentiableAt (U y)
  rw [← curvature_eq c htor X Y Z x, ← curvature_eq c' htor' X Y Z x]
  simp only [curvature, bracket, hn]

end Independence

/-- Curvature witnesses for the same smooth metric agree, even if their connections
differ on nonsmooth sections. -/
lemma GeometryWitness.curvature_unique
    {g : RiemannianMetric (TangentSpace I : M → Type _)} (hg : SmoothMetric g)
    {c c' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R R' : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : GeometryWitness g c R) (h' : GeometryWitness g c' R') : R = R' := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have : c.ContMDiffCovariantDerivative ∞ := h.1
  have : c'.ContMDiffCovariantDerivative ∞ := h'.1
  apply curvature_representative_unique c R R'
  · intro X Y Z x
    exact h.2.2.2 X Y Z X.contMDiff Y.contMDiff Z.contMDiff x
  · intro X Y Z x
    exact (h'.2.2.2 X Y Z X.contMDiff Y.contMDiff Z.contMDiff x).trans
      (curvature_connection_independent c' c h'.2.1 h.2.1 h'.2.2.1 h.2.2.1 X Y Z x)

variable [I.Boundaryless] [CompactSpace M]

/-- A chosen connection and curvature witness for a given metric. -/
structure MetricGeometry (g : RiemannianMetric (TangentSpace I : M → Type _)) where
  connection : CovariantDerivative I E (TangentSpace I : M → Type _)
  curvature : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E
  property : GeometryWitness g connection curvature

noncomputable def metricGeometry
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g) :
    MetricGeometry g :=
  let h := exists_connection_curvature g hg
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- The Ricci quadratic form, with the trace convention of the frozen theorem. -/
noncomputable def ricciForm
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    (x : M) (v : TangentSpace I x) : ℝ :=
  LinearMap.trace ℝ E ((((metricGeometry g hg).curvature x).flip v).flip v)

lemma ricciForm_eq
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (h : GeometryWitness g c R)
    (x : M) (v : TangentSpace I x) :
    ricciForm g hg x v = LinearMap.trace ℝ E (((R x).flip v).flip v) := by
  unfold ricciForm
  rw [GeometryWitness.curvature_unique hg (metricGeometry g hg).property h]

/-- The analytic equation that remains after the geometric witnesses are constructed. -/
def MetricEvolution (L : WithTop ℝ)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (hg : JointlySmooth g (timeDomain L)) : Prop :=
  ∀ t (ht : t ∈ timeDomain L), ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * ricciForm (g t) (hg.slice ht) x v) (timeDomain L) t

/-- A metric solution supplies all the witnesses of the frozen classical flow
predicate. Outside the time domain the witnesses are extended by their values at zero. -/
theorem classicalFlow_of_metricEvolution
    {L : WithTop ℝ} (hL : 0 < L)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (hg : JointlySmooth g (timeDomain L)) (heq : MetricEvolution L g hg) :
    ∃ (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), ClassicalFlow L g c R := by
  classical
  let initial := metricGeometry (g 0) (hg.slice (zero_mem_timeDomain hL))
  let c := fun t => if ht : t ∈ timeDomain L then
    (metricGeometry (g t) (hg.slice ht)).connection else initial.connection
  let R := fun t => if ht : t ∈ timeDomain L then
    (metricGeometry (g t) (hg.slice ht)).curvature else initial.curvature
  refine ⟨c, R, (classicalFlow_iff L g c R).mpr ⟨hg, ?_⟩⟩
  intro t ht
  have hc : c t = (metricGeometry (g t) (hg.slice ht)).connection := dite_eq_left ht
  have hR : R t = (metricGeometry (g t) (hg.slice ht)).curvature := dite_eq_left ht
  rw [hc, hR]
  exact ⟨(metricGeometry (g t) (hg.slice ht)).property, heq t ht⟩

/-- Conversely, a classical solution satisfies the equation for the intrinsic Ricci form. -/
lemma ClassicalFlow.metricEvolution
    {L : WithTop ℝ}
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : ClassicalFlow L g c R) : MetricEvolution L g h.1 := by
  intro t ht x v
  obtain ⟨hG, heq⟩ := (classicalFlow_iff L g c R).mp h |>.2 t ht
  rw [ricciForm_eq (g t) (h.1.slice ht) hG x v]
  exact heq x v

/-- An exact metric-only reduction of short-time existence. This is an equivalence,
not a proof that either side exists for an arbitrary initial metric. -/
theorem short_time_iff_metricEvolution
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) :
    (∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < T ∧ g 0 = g₀ ∧ ClassicalFlow T g c R) ↔
    (∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)),
      0 < T ∧ g 0 = g₀ ∧ ∃ hg : JointlySmooth g (timeDomain T), MetricEvolution T g hg) := by
  constructor
  · rintro ⟨T, g, c, R, hT, hg₀, h⟩
    exact ⟨T, g, hT, hg₀, h.1, h.metricEvolution⟩
  · rintro ⟨T, g, hT, hg₀, hg, heq⟩
    obtain ⟨c, R, h⟩ := classicalFlow_of_metricEvolution (by exact_mod_cast hT) g hg heq
    exact ⟨T, g, c, R, hT, hg₀, h⟩

/-- Ricci-flat initial metrics have stationary classical solutions. -/
theorem short_time_of_ricci_zero
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hg₀ : SmoothMetric g₀)
    (hRic : ∀ x (v : TangentSpace I x), ricciForm g₀ hg₀ x v = 0) :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < T ∧ g 0 = g₀ ∧ ClassicalFlow T g c R := by
  let G := metricGeometry g₀ hg₀
  exact ⟨1, fun _ => g₀, fun _ => G.connection, fun _ => G.curvature,
    zero_lt_one, rfl, stationary_classicalFlow 1 g₀ hg₀ G.connection G.curvature G.property hRic⟩

/-- In the zero-dimensional case the Ricci form vanishes, so short-time existence
needs no evolution construction. -/
theorem short_time_of_subsingleton [Subsingleton E]
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hg₀ : SmoothMetric g₀) :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < T ∧ g 0 = g₀ ∧ ClassicalFlow T g c R := by
  apply short_time_of_ricci_zero g₀ hg₀
  intro x v
  unfold ricciForm
  have hzero : (((metricGeometry g₀ hg₀).curvature x).flip v).flip v = 0 :=
    Subsingleton.elim _ _
  simp only [hzero, map_zero]

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
