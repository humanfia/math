import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Ricci

/-!
The intrinsic gauge term in the Ricci--DeTurck equation. These interfaces
separate the construction of a parabolic solution from the geometric operation
of removing its gauge. Neither existence statement is assumed globally.
-/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Joint smoothness of a time-dependent vector field, including boundary times. -/
def JointlySmoothField (W : ℝ → (x : M) → TangentSpace I x) (D : Set ℝ) : Prop :=
  ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) I.tangent ∞
    (fun p : ℝ × M => TotalSpace.mk' E p.2 (W p.1 p.2)) (D ×ˢ Set.univ)

lemma JointlySmoothField.slice {W : ℝ → (x : M) → TangentSpace I x}
    {D : Set ℝ} (hW : JointlySmoothField W D) {t : ℝ} (ht : t ∈ D) :
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (W t x)) :=
  hW.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨ht, Set.mem_univ x⟩)

/-- The quadratic Lie derivative of a metric along a vector field, expressed
using a torsion-free metric-compatible connection. -/
def gaugeTerm (g : RiemannianMetric (TangentSpace I : M → Type _))
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (W : (x : M) → TangentSpace I x) (x : M) (v : TangentSpace I x) : ℝ :=
  2 * g.inner x (c W x v) v

/-- The gauge term does not depend on the representative of the Levi-Civita
connection on nonsmooth fields. -/
lemma gaugeTerm_connection_independent
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    {c c' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R R' : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : GeometryWitness g c R) (h' : GeometryWitness g c' R')
    (W : (x : M) → TangentSpace I x)
    (hW : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (W x)))
    (x : M) (v : TangentSpace I x) :
    gaugeTerm g c W x v = gaugeTerm g c' W x v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  have heq : c W x v = c' W x v :=
    (Submission.Seed.SphereBridge.isLeviCivitaConnection c h.2.1 h.2.2.1).uniqueness I
      (Submission.Seed.SphereBridge.isLeviCivitaConnection c' h'.2.1 h'.2.2.1)
      (hW.mdifferentiable (by simp) x) v
  unfold gaugeTerm
  rw [heq]

/-- Ricci evolution with a smooth gauge term. The sign is chosen so that
pullback by the flow of `-W` removes it. -/
def GaugedFlow (L : WithTop ℝ)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (W : ℝ → (x : M) → TangentSpace I x) : Prop :=
  JointlySmooth g (timeDomain L) ∧ JointlySmoothField W (timeDomain L) ∧
    ∀ t ∈ timeDomain L, GeometryWitness (g t) (c t) (R t) ∧
      ∀ x (v : TangentSpace I x),
        HasDerivWithinAt (fun s => (g s).inner x v v)
          (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v) +
            gaugeTerm (g t) (c t) (W t) x v) (timeDomain L) t

lemma GaugedFlow.mono {L K : WithTop ℝ} (hKL : K ≤ L)
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    {W : ℝ → (x : M) → TangentSpace I x} (h : GaugedFlow L g c R W) :
    GaugedFlow K g c R W := by
  have hsub : timeDomain K ⊆ timeDomain L :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hKL⟩
  refine ⟨h.1.mono (Set.prod_mono hsub (fun _ h => h)),
    h.2.1.mono (Set.prod_mono hsub (fun _ h => h)), ?_⟩
  intro t ht
  exact ⟨(h.2.2 t (hsub ht)).1, fun x v => (h.2.2 t (hsub ht)).2 x v |>.mono hsub⟩

variable [I.Boundaryless] [CompactSpace M]

/-- The metric and vector-field form of the gauged equation uses the previously
constructed canonical connection and intrinsic Ricci quadratic form. -/
def GaugedMetricEvolution (L : WithTop ℝ)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (hg : JointlySmooth g (timeDomain L))
    (W : ℝ → (x : M) → TangentSpace I x) : Prop :=
  ∀ t (ht : t ∈ timeDomain L), ∀ x (v : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v v)
      (-2 * ricciForm (g t) (hg.slice ht) x v +
        gaugeTerm (g t) (metricGeometry (g t) (hg.slice ht)).connection (W t) x v)
      (timeDomain L) t

lemma GaugedFlow.metricEvolution {L : WithTop ℝ}
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    {W : ℝ → (x : M) → TangentSpace I x} (h : GaugedFlow L g c R W) :
    GaugedMetricEvolution L g h.1 W := by
  intro t ht x v
  obtain ⟨hG, heq⟩ := h.2.2 t ht
  rw [ricciForm_eq (g t) (h.1.slice ht) hG x v,
    gaugeTerm_connection_independent (g t) (h.1.slice ht)
      (metricGeometry (g t) (h.1.slice ht)).property hG (W t) (h.2.1.slice ht) x v]
  exact heq x v

/-- Witness selection for a solution of the gauged metric equation. -/
theorem gaugedFlow_of_metricEvolution {L : WithTop ℝ} (hL : 0 < L)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (hg : JointlySmooth g (timeDomain L))
    (W : ℝ → (x : M) → TangentSpace I x)
    (hW : JointlySmoothField W (timeDomain L)) (heq : GaugedMetricEvolution L g hg W) :
    ∃ (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), GaugedFlow L g c R W := by
  classical
  let initial := metricGeometry (g 0) (hg.slice (zero_mem_timeDomain hL))
  let c := fun t => if ht : t ∈ timeDomain L then
    (metricGeometry (g t) (hg.slice ht)).connection else initial.connection
  let R := fun t => if ht : t ∈ timeDomain L then
    (metricGeometry (g t) (hg.slice ht)).curvature else initial.curvature
  refine ⟨c, R, hg, hW, ?_⟩
  intro t ht
  have hc : c t = (metricGeometry (g t) (hg.slice ht)).connection := dite_eq_left ht
  have hR : R t = (metricGeometry (g t) (hg.slice ht)).curvature := dite_eq_left ht
  rw [hc, hR]
  exact ⟨(metricGeometry (g t) (hg.slice ht)).property, heq t ht⟩

/-- The two independent tasks in a DeTurck proof assemble into the exact
short-time conclusion. Both inputs are explicit hypotheses. -/
theorem short_time_of_gauged_existence_and_removal
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hsolve : ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
      (W : ℝ → (x : M) → TangentSpace I x),
      0 < T ∧ g 0 = g₀ ∧ GaugedFlow T g c R W)
    (hremove : ∀ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
      (W : ℝ → (x : M) → TangentSpace I x), 0 < T → GaugedFlow T g c R W →
      ∃ (S : ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
        (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
        0 < S ∧ g' 0 = g 0 ∧ ClassicalFlow S g' c' R') :
    ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      0 < T ∧ g 0 = g₀ ∧ ClassicalFlow T g c R := by
  obtain ⟨T, g, c, R, W, hT, hinit, hflow⟩ := hsolve
  obtain ⟨S, g', c', R', hS, hinit', hflow'⟩ := hremove T g c R W hT hflow
  exact ⟨S, g', c', R', hS, hinit'.trans hinit, hflow'⟩

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
