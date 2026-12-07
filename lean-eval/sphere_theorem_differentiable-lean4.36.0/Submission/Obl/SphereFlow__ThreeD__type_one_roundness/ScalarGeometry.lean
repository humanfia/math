import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Geometry
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ScalarRate

/-! The intrinsic scalar trace of the supplied finite-time flow. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise scalar trace, with a fixed model-space basis used only in its definition. -/
noncomputable def scalarTrace
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) : ℝ :=
  traceForm (Module.finBasis ℝ E) (fun v w => g.inner x v w) (fun v w => ricInt R x v w)

/-- The scalar trace is the sum of the unit Ricci values in any orthonormal frame. -/
theorem scalarTrace_eq_sum
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    scalarTrace g R x = ∑ i, LinearMap.trace ℝ E (((R x).flip (e i)).flip (e i)) := by
  classical
  let G := bil (E := E) (g.inner x)
  let b := Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.orthoBasis G e he
  have hb : ∀ i, b i = e i := fun i =>
    Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.orthoBasis_apply G e he i
  have hgram : (Matrix.of fun i j => G (b i) (b j)) = 1 := by
    ext i j
    simp only [Matrix.of_apply, hb, G, bil_apply, Matrix.one_apply]
    exact he i j
  have hdet := (gram_posDef (Module.finBasis ℝ E) G (fun v w => g.symm x v w)
    (fun v hv => g.pos x v hv)).det_pos.ne'
  have h := traceForm_eq_basis (Module.finBasis ℝ E) b G (ricBil R x) hdet
  change scalarTrace g R x = _ at h
  rw [h, hgram, inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ricBil_apply, hb, ricInt]

/-- Positive Ricci curvature gives positive scalar curvature. -/
theorem scalarTrace_pos
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : 0 < Module.finrank ℝ E)
    (hpos : ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R x).flip v).flip v)) (x : M) :
    0 < scalarTrace g R x :=
  traceForm_pos hdim (Module.finBasis ℝ E) (bil (E := E) (g.inner x))
    (fun v w => g.symm x v w) (fun v hv => g.pos x v hv) (ricBil R x)
    (fun v hv => hpos x v hv)

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]

/-- The smoothness and curvature identification assumptions of the supplied flow. -/
structure FlowGeometry (T : ℝ)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  smooth : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
    (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun p : ℝ × M => @TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ)
  connection : ∀ t ∈ Ico 0 T,
    (c t).ContMDiffCovariantDerivative ∞ ∧ (c t).torsion = 0 ∧
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (g t)) (c t) ∧
    ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x

/-- Joint smoothness of the intrinsic scalar trace on the full half-open time interval. -/
theorem FlowGeometry.scalar_smooth
    {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (F : FlowGeometry T g c R) (hT : 0 < T) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => scalarTrace (g p.1) (R p.1) p.2) (Ico 0 T ×ˢ univ) := by
  obtain ⟨S, hS, hframe⟩ := Submission.SphereFlow.RicciFlow.scalar_trace_regular g c T hT
    (fun t ht => ⟨(F.connection t ht).2.1, (F.connection t ht).2.2.1⟩)
    (fun X Y hX hY =>
      Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_pairing_smooth
        g (Ico 0 T) F.smooth X Y hX hY)
  apply hS.congr
  rintro ⟨t, x⟩ ⟨ht, -⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hex (i : Fin (Module.finrank ℝ E)) :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (e i)
  choose X hX hXe using hex
  have hON : ∀ i j, (g t).inner x (X i x) (X j x) = if i = j then 1 else 0 := by
    intro i j
    rw [hXe, hXe]
    exact e.inner_eq_ite i j
  have hleft := Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.traceForm_frame
    (g t) (c t) (R t) (F.connection t ht).2.2.2 (Module.finBasis ℝ E) X hX x hON
  exact hleft.trans (hframe t ht X hX x hON).symm

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
