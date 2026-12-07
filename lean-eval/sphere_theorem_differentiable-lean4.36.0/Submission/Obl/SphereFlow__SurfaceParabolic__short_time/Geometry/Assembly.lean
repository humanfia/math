import Mathlib
import ChallengeDeps
import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Charts
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.GeomTarget
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.AssemblyCharts
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.AssemblyAtlas
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Geometry.AssemblyOrtho

/-!
# Assembly: the frozen statement from the analytic core and the geometric data

`main_of_act`: the analytic core `ACT` together with the existence of `GeomData` (for every
compact boundaryless surface with a smooth metric and its Levi-Civita connection) gives the frozen
statement `Submission.SphereFlow.SurfaceParabolic.short_time`.

The proof builds the finite `R2`-atlas of `Assembly.exists_chR2_atlas`, the elliptic operator
`Assembly.ellOp` (compatible on overlaps since the frozen expression does not depend on the chart,
`Assembly.ellOp_compatible`) and the glued curvature function `Assembly.curvFn`, applies `ACT`,
and identifies the glued operator minus the curvature function with the frozen expression
(`Assembly.ellOp_op_sub_curvFn`). The helper results live in the namespace `Assembly`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace Assembly

/-- The chart formula of the zero function vanishes. -/
theorem chartFormula_const_zero {α : Type*} (a : R2 → Fin 2 → Fin 2 → ℝ) (b : R2 → Fin 2 → ℝ)
    (g : R2 → α) (y : R2) : chartFormula a b ((fun _ : α => (0 : ℝ)) ∘ g) y = 0 := by
  simp [chartFormula, Function.comp_def]

/-- The support of `σ ^ 2 * g` lies in the support of `σ`. -/
theorem tsupport_sq_mul_subset {X : Type*} [TopologicalSpace X] (σ g : X → ℝ) :
    tsupport (fun x => σ x ^ 2 * g x) ⊆ tsupport σ := by
  apply closure_mono
  intro x hx
  simp only [Function.mem_support] at hx ⊢
  intro h
  apply hx
  simp [h]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {hdim : Module.finrank ℝ E = 2}

/-- Smoothness on `M` gives smoothness in an atlas of charts `chR2`. -/
theorem atlasSmooth_of_contMDiff (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    A.Smooth f := fun i => by
  rw [hch]
  exact contDiffOn_comp_chR2_symm hdim (pt i) hf.contMDiffOn

/-- Smoothness in a covering atlas of charts `chR2` gives smoothness on `M`. -/
theorem contMDiff_of_atlasSmooth (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) (hcov : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source)
    {f : M → ℝ} (hf : A.Smooth f) : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
  contMDiff_of_contDiffOn_comp_chR2_symm hdim pt hcov fun i => by
    rw [← hch]
    exact hf i

end Transfer

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {hdim : Module.finrank ℝ E = 2}
  {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The elliptic operator of the geometric data, in an atlas of charts `chR2`. -/
noncomputable def ellOp (GD : GeomData hdim g₀ cov) (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) : EllOp A where
  a i := GD.a (pt i)
  b i := GD.b (pt i)
  a_smooth i j l := by rw [hch]; exact GD.a_smooth (pt i) j l
  b_smooth i j := by rw [hch]; exact GD.b_smooth (pt i) j
  a_symm i := GD.a_symm (pt i)
  a_pos i := by rw [hch]; exact GD.a_pos (pt i)

theorem loc_ellOp (GD : GeomData hdim g₀ cov) (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) (i : A.ι) (f : M → ℝ) (x : M) :
    (ellOp GD A pt hch).loc i f x =
      chartFormula (GD.a (pt i)) (GD.b (pt i)) (f ∘ (chR2 I hdim (pt i)).symm)
        (chR2 I hdim (pt i) x) := by
  simp only [EllOp.loc, chartFormula, hch]
  rfl

/-- The curvature function, glued from the chart curvature functions. -/
noncomputable def curvFn (GD : GeomData hdim g₀ cov) (A : Atlas M) (pt : A.ι → M) (x : M) : ℝ :=
  ∑ i, A.σ i x ^ 2 * GD.Kc (pt i) (chR2 I hdim (pt i) x)

theorem loc_ellOp_eq_frozenExpr (GD : GeomData hdim g₀ cov) (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) (i : A.ι) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : x ∈ (chR2 I hdim (pt i)).source)
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)))
    (h1 : g₀.inner x (X x) (X x) = 1) (h2 : g₀.inner x (Y x) (Y x) = 1)
    (h3 : g₀.inner x (X x) (Y x) = 0) :
    (ellOp GD A pt hch).loc i f x =
      frozenExpr g₀ cov f X Y x + GD.Kc (pt i) (chR2 I hdim (pt i) x) := by
  rw [loc_ellOp, GD.ident (pt i) x hx f hf X Y hX hY h1 h2 h3]
  ring

/-- The glued operator minus the glued curvature function is the frozen expression. -/
theorem ellOp_op_sub_curvFn (GD : GeomData hdim g₀ cov) (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x))) (x : M)
    (h1 : g₀.inner x (X x) (X x) = 1) (h2 : g₀.inner x (Y x) (Y x) = 1)
    (h3 : g₀.inner x (X x) (Y x) = 0) :
    (ellOp GD A pt hch).op f x - curvFn GD A pt x = frozenExpr g₀ cov f X Y x := by
  have key : ∀ i, A.σ i x ^ 2 * (ellOp GD A pt hch).loc i f x -
      A.σ i x ^ 2 * GD.Kc (pt i) (chR2 I hdim (pt i) x) =
        A.σ i x ^ 2 * frozenExpr g₀ cov f X Y x := by
    intro i
    by_cases hσ : A.σ i x = 0
    · simp [hσ]
    · have hxs : x ∈ (chR2 I hdim (pt i)).source := by
        rw [← hch]
        exact A.σ_supp i (subset_tsupport _ hσ)
      rw [loc_ellOp_eq_frozenExpr GD A pt hch i hf hxs X Y hX hY h1 h2 h3]
      ring
  simp only [EllOp.op, curvFn]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_mul,
    A.σ_sum, one_mul]

variable [T2Space M]

/-- The chart operators agree on overlaps. -/
theorem ellOp_compatible (GD : GeomData hdim g₀ cov) (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) (hcov : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source) :
    (ellOp GD A pt hch).Compatible := by
  intro f hf i i' x hx
  have hfM := contMDiff_of_atlasSmooth A pt hch hcov hf
  obtain ⟨X, Y, hX, hY, h1, h2, h3⟩ := exists_orthonormal_fields hdim g₀ x
  have hxi : x ∈ (chR2 I hdim (pt i)).source := by rw [← hch]; exact hx.1
  have hxi' : x ∈ (chR2 I hdim (pt i')).source := by rw [← hch]; exact hx.2
  have z1 := GD.ident (pt i) x hxi (fun _ => 0) contMDiff_const X Y hX hY h1 h2 h3
  have z2 := GD.ident (pt i') x hxi' (fun _ => 0) contMDiff_const X Y hX hY h1 h2 h3
  rw [chartFormula_const_zero] at z1 z2
  rw [loc_ellOp_eq_frozenExpr GD A pt hch i hfM hxi X Y hX hY h1 h2 h3,
    loc_ellOp_eq_frozenExpr GD A pt hch i' hfM hxi' X Y hX hY h1 h2 h3]
  linarith

omit [T2Space M] in
/-- The glued curvature function is smooth. -/
theorem contMDiff_curvFn (GD : GeomData hdim g₀ cov) (A : Atlas M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = chR2 I hdim (pt i)) (hcov : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (curvFn GD A pt) := by
  have hσ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (A.σ i) := fun i =>
    contMDiff_of_atlasSmooth A pt hch hcov fun j => A.σ_smooth j i
  refine ContMDiff.sum fun i _ => ?_
  apply contMDiff_of_tsupport
  intro x hx
  have hxs : x ∈ (chR2 I hdim (pt i)).source := by
    rw [← hch]
    exact A.σ_supp i (tsupport_sq_mul_subset _ _ hx)
  have hK : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => GD.Kc (pt i) (chR2 I hdim (pt i) y))
      (chR2 I hdim (pt i)).source := by
    apply contMDiffOn_of_contDiffOn_comp_chR2_symm hdim (pt i)
    refine (GD.K_smooth (pt i)).congr fun z hz => ?_
    simp only [Function.comp_apply, (chR2 I hdim (pt i)).right_inv hz]
  have hKx := hK.contMDiffAt ((chR2 I hdim (pt i)).open_source.mem_nhds hxs)
  exact ((hσ i x).pow 2).mul hKx

end Glue

end Assembly

open Assembly in

/-- The frozen statement from the analytic core `ACT` and the existence of the geometric data. -/
theorem main_of_act.{u1, u2, u3} (hACT : ACT.{u3})
    (hGD : ∀ {E : Type u1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [CompleteSpace E] {H : Type u2} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type u3} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M]
      [CompactSpace M] (hdim : Module.finrank ℝ E = 2)
      (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)),
      ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
        ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) →
      ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)),
      CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) →
      cov.torsion = 0 →
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (Bundle.RiemannianBundle.mk g₀) cov →
      Nonempty (GeomData hdim g₀ cov)) :
∀ {E : Type u1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type u2} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u3} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (k : ℝ) (phi : M → ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) phi → (fun (P : WithTop ℝ → (ℝ → M → ℝ) → Prop) => ∃ (tau : ℝ) (w : ℝ → M → ℝ), 0 < tau ∧ P (tau : WithTop ℝ) w ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ p.1 < tau}) (fun (T : WithTop ℝ) (w : ℝ → M → ℝ) => ContinuousOn (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ (∀ x : M, w 0 x = phi x) ∧ (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcovs htor hmet k φ hφ
  obtain ⟨GD⟩ := hGD hdim g₀ hg cov hcovs htor hmet
  obtain ⟨A, pt, hch, hcov⟩ := exists_chR2_atlas (I := I) (M := M) hdim
  obtain ⟨T, hT, w, hw0, hws, hwd⟩ := hACT A (ellOp GD A pt hch) (ellOp_compatible GD A pt hch hcov)
    (curvFn GD A pt) (atlasSmooth_of_contMDiff A pt hch (contMDiff_curvFn GD A pt hch hcov)) k φ
    (atlasSmooth_of_contMDiff A pt hch hφ)
  have hws' : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × R2 => w p.1 ((chR2 I hdim (pt i)).symm p.2))
      (Ico 0 T ×ˢ (chR2 I hdim (pt i)).target) := fun i => by
    rw [← hch]
    exact hws i
  have hsm := contMDiffOn_time_of_chR2 hdim pt hcov hws'
  have hwt : ∀ t, 0 ≤ t → t < T → ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) := by
    intro t ht0 htT
    refine contMDiff_of_contDiffOn_comp_chR2_symm hdim pt hcov fun i => ?_
    exact (hws' i).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨⟨ht0, htT⟩, hz⟩
  refine ⟨T, w, hT, ⟨?_, ?_, hw0, ?_⟩, hsm⟩
  · exact hsm.continuousOn.mono fun p hp => ⟨hp.1, WithTop.coe_lt_coe.mp hp.2⟩
  · exact hsm.mono fun p hp => ⟨hp.1.le, WithTop.coe_lt_coe.mp hp.2⟩
  · intro t ht0 htT X Y hX hY x h1 h2 h3
    have htT' : t < T := WithTop.coe_lt_coe.mp htT
    have hd := hwd t ⟨ht0, htT'⟩ x
    rw [ellOp_op_sub_curvFn GD A pt hch (hwt t ht0.le htT') X Y hX hY x h1 h2 h3] at hd
    exact hd

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
