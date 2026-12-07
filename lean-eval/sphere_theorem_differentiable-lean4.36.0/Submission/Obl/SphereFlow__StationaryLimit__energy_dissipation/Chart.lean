import Mathlib
import ChallengeDeps
import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Planar

/-!
# Chart computations for `energy_dissipation`

For a point `x₀`, `φ = extChartAt I x₀` and `e` the tangent-bundle trivialization at `x₀`:

* `cfield I x₀ p`: the coordinate vector field with constant coordinates `p` (`e.symmL`).
* `Gc I x₀`: the metric in the coordinates of `φ`, as a function on the model space.
* `mvfderiv_chart`: the chain rule `da_y(v) = D(a ∘ φ⁻¹)(φ y)(e v)`.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

open Submission.Obl.SphereFlow__connection_regularity (metricInCoordinates metricInCoordinates_apply
  contMDiffAt_metricInCoordinates contMDiffAt_symmL_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Coord

variable (I) in
/-- The coordinate vector field of the chart at `x₀` with constant coordinates `p`. -/
noncomputable def cfield (x₀ : M) (p : E) : Π y : M, TangentSpace I y :=
  fun y => (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ y p

omit [FiniteDimensional ℝ E] in
lemma mem_triv_baseSet {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) :
    y ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  exact hy

omit [FiniteDimensional ℝ E] in
lemma cfield_contMDiffAt {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (p : E) :
    ContMDiffAt I I.tangent ∞ (T% (cfield I x₀ p)) y :=
  contMDiffAt_symmL_apply _ (mem_triv_baseSet hy) p

omit [FiniteDimensional ℝ E] in
lemma clm_cfield {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (p : E) :
    (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y (cfield I x₀ p y) = p :=
  Trivialization.continuousLinearMapAt_symmL _ (mem_triv_baseSet hy) p

omit [FiniteDimensional ℝ E] in
lemma cfield_clm {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (v : TangentSpace I y) :
    cfield I x₀ ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y v) y = v :=
  Trivialization.symmL_continuousLinearMapAt _ (mem_triv_baseSet hy) v

omit [FiniteDimensional ℝ E] in
lemma mfderiv_chart_eq {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y = (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y := by
  have hy' : y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I]
  exact (TangentBundle.continuousLinearMapAt_trivializationAt hy').symm

omit [FiniteDimensional ℝ E] in
/-- The chain rule in the chart at `x₀`, with the trivialization. -/
lemma mvfderiv_chart {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) {f : M → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
    (v : TangentSpace I y) :
    mvfderiv I f y v = fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
      ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y v) := by
  rw [Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.mvfderiv_eq_fderiv_chart x₀
    hy hf v, mfderiv_chart_eq hy]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Derivative of a function along a coordinate field. -/
lemma mvfderiv_cfield {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) {f : M → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)) (p : E) :
    mvfderiv I f y (cfield I x₀ p y) = fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) p := by
  rw [mvfderiv_chart hy hf, clm_cfield hy]

end Coord

section Metric

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (I) in
/-- The metric in the coordinates of the chart at `x₀`. -/
noncomputable def Gc (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  metricInCoordinates (trivializationAt E (TangentSpace I : M → Type _) x₀) ((extChartAt I x₀).symm z)

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma Gc_apply (x₀ : M) (z : E) (p q : E) :
    Gc I x₀ z p q = inner ℝ (cfield I x₀ p ((extChartAt I x₀).symm z))
      (cfield I x₀ q ((extChartAt I x₀).symm z)) :=
  metricInCoordinates_apply _ _ p q

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma Gc_chart_apply {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (p q : E) :
    Gc I x₀ (extChartAt I x₀ y) p q = inner ℝ (cfield I x₀ p y) (cfield I x₀ q y) := by
  rw [Gc_apply, (extChartAt I x₀).left_inv hy]

lemma Gc_contDiffOn (x₀ : M) : ContDiffOn ℝ ∞ (Gc I x₀) (extChartAt I x₀).target := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (Gc I x₀)
      (extChartAt I x₀).target := by
    intro z hz
    have hy : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
    have h2 := contMDiffAt_metricInCoordinates (trivializationAt E (TangentSpace I : M → Type _) x₀) (mem_triv_baseSet hy)
    exact h2.comp_contMDiffWithinAt z (contMDiffOn_extChartAt_symm x₀ z hz)
  exact h1.contDiffOn

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma Gc_posSymm {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    PosSymm (Gc I x₀ z) := by
  have hy : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  refine ⟨fun u v => by rw [Gc_apply, Gc_apply, real_inner_comm], fun v hv => ?_⟩
  rw [Gc_apply]
  apply real_inner_self_pos.mpr
  intro h0
  apply hv
  have := clm_cfield hy v
  rw [h0] at this
  rw [← this]
  exact map_zero _

end Metric

section Bracket

/-- The constant vector field `p` on the model space. -/
def cstField (p : E) : Π z : E, TangentSpace 𝓘(ℝ, E) z := fun _ => p

omit [FiniteDimensional ℝ E] in
lemma cfield_eq_mpullback {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (p : E) :
    cfield I x₀ p y = VectorField.mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (cstField p) y := by
  rw [VectorField.mpullback_apply, eq_comm,
    (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq, mfderiv_chart_eq hy]
  exact (clm_cfield hy p).symm

/-- The Lie bracket of two coordinate vector fields vanishes. -/
lemma mlieBracket_cfield [CompleteSpace E] {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (p q : E) : VectorField.mlieBracket I (cfield I x₀ p) (cfield I x₀ q) y = 0 := by
  have hev : ∀ r : E, cfield I x₀ r =ᶠ[𝓝 y]
      VectorField.mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (cstField r) := by
    intro r
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with y' hy'
    exact cfield_eq_mpullback hy' r
  rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (hev p) (hev q)]
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField] <;> infer_instance
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) E := by
    rw [minSmoothness_of_isRCLikeNormedField] <;> infer_instance
  have hc : ∀ r : E, MDiffAt (T% (cstField r)) (extChartAt I x₀ y) := fun r =>
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1) (V := cstField r)).mpr
      contDiffAt_const).mdifferentiableAt one_ne_zero
  rw [← VectorField.mpullback_mlieBracket (hc p) (hc q) (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I]))
    (by rw [minSmoothness_of_isRCLikeNormedField] <;> exact le_top)]
  have h0 : VectorField.mlieBracket 𝓘(ℝ, E) (cstField p) (cstField q) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    funext z
    have h1 : ∀ r : E, fderivWithin ℝ (cstField r) univ z = 0 := fun r =>
      fderivWithin_const_apply r
    simp only [VectorField.lieBracketWithin, h1]
    exact sub_self _
  rw [h0, VectorField.mpullback_apply]
  exact map_zero _

end Bracket

section Koszul

variable [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] [CompleteSpace E]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [CompleteSpace E] in
/-- The derivative along a coordinate field of the pairing of two coordinate fields. -/
lemma mvfderiv_inner_cfield {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (p q r : E) :
    mvfderiv I (fun y' => inner ℝ (cfield I x₀ p y') (cfield I x₀ q y')) y (cfield I x₀ r y) =
      fderiv ℝ (Gc I x₀) (extChartAt I x₀ y) r p q := by
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy
  have hfun : (fun y' => inner ℝ (cfield I x₀ p y') (cfield I x₀ q y')) ∘ (extChartAt I x₀).symm =
      fun z => Gc I x₀ z p q := by
    funext z; simp only [Function.comp, Gc_apply]
  have hGd : DifferentiableAt ℝ (Gc I x₀) (extChartAt I x₀ y) :=
    ((Gc_contDiffOn x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt
      (by simp)
  have hd : DifferentiableAt ℝ (fun z => Gc I x₀ z p q) (extChartAt I x₀ y) :=
    (hGd.clm_apply (differentiableAt_const p)).clm_apply (differentiableAt_const q)
  rw [mvfderiv_cfield hy (by rw [hfun]; exact hd), hfun]
  rw [fderiv_clm_apply (hGd.clm_apply (differentiableAt_const p)) (differentiableAt_const q),
    fderiv_clm_apply hGd (differentiableAt_const p)]
  simp

/-- Koszul's formula for coordinate fields: the Christoffel symbols in the chart. -/
lemma koszul_cfield (hLC : cov.IsLeviCivitaConnection) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (u v w : E) :
    inner ℝ (cov (cfield I x₀ v) y (cfield I x₀ u y)) (cfield I x₀ w y) =
      (fderiv ℝ (Gc I x₀) (extChartAt I x₀ y) u v w
        + fderiv ℝ (Gc I x₀) (extChartAt I x₀ y) v w u
        - fderiv ℝ (Gc I x₀) (extChartAt I x₀ y) w u v) / 2 := by
  have hX := (cfield_contMDiffAt (I := I) hy u).mdifferentiableAt (by simp)
  have hY := (cfield_contMDiffAt (I := I) hy v).mdifferentiableAt (by simp)
  have hZ := (cfield_contMDiffAt (I := I) hy w).mdifferentiableAt (by simp)
  have hK := hLC.apply_eq I hX hY hZ
  simp only at hK
  rw [hK, mlieBracket_cfield hy, mlieBracket_cfield hy, mlieBracket_cfield hy,
    mvfderiv_inner_cfield hy, mvfderiv_inner_cfield hy, mvfderiv_inner_cfield hy]
  simp

end Koszul

section Hessian

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma mvfderiv_congr {f g : M → ℝ} {y : M} (h : f =ᶠ[𝓝 y] g) (v : TangentSpace I y) :
    mvfderiv I f y v = mvfderiv I g y v := by
  simp only [mvfderiv]
  rw [h.mfderiv_eq, h.eq_of_nhds]
  rfl

variable [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] [CompleteSpace E]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [CompleteSpace E] in
lemma Gc_differentiableAt {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    DifferentiableAt ℝ (Gc I x₀) z :=
  ((Gc_contDiffOn x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt
    (by simp)

omit [CompleteSpace E] in
lemma fderiv_Gc_apply {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) (r u v : E) :
    fderiv ℝ (fun z' => Gc I x₀ z' u v) z r = fderiv ℝ (Gc I x₀) z r u v := by
  have hGd := Gc_differentiableAt (I := I) hz
  rw [fderiv_clm_apply (hGd.clm_apply (differentiableAt_const u)) (differentiableAt_const v),
    fderiv_clm_apply hGd (differentiableAt_const u)]
  simp

omit [CompleteSpace E] in
/-- Symmetry of the derivative of the metric coefficients. -/
lemma fderiv_Gc_symm {x₀ : M} {z : E} (hz : z ∈ (extChartAt I x₀).target) (r u v : E) :
    fderiv ℝ (Gc I x₀) z r u v = fderiv ℝ (Gc I x₀) z r v u := by
  have h1 : (fun z' => Gc I x₀ z' u v) =ᶠ[𝓝 z] (fun z' => Gc I x₀ z' v u) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with z' hz'
    exact (Gc_posSymm hz').1 u v
  rw [← fderiv_Gc_apply hz, ← fderiv_Gc_apply hz, h1.fderiv_eq]

/-- The Hessian along a field which is a coordinate field near `y`, read in the chart. -/
lemma hess_chart (hLC : cov.IsLeviCivitaConnection) (b : Module.Basis (Fin 2) ℝ E)
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) {p : E}
    {X : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) y) (hXe : X =ᶠ[𝓝 y] cfield I x₀ p)
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    mvfderiv I (fun y' => mvfderiv I a y' (X y')) y (X y) - mvfderiv I a y (cov X y (X y)) =
      hterm (Gc I x₀) (a ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
        (sharp b (Gc I x₀ (extChartAt I x₀ y))
          (fderiv ℝ (a ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))) p := by
  set φ := extChartAt I x₀ with hφ
  set z := φ y with hz_def
  set A := a ∘ φ.symm with hA_def
  have hz : z ∈ φ.target := φ.map_source hy
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hAs : ContDiffOn ℝ ∞ A φ.target :=
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
      x₀ ha
  have hAd : ∀ z' ∈ φ.target, DifferentiableAt ℝ A z' := fun z' hz' =>
    (hAs.contDiffAt (hT.mem_nhds hz')).differentiableAt (by simp)
  have hXy : X y = cfield I x₀ p y := hXe.eq_of_nhds
  -- the function `y' ↦ da_{y'}(X y')` near `y`
  have hev : (fun y' => mvfderiv I a y' (X y')) =ᶠ[𝓝 y] (fun y' => fderiv ℝ A (φ y') p) := by
    filter_upwards [hXe, (isOpen_extChartAt_source x₀).mem_nhds hy] with y' h1 h2
    rw [h1, mvfderiv_cfield h2 (hAd _ (φ.map_source h2))]
  have hDA : ContDiffOn ℝ ∞ (fun z' => fderiv ℝ A z' p) φ.target :=
    (hAs.fderiv_of_isOpen hT (by simp)).clm_apply contDiffOn_const
  have hcomp : (fun y' => fderiv ℝ A (φ y') p) ∘ φ.symm =ᶠ[𝓝 z] (fun z' => fderiv ℝ A z' p) := by
    filter_upwards [hT.mem_nhds hz] with z' hz'
    simp only [Function.comp, φ.right_inv hz']
  have hDAd : DifferentiableAt ℝ (fun z' => fderiv ℝ A z' p) z :=
    (hDA.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ A) z :=
    ((hAs.fderiv_of_isOpen hT (m := 1) (by simp)).contDiffAt (hT.mem_nhds hz)).differentiableAt
      (by simp)
  have h1 : mvfderiv I (fun y' => mvfderiv I a y' (X y')) y (X y) =
      fderiv ℝ (fderiv ℝ A) z p p := by
    rw [mvfderiv_congr hev, hXy,
      mvfderiv_cfield hy (hcomp.differentiableAt_iff.mpr hDAd), hcomp.fderiv_eq,
      fderiv_clm_apply hD2 (differentiableAt_const p)]
    simp
  -- the Christoffel term
  have hcfd : MDiffAt (T% (cfield I x₀ p)) y :=
    (cfield_contMDiffAt (I := I) hy p).mdifferentiableAt (by simp)
  have hcov : cov X y = cov (cfield I x₀ p) y :=
    (cov.isCovariantDerivativeOn (s := univ)).congr_of_eventuallyEq hX hcfd univ_mem hXe
  set c : E := (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y
    (cov (cfield I x₀ p) y (cfield I x₀ p y)) with hc
  set Y : E := sharp b (Gc I x₀ z) (fderiv ℝ A z) with hY
  have h2 : mvfderiv I a y (cov X y (X y)) = fderiv ℝ A z c := by
    rw [hcov, hXy, mvfderiv_chart hy (hAd z hz)]
  have hGs := Gc_posSymm (I := I) hz
  have h3 : fderiv ℝ A z c = (fderiv ℝ (Gc I x₀) z p p Y
      + fderiv ℝ (Gc I x₀) z p Y p - fderiv ℝ (Gc I x₀) z Y p p) / 2 := by
    rw [← sharp_apply b (Gc I x₀ z) hGs (fderiv ℝ A z) c, ← hY, hGs.1 Y c, Gc_chart_apply hy,
      cfield_clm hy, koszul_cfield hLC hy p p Y]
  rw [h1, h2, h3, fderiv_Gc_symm hz p Y p, hterm]
  ring

end Hessian

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
