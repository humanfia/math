import Submission.Obl.SphereFlow__connection_regularity.Koszul

/-!
Recover smooth tangent and hom-bundle sections from their pairings. In a local
trivialization the metric is an invertible continuous linear map to the dual;
smooth inversion recovers the vector coefficients from the scalar pairings.
-/

open Bundle Set Function ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connection_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma contMDiffAt_symmL_apply
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) (v : E) :
    ContMDiffAt I I.tangent ∞ (T% (fun y ↦ e.symmL ℝ y v)) x := by
  apply (e.contMDiffAt_symmL (IB := I) (n := ∞) hx).clm_bundle_apply
  rw [contMDiffAt_section]
  exact contMDiffAt_const

/-- The metric, with both arguments expressed in a fixed bundle trivialization. -/
noncomputable def metricInCoordinates
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ] (y : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ (E := TangentSpace I y)).bilinearComp (e.symmL ℝ y) (e.symmL ℝ y)

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma metricInCoordinates_apply
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ] (y : M) (v w : E) :
    metricInCoordinates e y v w = inner ℝ (e.symmL ℝ y v) (e.symmL ℝ y w) := rfl

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma metricInCoordinates_isInvertible
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ] {y : M} (hy : y ∈ e.baseSet) :
    (metricInCoordinates e y).IsInvertible := by
  let a := e.continuousLinearEquivAt ℝ y hy
  let b : TangentSpace I y ≃L[ℝ] (TangentSpace I y →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (TangentSpace I y)).toContinuousLinearEquiv
  refine ⟨a.symm.trans (b.trans (a.arrowCongr (1 : ℝ ≃L[ℝ] ℝ))), ?_⟩
  ext v w
  simp [metricInCoordinates_apply, a, b, e.symm_continuousLinearEquivAt_eq]
  rfl

omit [CompleteSpace E] in
lemma contMDiffAt_metricInCoordinates
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (metricInCoordinates e) x := by
  apply contMDiffAt_clm_of_apply
  intro v
  apply contMDiffAt_clm_of_apply
  intro w
  exact contMDiffAt_inner_vectorField (contMDiffAt_symmL_apply e hx v)
    (contMDiffAt_symmL_apply e hx w)

/-- A vector field is smooth at a point if all its pairings with locally smooth fields are. -/
lemma contMDiffAt_vectorField_of_inner {V : Π y : M, TangentSpace I y} {x : M}
    (h : ∀ Z : Π y : M, TangentSpace I y,
      ContMDiffAt I I.tangent ∞ (T% Z) x →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ inner ℝ (V y) (Z y)) x) :
    ContMDiffAt I I.tangent ∞ (T% V) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let A : M → E →L[ℝ] ℝ := fun y ↦
    (innerSL ℝ (E := TangentSpace I y) (V y)).comp (e.symmL ℝ y)
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ A x := by
    apply contMDiffAt_clm_of_apply
    intro v
    exact h (fun y ↦ e.symmL ℝ y v) (contMDiffAt_symmL_apply e hx v)
  have hG := contMDiffAt_metricInCoordinates e hx
  have hGinv := (metricInCoordinates_isInvertible e hx).contDiffAt_map_inverse.comp_contMDiffAt hG
  apply (e.contMDiffAt_section_iff hx).mpr
  apply (hGinv.clm_apply hA).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  have key : metricInCoordinates e y (e.continuousLinearMapAt ℝ y (V y)) = A y := by
    ext w
    simp only [metricInCoordinates_apply, e.symmL_continuousLinearMapAt hy,
      A, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy, ← key]
  exact ((metricInCoordinates_isInvertible e hy).inverse_apply_self _).symm

omit [CompleteSpace E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma contMDiffAt_hom_of_apply
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {x : M}
    (h : ∀ X : Π y : M, TangentSpace I y,
      ContMDiffAt I I.tangent ∞ (T% X) x →
      ContMDiffAt I I.tangent ∞ (T% (fun y ↦ A y (X y))) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)) x := by
  apply contMDiffAt_hom_bundle _ |>.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro v
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hs := h (fun y ↦ e.symmL ℝ y v) (contMDiffAt_symmL_apply e hx v)
  have hc := (e.contMDiffAt_section_iff hx).mp hs
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy _

/-- Every Levi-Civita connection of a smooth metric is smooth on smooth sections. -/
lemma contMDiffCovariantDerivative_of_leviCivita
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsLeviCivitaConnection) :
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := by
  refine ⟨⟨?_⟩⟩
  intro Y hY
  rw [contMDiffOn_univ] at hY ⊢
  have hY' : ContMDiff I I.tangent ∞ (T% Y) := by simpa using hY
  intro x
  apply contMDiffAt_hom_of_apply
  intro X hX
  apply contMDiffAt_vectorField_of_inner
  intro Z hZ
  exact contMDiffAt_inner_cov hcov hX (hY' x) hZ

end Submission.Obl.SphereFlow__connection_regularity
