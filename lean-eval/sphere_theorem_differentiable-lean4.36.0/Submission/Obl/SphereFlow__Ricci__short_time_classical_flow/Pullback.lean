import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Gauge
import Submission.Obl.SphereFlow__metric_regularity

/-!
Metric pullback by maps with invertible differential.  No global inverse is
needed for the metric construction or its smoothness.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

noncomputable local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (IsNormableSpace ℝ E)

lemma diffeomorph_mfderiv_leftInverse (φ : M ≃ₘ⟮I, I⟯ M) (x : M) :
    (mfderiv I I φ.symm (φ x)).comp (mfderiv I I φ x) =
      ContinuousLinearMap.id ℝ E := by
  have h := mfderiv_comp x (φ.symm.mdifferentiable (by simp) (φ x))
    (φ.mdifferentiable (by simp) x)
  rw [show φ.symm ∘ φ = id by ext y; exact φ.symm_apply_apply y, mfderiv_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
lemma diffeomorph_mfderiv_rightInverse (φ : M ≃ₘ⟮I, I⟯ M) (x : M) :
    (mfderiv I I φ x).comp (mfderiv I I φ.symm (φ x)) =
      ContinuousLinearMap.id ℝ E := by
  have h := diffeomorph_mfderiv_leftInverse φ.symm (φ x)
  let dφ : M → E →L[ℝ] E := fun y => mfderiv I I φ y
  change (dφ (φ.symm (φ x))).comp (mfderiv I I φ.symm (φ x)) = _ at h
  rw [φ.symm_apply_apply x] at h
  exact h

/-- The tangent isomorphism of a diffeomorphism. -/
noncomputable def diffeomorphTangentEquiv (φ : M ≃ₘ⟮I, I⟯ M) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (φ x) :=
  ContinuousLinearEquiv.equivOfInverse' (mfderiv I I φ x)
    (mfderiv I I φ.symm (φ x)) (diffeomorph_mfderiv_rightInverse φ x)
    (diffeomorph_mfderiv_leftInverse φ x)

@[simp] lemma diffeomorphTangentEquiv_apply (φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v : TangentSpace I x) :
    diffeomorphTangentEquiv φ x v = mfderiv I I φ x v := rfl

@[simp] lemma diffeomorphTangentEquiv_symm_apply (φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v : TangentSpace I (φ x)) :
    (diffeomorphTangentEquiv φ x).symm v = mfderiv I I φ.symm (φ x) v := rfl

lemma diffeomorph_mfderiv_isInvertible (φ : M ≃ₘ⟮I, I⟯ M) (x : M) :
    (mfderiv I I φ x).IsInvertible :=
  ⟨diffeomorphTangentEquiv φ x, rfl⟩

@[simp] lemma diffeomorph_mfderiv_inverse (φ : M ≃ₘ⟮I, I⟯ M) (x : M) :
    (mfderiv I I φ x).inverse = mfderiv I I φ.symm (φ x) :=
  ContinuousLinearMap.inverse_eq (diffeomorph_mfderiv_rightInverse φ x)
    (diffeomorph_mfderiv_leftInverse φ x)

/-- Pullback of a metric by a map with everywhere invertible derivative. -/
noncomputable def pullbackMetric (f : M → M)
    (hf : ∀ x, (mfderiv I I f x).IsInvertible)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) :
    RiemannianMetric (TangentSpace I : M → Type _) where
  inner x := (g.inner (f x)).bilinearComp (mfderiv I I f x) (mfderiv I I f x)
  symm x v w := g.symm (f x) _ _
  pos x v hv := g.pos (f x) _ (fun h => hv ((hf x).injective (by simpa using h)))
  continuousAt x := by
    exact (((g.inner (f x)).continuous.comp (mfderiv I I f x).continuous).clm_apply
      (mfderiv I I f x).continuous).continuousAt
  isVonNBounded x := by
    apply Bornology.IsVonNBounded.subset ?_
      ((g.isVonNBounded (f x)).image (mfderiv I I f x).inverse)
    intro v hv
    exact ⟨mfderiv I I f x v, hv, (hf x).inverse_apply_self v⟩

@[simp] lemma pullbackMetric_inner (f : M → M)
    (hf : ∀ x, (mfderiv I I f x).IsInvertible)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (v w : TangentSpace I x) :
    (pullbackMetric f hf g).inner x v w =
      g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w) := rfl

@[simp] lemma pullbackMetric_id
    (g : RiemannianMetric (TangentSpace I : M → Type _)) :
    pullbackMetric (id : M → M)
      (fun x => by rw [mfderiv_id]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩) g = g := by
  have h : (pullbackMetric (id : M → M)
      (fun x => by rw [mfderiv_id]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩) g).inner = g.inner := by
    funext x
    ext v w
    simp
  generalize pullbackMetric (id : M → M) _ g = g' at h ⊢
  cases g
  cases g'
  cases h
  rfl

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [I.Boundaryless] [CompactSpace M]

lemma SmoothMetric.pullbackMetric
    {g : RiemannianMetric (TangentSpace I : M → Type _)} (hg : SmoothMetric g)
    (f : M → M) (hf : ContMDiff I I ∞ f)
    (hfinv : ∀ x, (mfderiv I I f x).IsInvertible) :
    SmoothMetric (pullbackMetric f hfinv g) := by
  apply Submission.SphereFlow.metric_regularity
  intro X Y hX hY x
  have hdf : ContMDiff I.tangent I.tangent ∞ (tangentMap I I f) :=
    hf.contMDiff_tangentMap (by simp)
  have hdX : ContMDiff I I.tangent ∞
      (fun y => TotalSpace.mk' E (f y) (mfderiv I I f y (X y))) := hdf.comp hX
  have hdY : ContMDiff I I.tangent ∞
      (fun y => TotalSpace.mk' E (f y) (mfderiv I I f y (Y y))) := hdf.comp hY
  have h := (hg.comp hf).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hdX hdY
  exact (contMDiffAt_totalSpace.mp (h x)).2

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
