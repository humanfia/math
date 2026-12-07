import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Naturality

/-! Smoothness of metric pullback through a one-sided time interval. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__quarter_pinched_pic2

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F]

lemma contMDiffWithinAt_clm_iff {n : ℕ∞ω} {f : M → F →L[ℝ] G} {s : Set M} {x : M} :
    ContMDiffWithinAt I 𝓘(ℝ, F →L[ℝ] G) n f s x ↔
      ∀ v, ContMDiffWithinAt I 𝓘(ℝ, G) n (fun y => f y v) s x := by
  simp only [contMDiffWithinAt_iff, continuousWithinAt_clm_apply,
    contDiffWithinAt_clm_apply, forall_and, extChartAt_model_space_eq_id,
    Function.comp_def, PartialEquiv.refl_coe, id]

end Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Joint metric regularity can be tested against fixed smooth spatial fields. -/
lemma jointlySmooth_of_pair_fields
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (D : Set ℝ)
    (hg : ∀ X Y : Fields I M, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (D ×ˢ univ)) :
    JointlySmooth g D := by
  intro p hp
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  simp only [hom_trivializationAt_apply]
  apply contMDiffWithinAt_clm_iff.mpr
  intro v
  apply contMDiffWithinAt_clm_iff.mpr
  intro w
  obtain ⟨X, hX, hXe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) p.2 v
  obtain ⟨Y, hY, hYe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) p.2 w
  have heq : (fun q : ℝ × M =>
      ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ⟨q.2, (g q.1).inner q.2⟩).2) v w) =ᶠ[𝓝 p]
      (fun q : ℝ × M => (g q.1).inner q.2 (X q.2) (Y q.2)) := by
    filter_upwards [continuous_snd.continuousAt hXe,
      continuous_snd.continuousAt hYe,
      continuous_snd.continuousAt
        ((trivializationAt E (TangentSpace I) p.2).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) p.2))] with q hXq hYq hq
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hq hq (by simp)]
    change X q.2 = _ at hXq
    change Y q.2 = _ at hYq
    rw [hXq, hYq]
    simp
  exact (hg ⟨X, hX⟩ ⟨Y, hY⟩ p hp).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds

/-- Insert a spatial vector and zero time component into the tangent bundle of spacetime. -/
lemma contMDiff_spatial_tangent_lift (X : Fields I M) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun p : ℝ × M => TotalSpace.mk' (ℝ × E)
        (E := TangentSpace (𝓘(ℝ, ℝ).prod I)) p ((0 : ℝ), X p.2)) := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × M => TotalSpace.mk' ℝ
        (E := TangentSpace 𝓘(ℝ, ℝ)) p.1 (0 : ℝ)) :=
    (Bundle.contMDiff_zeroSection (IB := 𝓘(ℝ, ℝ)) (F := ℝ) ℝ
      (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp contMDiff_fst
  exact contMDiff_equivTangentBundleProd_symm.comp
    (h0.prodMk (X.contMDiff.comp contMDiff_snd))

lemma spatial_mfderivWithin (F : ℝ → M → M) {D : Set ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    {t : ℝ} (ht : t ∈ D) (x : M) (v : TangentSpace I x) :
    mfderiv I I (F t) x v =
      mfderivWithin (𝓘(ℝ, ℝ).prod I) I (Function.uncurry F) (D ×ˢ univ) (t, x) (0, v) := by
  have h := mfderivWithin_comp (I := I) (I' := 𝓘(ℝ, ℝ).prod I) (I'' := I) x
    ((hF (t, x) ⟨ht, mem_univ x⟩).mdifferentiableWithinAt (by simp))
    ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt)
    (s := univ) (f := fun y : M => (t, y)) (fun y _ => ⟨ht, mem_univ y⟩)
    (uniqueMDiffWithinAt_univ I)
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_prod_right] at h
  exact congrArg (fun L : E →L[ℝ] E => L v) h

lemma jointlySmooth_spatial_derivative (F : ℝ → M → M) {D : Set ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    (X : Fields I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => TotalSpace.mk' E (F p.1 p.2) (mfderiv I I (F p.1) p.2 (X p.2)))
      (D ×ˢ univ) := by
  have h := (hF.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (hD.uniqueMDiffOn.prod uniqueMDiffOn_univ)).comp
      (contMDiff_spatial_tangent_lift X).contMDiffOn (fun p hp => hp)
  apply h.congr
  intro p hp
  change TotalSpace.mk' E _ (mfderiv I I (F p.1) p.2 (X p.2)) = _
  rw [spatial_mfderivWithin F hF hp.1]
  rfl

lemma JointlySmooth.pullback
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {D : Set ℝ}
    (hg : JointlySmooth g D) (hD : UniqueDiffOn ℝ D)
    (F : ℝ → M → M)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    (hi : ∀ t x, (mfderiv I I (F t) x).IsInvertible) :
    JointlySmooth (fun t => pullbackMetric (F t) (hi t) (g t)) D := by
  apply jointlySmooth_of_pair_fields
  intro X Y p hp
  have hgF := hg.comp (contMDiffOn_fst.prodMk hF) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h := hgF.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (jointlySmooth_spatial_derivative F hD hF X) (jointlySmooth_spatial_derivative F hD hF Y)
  exact (contMDiffWithinAt_totalSpace.mp (h p hp)).2

/-- The metric need agree with the pullback only on the time domain. This permits
an arbitrary positive metric extension outside that domain. -/
lemma JointlySmooth.pullback_of_inner
    {g g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {D : Set ℝ}
    (hg : JointlySmooth g D) (hD : UniqueDiffOn ℝ D)
    (F : ℝ → M → M)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (D ×ˢ univ))
    (heq : ∀ t ∈ D, ∀ x (v w : TangentSpace I x), (g' t).inner x v w =
      (g t).inner (F t x) (mfderiv I I (F t) x v) (mfderiv I I (F t) x w)) :
    JointlySmooth g' D := by
  apply jointlySmooth_of_pair_fields
  intro X Y
  have hgF := hg.comp (contMDiffOn_fst.prodMk hF) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h := hgF.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (jointlySmooth_spatial_derivative F hD hF X) (jointlySmooth_spatial_derivative F hD hF Y)
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner (F p.1 p.2)
        (mfderiv I I (F p.1) p.2 (X p.2)) (mfderiv I I (F p.1) p.2 (Y p.2)))
      (D ×ˢ univ) := fun p hp => (contMDiffWithinAt_totalSpace.mp (h p hp)).2
  exact hp.congr (fun p hp => heq p.1 hp.1 p.2 (X p.2) (Y p.2))

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
