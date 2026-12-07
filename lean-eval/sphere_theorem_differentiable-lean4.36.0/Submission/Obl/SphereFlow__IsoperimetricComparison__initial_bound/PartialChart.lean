import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.DiskChart

open Set Filter VectorField Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def partialChartField (φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞) (a : V) :
    (x : M) → TangentSpace I x :=
  mpullback I 𝓘(ℝ, V) φ.symm (fun _ => a)

lemma contMDiff_const_vectorField (a : V) :
    ContMDiff 𝓘(ℝ, V) (ModelWithCorners.tangent 𝓘(ℝ, V)) ∞
      (fun p : V => TotalSpace.mk' V (E := TangentSpace 𝓘(ℝ, V)) p a) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

theorem contMDiffOn_partialChartField
    (φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞) (a : V) :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (partialChartField φ a x))
      φ.target := by
  intro x hx
  have hl := φ.symm.isLocalDiffeomorphAt _ _ _ hx
  exact ((contMDiff_const_vectorField a _).mpullback_vectorField_preimage
    hl.contMDiffAt (hl.isInvertible_mfderiv (by simp)) (by simp)).contMDiffWithinAt

lemma partialChart_mfderiv_inverse (φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞)
    {p : V} (hp : p ∈ φ.source) :
    (mfderiv I 𝓘(ℝ, V) φ.symm (φ p)).comp (mfderiv 𝓘(ℝ, V) I φ p) =
      ContinuousLinearMap.id ℝ V := by
  have he : (φ.symm ∘ φ : V → V) =ᶠ[𝓝 p] id := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    exact φ.left_inv hq
  have hd₁ := (φ.isLocalDiffeomorphAt _ _ _ hp).mdifferentiableAt (by simp)
  have hd₂ := (φ.symm.isLocalDiffeomorphAt _ _ _ (φ.map_source hp)).mdifferentiableAt (by simp)
  rw [← mfderiv_comp p hd₂ hd₁, he.mfderiv_eq]
  exact mfderiv_id

lemma partialChartField_apply (φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞)
    {p : V} (hp : p ∈ φ.source) (a : V) :
    partialChartField φ a (φ p) = mfderiv 𝓘(ℝ, V) I φ p a := by
  have hi := (φ.symm.isLocalDiffeomorphAt _ _ _ (φ.map_source hp)).isInvertible_mfderiv (by simp)
  change (mfderiv I 𝓘(ℝ, V) φ.symm (φ p)).inverse a = mfderiv 𝓘(ℝ, V) I φ p a
  apply hi.inverse_apply_eq.mpr
  exact (DFunLike.congr_fun (partialChart_mfderiv_inverse φ hp) a).symm

set_option backward.isDefEq.respectTransparency false in
theorem partialChartField_commute (φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞)
    (a b : V) {x : M} (hx : x ∈ φ.target) :
    mlieBracket I (partialChartField φ a) (partialChartField φ b) x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have hc (v : V) := (contMDiff_const_vectorField v (φ.symm x)).mdifferentiableAt (by simp)
  have hl := φ.symm.isLocalDiffeomorphAt _ _ _ hx
  have h := mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, V)) (hc a) (hc b)
    hl.contMDiffAt (by simp)
  have hzero : mlieBracket 𝓘(ℝ, V) (fun _ : V => a) (fun _ : V => b) = 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    ext p
    simp [lieBracketWithin]
  rw [hzero, mpullback_zero] at h
  exact h.symm

theorem fderiv_comp_partialChart (φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞)
    {f : M → ℝ} {p : V} (hp : p ∈ φ.source)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (φ p)) (a : V) :
    fderiv ℝ (f ∘ φ) p a = mvfderiv I f (φ p) (partialChartField φ a (φ p)) := by
  rw [partialChartField_apply φ hp]
  have hφ := (φ.isLocalDiffeomorphAt _ _ _ hp).mdifferentiableAt (by simp)
  have h := DFunLike.congr_fun (mvfderiv_comp p hf hφ) a
  rw [mvfderiv_eq_fderiv] at h
  exact h

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
