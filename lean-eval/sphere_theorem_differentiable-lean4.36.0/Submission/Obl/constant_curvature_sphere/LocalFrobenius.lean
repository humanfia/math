import Submission.Obl.constant_curvature_sphere.LinearFrobenius

open Set Filter ContinuousLinearMap
open scoped ContDiff Manifold Topology

namespace Submission.Obl.constant_curvature_sphere

section Extension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A locally smooth function on a finite-dimensional space has a smooth extension of its germ. -/
theorem exists_contDiff_eventuallyEq {f : E → F} {U : Set E} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E)) (hU.mem_nhds hx)).mem_iff.mp
      (hU.mem_nhds hx)
  refine ⟨fun y ↦ ρ y • f y, ?_, ?_⟩
  · apply ContMDiff.contDiff (𝕜 := ℝ)
    apply contMDiff_of_tsupport
    intro y hy
    exact ρ.contMDiffAt.smul
      ((hf.contDiffAt (hU.mem_nhds (hρ (tsupport_smul_subset_left _ _ hy)))).contMDiffAt)
  · filter_upwards [ρ.eventuallyEq_one] with y hy
    simp only [hy, Pi.one_apply, one_smul]

end Extension

namespace LinearFrobenius
universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The local fundamental matrix theorem with an arbitrary base point. -/
theorem exists_parallel_frame_at {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) {U : Set E} (hU : IsOpen U) {x₀ : E} (h₀ : x₀ ∈ U)
    (hflat : IsFlatOn A U) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ∃ T : E → V →L[ℝ] V, ContDiff ℝ ∞ T ∧ T x₀ = ContinuousLinearMap.id ℝ V ∧
        (∀ x ∈ W, (T x).IsInvertible) ∧
        ∀ x ∈ W, ∀ h : E, ∀ v : V, fderiv ℝ (fun y ↦ T y v) x h = A x h (T x v) := by
  let B : E → E →L[ℝ] V →L[ℝ] V := fun y ↦ A (x₀ + y)
  have hB : ContDiff ℝ ∞ B := hA.comp (contDiff_const.add contDiff_id)
  have hdB (y : E) : fderiv ℝ B y = fderiv ℝ A (x₀ + y) := by
    simpa only [B, zero_add, ContinuousLinearMap.comp_id, Function.comp_def, Pi.add_apply, id_eq] using
      (((hA.differentiable (by simp)) _).hasFDerivAt.comp y
        ((hasFDerivAt_const x₀ y).add (hasFDerivAt_id y))).fderiv
  have hflatB : IsFlatOn B ((fun y ↦ x₀ + y) ⁻¹' U) := by
    intro y hy h k v
    simpa only [hdB, B] using hflat (x₀ + y) hy h k v
  obtain ⟨W, hW, hzW, hWU, T, hT, hzT, hTi, hTd⟩ := exists_parallel_frame hB
    (hU.preimage (continuous_const.add continuous_id)) (by simpa using h₀) hflatB
  refine ⟨(fun y ↦ y - x₀) ⁻¹' W, hW.preimage (continuous_id.sub continuous_const),
    by simpa using hzW, ?_, fun y ↦ T (y - x₀),
    hT.comp (contDiff_id.sub contDiff_const), by simpa using hzT,
    fun y hy ↦ hTi _ hy, ?_⟩
  · intro y hy
    simpa using hWU hy
  · intro y hy h v
    have hTv : ContDiff ℝ ∞ (fun z ↦ T z v) := hT.clm_apply contDiff_const
    have hd := ((hTv.differentiable (by simp) _).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub (hasFDerivAt_const x₀ y))).fderiv
    simp only [sub_zero, ContinuousLinearMap.comp_id, Function.comp_def, Pi.sub_apply, id_eq] at hd
    rw [hd, hTd _ hy]
    simp [B]

variable [FiniteDimensional ℝ E]

/-- Linear Frobenius for coefficients smooth only on an open neighborhood. -/
theorem exists_parallel_frame_on {A : E → E →L[ℝ] V →L[ℝ] V} {U : Set E}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) {x₀ : E} (h₀ : x₀ ∈ U)
    (hflat : IsFlatOn A U) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ∃ T : E → V →L[ℝ] V, ContDiff ℝ ∞ T ∧ T x₀ = ContinuousLinearMap.id ℝ V ∧
        (∀ x ∈ W, (T x).IsInvertible) ∧
        ∀ x ∈ W, ∀ h : E, ∀ v : V, fderiv ℝ (fun y ↦ T y v) x h = A x h (T x v) := by
  obtain ⟨B, hB, he⟩ := exists_contDiff_eventuallyEq hU h₀ hA
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.mp he
  have heq (x : E) (hx : x ∈ N) : B =ᶠ[𝓝 x] A :=
    Filter.eventuallyEq_of_mem (hNo.mem_nhds hx) hN
  have hflatB : IsFlatOn B (U ∩ N) := by
    intro x hx h k v
    rw [(heq x hx.2).fderiv_eq, (heq x hx.2).eq_of_nhds]
    exact hflat x hx.1 h k v
  obtain ⟨W, hW, hxW, hWU, T, hT, hxT, hTi, hTd⟩ :=
    exists_parallel_frame_at hB (hU.inter hNo) ⟨h₀, hxN⟩ hflatB
  refine ⟨W, hW, hxW, fun _ hx ↦ (hWU hx).1, T, hT, hxT, hTi, ?_⟩
  intro x hx h v
  rw [hTd x hx, (heq x (hWU hx).2).eq_of_nhds]

end LinearFrobenius
end Submission.Obl.constant_curvature_sphere
