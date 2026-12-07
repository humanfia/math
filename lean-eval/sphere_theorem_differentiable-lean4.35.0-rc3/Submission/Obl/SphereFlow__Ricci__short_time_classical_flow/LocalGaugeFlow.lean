import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ChartVelocity

/-! Actual jointly smooth manifold flows for vector fields supported in one chart. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

open SystemGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}
  (e : E ≃L[ℝ] Sys.Rn d) (x₀ : M)
  (W : ℝ → (x : M) → TangentSpace I x)

/-- The velocity equation on a manifold for a time-dependent flow. -/
def Solves (F : ℝ → M → M) (D : Set ℝ) : Prop :=
  ∀ t ∈ D, ∀ x, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => F s x) D t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (W t (F t x)))

include e in
/-- The Euclidean flow can be extended to a manifold flow whenever its velocity
has common compact support in one coordinate chart. -/
theorem exists_chartSupported_flow (T : ℝ) (hT : 0 < T)
    (hW : JointlySmoothField W (Icc 0 T))
    (K : Set M) (hK : IsCompact K) (hKs : K ⊆ (chartAt H x₀).source)
    (hsupp : ∀ t ∈ Icc 0 T, Function.support (W t) ⊆ K) :
    ∃ (F : ℝ → M → M) (Φ : Icc (0 : ℝ) T → M ≃ₘ⟮I, I⟯ M),
      (∀ x, F 0 x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
      (∀ (t : Icc (0 : ℝ) T) x, F t x = Φ t x) ∧
      Solves W F (Icc 0 T) ∧
      (∀ t x, x ∉ K → F t x = x) := by
  classical
  let c := euclideanChart (I := I) e x₀
  have hKs' : K ⊆ c.source := by simpa [c] using hKs
  have hC : IsCompact (c '' K) := hK.image_of_continuousOn (c.continuousOn.mono hKs')
  have hCt : c '' K ⊆ c.target := c.mapsTo.mono_left hKs' |>.image_subset
  let f := localizedVelocity e x₀ W
  have hf := localizedVelocity_jointlySmooth e x₀ W hW hK hKs hsupp
  have hfs (t : ℝ) (ht : t ∈ Icc 0 T) : Function.support (f t) ⊆ c '' K :=
    localizedVelocity_support e x₀ W hKs hsupp ht
  obtain ⟨G, Ψ, hG0, hGsm, hGΨ, hGode, hGfix⟩ :=
    EuclideanGauge.exists_jointlySmooth_compactlySupported_flow T hT f hf (c '' K) hC hfs
  have hΨfix (t : Icc (0 : ℝ) T) (z : Sys.Rn d) (hz : z ∉ c '' K) : Ψ t z = z := by
    rw [← hGΨ]
    exact hGfix t z hz
  have hmap (t : ℝ) (ht : t ∈ Icc 0 T) : MapsTo (G t) c.target c.target :=
    mapsTo_of_injective_fixed_outside c (by
      have heq : G t = Ψ ⟨t, ht⟩ := funext (hGΨ ⟨t, ht⟩)
      rw [heq]
      exact (Ψ ⟨t, ht⟩).injective) hCt (hGfix t)
  let F : ℝ → M → M := fun t => chartLift c (G t)
  let Φ (t : Icc (0 : ℝ) T) : M ≃ₘ⟮I, I⟯ M :=
    liftDiffeomorph c (fun y hy => euclideanChart_contMDiffAt e x₀ hy)
      (fun z hz => euclideanChart_symm_contMDiffAt e x₀ hz) hC hCt (Ψ t) (hΨfix t)
  have hFx (t : ℝ) (x : M) (hx : x ∉ K) : F t x = x := by
    apply chartLift_fixed_outside c (hGfix t)
    rintro ⟨z, ⟨y, hy, hyz⟩, hzx⟩
    apply hx
    have heq : y = x := by rw [← hyz, c.left_inv (hKs' hy)] at hzx; exact hzx
    exact heq ▸ hy
  refine ⟨F, Φ, ?_, ?_, ?_, ?_, hFx⟩
  · intro x
    by_cases hx : x ∈ c.source
    · rw [show F 0 x = c.symm (G 0 (c x)) from chartLift_of_mem c _ hx, hG0, c.left_inv hx]
    · exact chartLift_of_notMem c _ hx
  · exact chartLift_jointlySmooth c (fun y hy => euclideanChart_contMDiffAt e x₀ hy)
      (fun z hz => euclideanChart_symm_contMDiffAt e x₀ hz) hC hCt hGsm hmap
      (fun t _ => hGfix t)
  · intro t x
    change chartLift c (G t) x = chartLift c (Ψ t) x
    rw [show G t = Ψ t from funext (hGΨ t)]
  · intro t ht x
    by_cases hx : x ∈ c.source
    · have hz : G t (c x) ∈ c.target := hmap t ht (c.map_source hx)
      have hd := ((euclideanChart_symm_contMDiffAt e x₀ hz).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
        ((hGode ⟨t, ht⟩ (c x)).hasFDerivWithinAt.hasMFDerivWithinAt)
      have heq : (fun s => F s x) = c.symm ∘ (fun s => G s (c x)) := by
        funext s
        exact chartLift_of_mem c _ hx
      have hv : mfderiv 𝓘(ℝ, Sys.Rn d) I c.symm (G t (c x)) (f t (G t (c x))) = W t (F t x) := by
        exact (congrArg (fun v : Sys.Rn d =>
          (mfderiv 𝓘(ℝ, Sys.Rn d) I c.symm (G t (c x)) v : E))
          (localizedVelocity_of_mem e x₀ W t hz)).trans
            ((inverseChart_fieldInChart e x₀ W t hz).trans
              (congrArg (fun y : M => (W t y : E)) (chartLift_of_mem c (G t) hx).symm))
      have hlin : (mfderiv 𝓘(ℝ, Sys.Rn d) I c.symm (G t (c x))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (f t (G t (c x)))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (W t (F t x)) := by
        apply ContinuousLinearMap.ext
        intro a
        change mfderiv 𝓘(ℝ, Sys.Rn d) I c.symm (G t (c x)) (a • f t (G t (c x))) =
          a • W t (F t x)
        exact ((mfderiv 𝓘(ℝ, Sys.Rn d) I c.symm (G t (c x))).map_smul a _).trans
          (congrArg (fun v : E => a • v) hv)
      rw [heq]
      rw [← hlin]
      exact hd
    · have hxK : x ∉ K := fun h => hx (hKs' h)
      have hz : W t x = 0 := Function.notMem_support.mp (fun h => hxK (hsupp t ht h))
      have heq : (fun s => F s x) = fun _ => x := funext (fun s => hFx s x hxK)
      rw [heq, hFx t x hxK]
      change HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun _ : ℝ => x) (Icc 0 T) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (W t x))
      apply (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x t).hasMFDerivWithinAt.congr_mfderiv
      apply ContinuousLinearMap.ext
      intro a
      change (0 : TangentSpace I x) = ((1 : ℝ →L[ℝ] ℝ) a) • W t x
      rw [hz]
      exact (smul_zero ((1 : ℝ →L[ℝ] ℝ) a)).symm

end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
