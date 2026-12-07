import Submission.Obl.Weinstein__parametricIrreducibleTransversality.AnalyticCritical

/-! # Critical values of a scalar observation on a regular Fredholm level -/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open Set Function Filter TopologicalSpace
open scoped Topology ContDiff

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem scalar_vanishes_on_ker (A : X →L[ℝ] P) (B : X →L[ℝ] ℝ)
    (hA : Surjective A) (hAB : ¬ Surjective (A.prod B)) {v : X} (hv : A v = 0) :
    B v = 0 := by
  by_contra h
  apply hAB
  rintro ⟨y,t⟩
  obtain ⟨w, hw⟩ := hA y
  refine ⟨w + ((t - B w) / B v) • v, Prod.ext ?_ ?_⟩
  · change A (w + _) = y
    simp [hv, hw]
  · change B (w + _) = t
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring

/-- On a regular level of the parameter projection, the singular values of the
joint projection to parameters and a real coupling form a countable set of couplings. -/
theorem countable_couplings_on_fiber [CompleteSpace X] [SecondCountableTopology X]
    [CompleteSpace P] {π : X → P} {R : X → ℝ} {p : P} {s : Set X}
    (hs : ∀ x ∈ s, π x = p ∧ ContDiffAt ℝ ω π x ∧ ContDiffAt ℝ ω R x ∧
      (fderiv ℝ π x).IsFredholm ∧ Surjective (fderiv ℝ π x) ∧
      ¬ Surjective (fderiv ℝ (fun y => (π y, R y)) x)) :
    (R '' s).Countable := by
  classical
  apply countable_image_of_locally_countable
  intro x hx
  obtain ⟨hpx, hπ, _, hF, hsur, _⟩ := hs x hx
  let K := (fderiv ℝ π x).ker
  let : FiniteDimensional ℝ K := hF.finite_ker
  obtain ⟨ψ, coord, hψ, hcoord, hcoord₀, _, hcover, hlevel⟩ :=
    analytic_level_chart hπ (LinearMap.range_eq_top.mpr hsur) hF.closedComplemented_ker
  rw [hpx] at hlevel hcover
  let T : Set K := {z | ψ z ∈ s ∧ ContDiffAt ℝ ω ψ z ∧ ∀ᶠ w in 𝓝 z, π (ψ w) = p}
  have hcount : ((R ∘ ψ) '' T).Countable := by
    apply countable_stationary_values
    intro z hz
    obtain ⟨hzs, hzψ, hzlevel⟩ := hz
    obtain ⟨_, hπz, hRz, _, hAz, hABz⟩ := hs _ hzs
    have dπ := hπz.differentiableAt (by simp)
    have dR := hRz.differentiableAt (by simp)
    have dψ := hzψ.differentiableAt (by simp)
    have e : π ∘ ψ =ᶠ[𝓝 z] fun _ => p := hzlevel
    have hzero := e.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z dπ dψ, fderiv_fun_const] at hzero
    rw [(dπ.hasFDerivAt.prodMk dR.hasFDerivAt).fderiv] at hABz
    refine ⟨hRz.comp z hzψ, ?_⟩
    rw [fderiv_comp z dR dψ]
    ext v
    exact scalar_vanishes_on_ker _ _ hAz hABz (DFunLike.congr_fun hzero v)
  refine ⟨_, hcount, ?_⟩
  have ht : Tendsto coord (𝓝 x) (𝓝 0) := hcoord₀ ▸ hcoord.continuousAt.tendsto
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hcover,
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually (hψ.eventually (by simp))),
    eventually_nhdsWithin_of_eventually_nhds (ht.eventually hlevel.eventually_nhds)]
      with y hys hycov hyψ hylevel
  have hy := hycov (hs y hys).1
  exact ⟨coord y, ⟨hy.symm ▸ hys, hyψ, hylevel⟩, congrArg R hy⟩

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
