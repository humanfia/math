import Submission.Lib.MarkedSuperlevels.Extension

open Set Function Filter Topology
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A smooth equal-dimensional immersion on a compact injective set has
one smooth inverse germ there. Both inverse equations hold on ambient
neighborhoods, including at boundary points of the compact set. -/
theorem compact_smooth_inverse_germs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f : E → E} (sf : ContDiff ℝ ∞ f)
    {K : Set E} (ck : IsCompact K) (inj : InjOn f K)
    (reg : ∀ x ∈ K, Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ K,
      g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id := by
  let R := {x | Injective (fderiv ℝ f x)}
  have oR : IsOpen R := ContinuousLinearMap.isOpen_injective.preimage (sf.continuous_fderiv (by simp))
  have loc : IsLocalHomeomorphOn f R := by
    intro x hx
    let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
      (LinearMap.ker_eq_bot.mpr hx) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hx))
    have der : HasFDerivAt f (L : E →L[ℝ] E) x := (sf.differentiable (by simp) x).hasFDerivAt
    exact ⟨sf.contDiffAt.toOpenPartialHomeomorph f der (by simp),
      sf.contDiffAt.mem_toOpenPartialHomeomorph_source der (by simp),rfl⟩
  obtain ⟨U,oU,kU,iu⟩ := inj.exists_isOpen_superset ck (fun _ _ => sf.continuous.continuousAt)
    (fun x hx => by
      obtain ⟨e,he,rfl⟩ := loc x (reg x hx)
      exact ⟨e.source,e.open_source.mem_nhds he,e.injOn⟩)
  obtain ⟨B,cB,kB,br⟩ := exists_compact_between ck (oU.inter oR) (subset_inter kU reg)
  obtain ⟨g,sg,left⟩ := Submission.Lib.MarkedSuperlevels.compact_left_inverse sf cB
    (iu.mono (br.trans inter_subset_left)) (fun _ hx => (br hx).2)
  refine ⟨g,sg,fun x hx => ?_⟩
  have h : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_interior.mem_nhds (kB hx)] with y hy
    exact left (interior_subset hy)
  refine ⟨h,?_⟩
  rw [←loc.map_nhds_eq (reg x hx)]
  exact h.mono (fun y hy => congrArg f hy)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
