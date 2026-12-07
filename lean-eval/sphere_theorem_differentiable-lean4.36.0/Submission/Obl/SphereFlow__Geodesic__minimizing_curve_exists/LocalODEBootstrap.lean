import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalODERegularity

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- A curve that locally solves smooth autonomous equations is smooth on its parameter set.
The vector field and its domain may vary with the parameter neighborhood. -/
theorem contDiffOn_of_locally_autonomous_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {α : ℝ → E}
    (hlocal : ∀ t ∈ S, ∃ δ > 0, ∃ U : Set E, ∃ f : E → E,
      ContDiffOn ℝ ∞ f U ∧ ∀ r ∈ S, |r - t| < δ →
        α r ∈ U ∧ HasDerivWithinAt α (f (α r)) S r) :
    ContDiffOn ℝ ∞ α S := by
  intro t ht
  obtain ⟨δ, hδ, U, f, hf, hode⟩ := hlocal t ht
  let J : Set ℝ := {r | |r - t| < δ}
  have hJopen : IsOpen J := isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  have htJ : t ∈ J := by simpa [J] using hδ
  have hcont : ContDiffOn ℝ ∞ α (S ∩ J) :=
    contDiffOn_of_autonomous_ode (hS.inter hJopen) hf
      (fun r hr => (hode r hr.1 hr.2).1)
      (fun r hr => (hode r hr.1 hr.2).2.mono inter_subset_left)
  apply (hcont t ⟨ht, htJ⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hJopen.mem_nhds htJ))

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
