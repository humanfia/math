import Mathlib

/-!
# Smooth gluing from matching jets

Two smooth pieces with equal Taylor coefficients on their common boundary
can be glued. This is the local gluing step for a terminal-time restart after
all one-sided jets have been identified.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Taylor series on two closed sets glue if their functions and coefficients
already agree. -/
theorem hasFTaylorSeriesUpToOn_union_of_isClosed
    {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    {n : WithTop ℕ∞} {f : E → F} {p : E → FormalMultilinearSeries 𝕜 E F}
    (hf : HasFTaylorSeriesUpToOn n f p s) (hg : HasFTaylorSeriesUpToOn n f p t) :
    HasFTaylorSeriesUpToOn n f p (s ∪ t) := by
  constructor
  · intro x hx
    exact hx.elim (hf.zero_eq x) (hg.zero_eq x)
  · intro m hm x hx
    apply HasFDerivWithinAt.union
    · by_cases hxs : x ∈ s
      · exact hf.fderivWithin m hm x hxs
      · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [hs.closure_eq] using hxs)
    · by_cases hxt : x ∈ t
      · exact hg.fderivWithin m hm x hxt
      · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [ht.closure_eq] using hxt)
  · intro m hm
    exact (hf.cont m hm).union_of_isClosed (hg.cont m hm) hs ht

/-- Smooth pieces on two closed sets with matching jets give one smooth
function, agreeing with each piece on its entire domain. -/
theorem glue_of_matching_taylor_series
    {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    {f g : E → F} {p q : E → FormalMultilinearSeries 𝕜 E F}
    (hf : HasFTaylorSeriesUpToOn ∞ f p s) (hg : HasFTaylorSeriesUpToOn ∞ g q t)
    (heq : ∀ x ∈ s ∩ t, ∀ n : ℕ, p x n = q x n) :
    ∃ (v : E → F) (r : E → FormalMultilinearSeries 𝕜 E F),
      HasFTaylorSeriesUpToOn ∞ v r (s ∪ t) ∧ ContDiffOn 𝕜 ∞ v (s ∪ t) ∧
      EqOn v f s ∧ EqOn v g t := by
  classical
  let r : E → FormalMultilinearSeries 𝕜 E F := fun x => if x ∈ s then p x else q x
  let v : E → F := fun x => (r x 0).curry0
  have hrs (x : E) (hx : x ∈ s) (n : ℕ) : r x n = p x n := by
    simp only [r, ite_eq_left hx]
  have hrt (x : E) (hx : x ∈ t) (n : ℕ) : r x n = q x n := by
    by_cases hxs : x ∈ s
    · simpa only [r, ite_eq_left hxs] using heq x ⟨hxs, hx⟩ n
    · simp only [r, ite_eq_right hxs]
  have hvs : EqOn v f s := fun x hx => by
    dsimp only [v]
    rw [hrs x hx 0, hf.zero_eq x hx]
  have hvt : EqOn v g t := fun x hx => by
    dsimp only [v]
    rw [hrt x hx 0, hg.zero_eq x hx]
  have hfs : HasFTaylorSeriesUpToOn ∞ v r s :=
    (hf.congr hvs).congr_series (fun n _ x hx => (hrs x hx n).symm)
  have hgt : HasFTaylorSeriesUpToOn ∞ v r t :=
    (hg.congr hvt).congr_series (fun n _ x hx => (hrt x hx n).symm)
  have h : HasFTaylorSeriesUpToOn ∞ v r (s ∪ t) :=
    hasFTaylorSeriesUpToOn_union_of_isClosed hs ht hfs hgt
  exact ⟨v, r, h, h.contDiffOn, hvs, hvt⟩

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
