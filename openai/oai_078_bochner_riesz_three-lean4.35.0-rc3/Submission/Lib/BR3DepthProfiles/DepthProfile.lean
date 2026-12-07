/-
Adapted from: here:o080
Written by session x0291 from the supplied finite rate statement and Mathlib.
-/

import Submission.Lib.BR3DepthProfiles.ProfileCompactness

namespace Submission.Lib.BR3DepthProfiles

open Filter Topology

section Limits

variable {ι : Type*} [DecidableEq ι]

/-- The coordinate hypotheses of the plane theorem survive vanishing finite
grid ambiguities on the same domain and along the same subsequence. -/
theorem depth_profile_increment_limits
    (Dm : Set (ι → ℝ)) (d : ι → ℝ) (f : ℕ → (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hlim : ∀ z ∈ Dm, Tendsto (fun l => f l z) atTop (𝓝 (g z)))
    (hinc : ∀ l z j t, z ∈ Dm → 0 ≤ t → z + t • Pi.single j 1 ∈ Dm →
      -e l ≤ f l (z + t • Pi.single j 1) - f l z ∧
        f l (z + t • Pi.single j 1) - f l z ≤ d j * t + e l)
    (hmix : ∀ l z j k t s, j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm →
      z + t • Pi.single j 1 ∈ Dm → z + s • Pi.single k 1 ∈ Dm →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈ Dm →
      f l (z + t • Pi.single j 1 + s • Pi.single k 1) -
        f l (z + t • Pi.single j 1) - f l (z + s • Pi.single k 1) + f l z ≤ e l) :
    (∀ z j t, z ∈ Dm → 0 ≤ t → z + t • Pi.single j 1 ∈ Dm →
      0 ≤ g (z + t • Pi.single j 1) - g z ∧
        g (z + t • Pi.single j 1) - g z ≤ d j * t) ∧
    (∀ z j k t s, j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm →
      z + t • Pi.single j 1 ∈ Dm → z + s • Pi.single k 1 ∈ Dm →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈ Dm →
      g (z + t • Pi.single j 1 + s • Pi.single k 1) -
        g (z + t • Pi.single j 1) - g (z + s • Pi.single k 1) + g z ≤ 0) := by
  constructor
  · intro z j t hz ht hzt
    have hd := (hlim _ hzt).sub (hlim z hz)
    constructor
    · exact le_of_tendsto_of_tendsto (by simpa using he.neg) hd
        (Eventually.of_forall fun l => (hinc l z j t hz ht hzt).1)
    · exact le_of_tendsto_of_tendsto hd (by simpa using tendsto_const_nhds.add he)
        (Eventually.of_forall fun l => (hinc l z j t hz ht hzt).2)
  · intro z j k t s hjk ht hs hz hzt hzs hzts
    exact le_of_tendsto_of_tendsto
      ((((hlim _ hzts).sub (hlim _ hzt)).sub (hlim _ hzs)).add (hlim z hz)) he
      (Eventually.of_forall fun l => hmix l z j k t s hjk ht hs hz hzt hzs hzts)

end Limits

end Submission.Lib.BR3DepthProfiles
