import Mathlib
import Submission.ProductionMorseSaddlePuncturedArcFlow

/-!
# Uniform centre avoidance for punctured saddle arcs

An individual path in the punctured critical slice has compact range and
never meets the Morse centre.  Hence it stays a uniformly positive distance
from the centre.  This is the quantitative reduction needed for the global
uniqueness argument: after choosing a smaller chart radius below this bound,
the whole path lies in the regular exterior and can be transported to a
nearby regular slice.
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped unitInterval

namespace Submission

variable {n : ℕ}

namespace SaddleCriticalExteriorArc

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {P : Type*}
variable {endpoint : P → EuclideanSpace ℝ (Fin (n + 2))}
variable {p q : P}

/-- Every compact path in the punctured critical slice stays a uniformly
positive distance from the removed Morse centre. -/
theorem exists_pos_lt_dist_center
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C center) p q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : I, ε < dist (A.toPath u) center := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 2))) := Set.range A.toPath
  have hK : IsCompact K := by
    simpa [K] using isCompact_univ.image A.toPath.continuous
  have hdisjoint : Disjoint K ({center} : Set
      (EuclideanSpace ℝ (Fin (n + 2)))) := by
    rw [Set.disjoint_left]
    intro x hxK hxcenter
    obtain ⟨u, rfl⟩ := hxK
    exact (A.mem_exterior u).2.2 (by simpa using hxcenter)
  obtain ⟨r, hr, hsep⟩ :=
    exists_pos_forall_lt_edist hK isClosed_singleton hdisjoint
  refine ⟨(r : ℝ), by exact_mod_cast hr, ?_⟩
  intro u
  have h := hsep (A.toPath u) ⟨u, rfl⟩ center (by simp)
  rw [edist_nndist] at h
  exact_mod_cast h

/-- Given an embedded Morse chart, the uniform avoidance bound can be chosen
strictly inside its radius.  Thus the entire arc lies outside one smaller
centre ball on which the local saddle model may be used. -/
theorem exists_chartRadius_lt_dist_center
    {M : StandardMorseEventAt (n := n) C center}
    (T : M.EmbeddedShrink)
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C center) p q) :
    ∃ r : ℝ, 0 < r ∧ r < T.radius ∧
      ∀ u : I, r < dist (A.toPath u) center := by
  obtain ⟨ε, hε, hdist⟩ := A.exists_pos_lt_dist_center
  let r : ℝ := min ε T.radius / 2
  have hmin : 0 < min ε T.radius := lt_min hε T.radius_pos
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hrε : r < ε := by
    dsimp [r]
    have hle := min_le_left ε T.radius
    linarith
  have hrradius : r < T.radius := by
    dsimp [r]
    have hle := min_le_right ε T.radius
    linarith
  exact ⟨r, hr, hrradius, fun u => hrε.trans (hdist u)⟩

/-- Shrink the embedded parameter ball until its entire image is disjoint
from a prescribed compact punctured arc.  This converts ambient compactness
into the exact local-excision statement used when recovering the arc on a
nearby regular slice. -/
theorem exists_chartRadius_path_disjoint_paramBall
    {M : StandardMorseEventAt (n := n) C center}
    (T : M.EmbeddedShrink)
    (A : SaddleCriticalExteriorArc endpoint
      (StandardMorseEventAt.puncturedCriticalSlice C center) p q) :
    ∃ r : ℝ, 0 < r ∧ r < T.radius ∧
      ∀ s : I, ∀ u : EuclideanSpace ℝ (Fin 2),
        ‖u‖ < r → A.toPath s ≠ M.param u := by
  obtain ⟨ε, hε, hdist⟩ := A.exists_pos_lt_dist_center
  have hzero : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < T.radius := by
    simpa using T.radius_pos
  have hcont : ContinuousAt M.param 0 :=
    (T.param_differentiableAt 0 hzero).continuousAt
  obtain ⟨eta, heta, hclose⟩ :=
    (Metric.continuousAt_iff.mp hcont) (ε / 2) (by positivity)
  let r : ℝ := min T.radius eta / 2
  have hmin : 0 < min T.radius eta := lt_min T.radius_pos heta
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hrradius : r < T.radius := by
    dsimp [r]
    have hle := min_le_left T.radius eta
    linarith
  have hre : r < eta := by
    dsimp [r]
    have hle := min_le_right T.radius eta
    linarith
  refine ⟨r, hr, hrradius, ?_⟩
  intro s u hu heq
  have hueta : dist u 0 < eta := by
    rw [dist_zero_right]
    exact hu.trans hre
  have hp := hclose hueta
  have hpcenter : dist (M.param u) center < ε / 2 := by
    simpa [M.param_zero] using hp
  rw [← heq] at hpcenter
  have hs := hdist s
  linarith

end SaddleCriticalExteriorArc

end Submission
