import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.MovingTarget

/-!
# Uniform transport along a path of targets

A compact path in the good target region admits a uniform tube. The signed
integral of a sufficiently small test bump is locally constant along that
path, including at centers which are critical values.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Set Filter Topology MeasureTheory Metric Function
open Submission.Lib.CubicalGraphStokes
open scoped ContDiff

noncomputable section

/-- Compact inverse images, restricted to the specified source and target. -/
def CompactOver {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Set X) (f : X → Y) (T : Set Y) : Prop :=
  ∀ ⦃K⦄, IsCompact K → K ⊆ T → IsCompact (D ∩ f ⁻¹' K)

variable {n : ℕ}

theorem testIntegral_joined {D T : Set (Coord n)} (hD : IsOpen D) (hT : IsOpen T)
    {f : Coord n → Coord n} (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) (hproper : CompactOver D f T)
    {a d : Coord n} (hj : JoinedIn T a d) :
    ∃ r > (0 : ℝ), ∀ (b : Coord n → ℝ), ContDiff ℝ ∞ b → support b ⊆ closedBall 0 r →
      testIntegral D f b a = testIntegral D f b d := by
  obtain ⟨p,hp⟩ := hj
  have hP : IsCompact (range p) := isCompact_range p.continuous
  obtain ⟨δ,hδ,htube⟩ := hP.exists_cthickening_subset_open hT (range_subset_iff.mpr hp)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  refine ⟨r,hr,?_⟩
  intro b hb hbs
  let K := D ∩ f ⁻¹' cthickening δ (range p)
  have hK : IsCompact K := hproper hP.cthickening htube
  have hlocal : IsLocallyConstant (fun t : unitInterval ↦ testIntegral D f b (p t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    filter_upwards [p.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (p u) hr)] with v hv
    have hdist : dist (p v) (p u) < r := hv
    let c (t : ℝ) := p u + Real.smoothTransition t • (p v - p u)
    have hc : ContDiff ℝ ∞ c := contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
    have hmove := testIntegral_move hD hK (D := D) inter_subset_left hf hb hc (by
      intro t x hx hbx
      refine ⟨hx,mem_cthickening_of_dist_le _ (p u) _ _ (mem_range_self u) ?_⟩
      have h₁ : dist (f x) (c t) ≤ r := by
        simpa [dist_eq_norm] using (hbs hbx : f x - c t ∈ closedBall 0 r)
      have h₂ : dist (c t) (p u) ≤ r := by
        rw [dist_eq_norm, show c t - p u = Real.smoothTransition t • (p v - p u) by simp [c],
          norm_smul,Real.norm_of_nonneg (Real.smoothTransition.nonneg t),← dist_eq_norm]
        exact (mul_le_of_le_one_left dist_nonneg (Real.smoothTransition.le_one t)).trans hdist.le
      exact (dist_triangle _ (c t) _).trans (by dsimp [r] at *; linarith))
    simpa [c] using hmove
  simpa using hlocal.apply_eq_of_preconnectedSpace 0 1

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
