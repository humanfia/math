import Mathlib

/-!
# Curves realizing the Riemannian distance

Generic facts about curves whose length realizes the Riemannian distance between their
endpoints (in Mathlib's `pathELength` / `riemannianEDist` formalism): their initial segments
realize the distance too, and the length of initial segments is monotone and continuous.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace CurveLemmas

open Set MeasureTheory Manifold
open scoped ENNReal Manifold ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ (x : M), ENorm (TangentSpace I x)] [∀ (x : M), ENormSMulClass ℝ (TangentSpace I x)]

/-- An initial segment of a curve realizing the distance realizes the distance. -/
theorem initial_segment_minimizing {γ : ℝ → M} {a b s : ℝ} (hγ : CMDiff[Icc a b] 1 γ)
    (has : a ≤ s) (hsb : s ≤ b)
    (hmin : pathELength I γ a b = riemannianEDist I (γ a) (γ b))
    (hfin : pathELength I γ a b ≠ (⊤ : ℝ≥0∞)) :
    pathELength I γ a s = riemannianEDist I (γ a) (γ s) := by
  have h1 : riemannianEDist I (γ a) (γ s) ≤ pathELength I γ a s :=
    riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hsb)) rfl rfl has
  have h2 : riemannianEDist I (γ s) (γ b) ≤ pathELength I γ s b :=
    riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc has le_rfl)) rfl rfl hsb
  have hadd := pathELength_add (I := I) (γ := γ) has hsb
  have htri := riemannianEDist_triangle (I := I) (x := γ a) (y := γ s) (z := γ b)
  have hfin2 : pathELength I γ s b ≠ (⊤ : ℝ≥0∞) := by
    intro h; rw [h] at hadd; simp at hadd; exact hfin hadd.symm
  apply le_antisymm _ h1
  -- len(a,s) + len(s,b) = d(a,b) ≤ d(a,s) + d(s,b) ≤ d(a,s) + len(s,b)
  have : pathELength I γ a s + pathELength I γ s b ≤
      riemannianEDist I (γ a) (γ s) + pathELength I γ s b := by
    rw [hadd, hmin]
    exact htri.trans (add_le_add_right h2 _)
  exact (ENNReal.add_le_add_iff_right hfin2).mp this

end CurveLemmas

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
