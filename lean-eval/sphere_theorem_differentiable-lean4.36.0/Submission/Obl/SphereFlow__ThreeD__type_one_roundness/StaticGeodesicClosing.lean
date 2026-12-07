import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GeodesicInterfaces
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SectionalFlow
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CumulativeClosing

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Bundle Set
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The static closing argument from precisely the minimizing-curve and Myers
statements frozen in the geometric obligations. The scalar estimate is proved here. -/
theorem static_closing_of_geodesics
    (h121 : GeodesicInterfaces.MinimizingCurveExists I M)
    (h122 : GeodesicInterfaces.MyersLengthBound I M)
    (hdim : 2 ≤ Module.finrank ℝ E) : StaticClosing I M := by
  intro κ θ hκ hθ
  obtain ⟨η, hη, hclose⟩ := scalar_close_of_arclength_comparison hκ hθ (sq_nonneg Real.pi)
  refine ⟨η, hη, ?_⟩
  intro g D S hg htor hmet hS hpos x₀ _hmax hsect hgrad y
  by_cases hy : y = x₀
  · subst y
    nlinarith [hpos x₀]
  obtain ⟨L, γ, hL, hγ, hγ0, hγL, hspeed, hmin⟩ := h121 g hg x₀ y (Ne.symm hy)
  let K : ℝ := η * S x₀ * Real.sqrt (S x₀)
  have hK : 0 ≤ K := (mul_pos (mul_pos hη (hpos x₀)) (Real.sqrt_pos.mpr (hpos x₀))).le
  have hK2 : K ^ 2 = η ^ 2 * S x₀ ^ 3 := by
    dsimp [K]
    simp only [mul_pow, Real.sq_sqrt (hpos x₀).le]
    ring
  have hvar := scalar_variation_of_unit_speed_global g hL hK
    (hS.mdifferentiable (by simp)) (hγ.mdifferentiable (by simp)) hspeed
    (fun x v hv => by rw [hK2]; exact hgrad x v hv)
  have hresult : (1 - θ) * S x₀ ≤ S (γ L) := by
    apply hclose (S x₀) L (fun s => S (γ s)) (hpos x₀) hL
    · intro s hs
      simpa only [hγ0, sub_zero, K] using hvar s hs
    intro t ht hregion
    apply h122 hdim g D hg htor hmet (κ * S x₀) t γ
      (mul_pos hκ (hpos x₀)) ht.1.le hγ
    · intro s hs
      exact hspeed s ⟨hs.1, hs.2.trans ht.2⟩
    · intro σ a b hab hσ hσa hσb
      exact hmin t ⟨ht.1.le, ht.2⟩ σ a b hab hσ (hσa.trans hγ0) hσb
    · intro s hs
      exact hsect (γ s) (hregion s hs)
  simpa only [hγL] using hresult

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
