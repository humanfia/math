import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GeodesicInterfaces
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.CurveGradient
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.CumulativeClosing

/-! Static comparison, adapted from same-tree o083/x0300. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- The static closing lemma (Myers): on the region where `S` is at least `(1 - θ) S(x₀)`, every
sectional curvature is at least `κ S(x₀)`; if `|dS| ≤ η S(x₀)^{3/2}` with `η` small in terms of
`κ, θ`, then `S ≥ (1 - θ) S(x₀)` everywhere. -/
def StaticClosing : Prop :=
  ∀ κ θ : ℝ, 0 < κ → 0 < θ → ∃ η : ℝ, 0 < η ∧
    ∀ (h : RiemannianMetric (TangentSpace I : M → Type _))
      (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (S : M → ℝ),
      (∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => h.inner x (X x) (Y x))) →
      D.torsion = 0 →
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk h) D →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ S → (∀ x, 0 < S x) →
      ∀ x₀ : M, (∀ y, S y ≤ S x₀) →
      (∀ x, (1 - θ) * S x₀ ≤ S x → ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 →
        κ * S x₀ ≤ h.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x)) →
      (∀ x (v : TangentSpace I x), h.inner x v v = 1 →
        (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
      ∀ x, (1 - θ) * S x₀ ≤ S x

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

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
