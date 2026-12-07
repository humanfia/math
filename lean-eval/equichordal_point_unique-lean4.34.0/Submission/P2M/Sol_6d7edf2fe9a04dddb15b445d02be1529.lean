import Submission.P2M.Context_f4918e6b94184cdaa88c16d29fbb856c
import Submission.Theorems.Thm_Geometry_Equichordal_local_invariant_circle_strong_leaf
import Submission.Theorems.Thm_Geometry_Equichordal_boundary_germ_eq_local_basin
                                                                                           
                                                                           
                                                                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

private theorem realify_complexify (p : Plane) : realifyPoint (complexifyPoint p) = p := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [realifyPoint, complexifyPoint]

theorem _root_.P2M_Sol_6d7edf2fe9a04dddb15b445d02be1529.solution
    (T : AffinePoint → AffinePoint) (x₀ ρ : ℝ) (hρ : 0 < ρ)
    (C : Set Plane) (hclosed : IsClosed C) (hcircle : Nonempty (C ≃ₜ Circle))
    (hp : axisPoint x₀ ∈ C)
    (hT : AnalyticAt ℂ T ((x₀ : ℂ), 0))
    (hfix : ∀ᶠ x : ℝ in 𝓝 x₀, T ((x : ℂ), 0) = ((x : ℂ), 0))
    (hreflect : ∀ z, T (z.1, -z.2) = ((T z).1, -(T z).2))
    (hnormal : ‖fderiv ℂ T ((x₀ : ℂ), 0) (0, 1)‖ < 1)
    (hrealInvariant : ∀ q ∈ C, q ∈ Metric.ball (axisPoint x₀) ρ →
      ∃ q' ∈ C, T (complexifyPoint q) = complexifyPoint q')
    (haxisUnique : C ∩ Metric.ball (axisPoint x₀) ρ ∩ {q : Plane | q 1 = 0} =
      {axisPoint x₀}) :
    ∀ᶠ q in 𝓝 (axisPoint x₀), q ∈ C ↔
      Tendsto (fun n : ℕ => (T^[n]) (complexifyPoint q)) atTop
        (𝓝 ((x₀ : ℂ), 0)) := by
  obtain ⟨D, hmap, hinner, hcontrol, R, _hgerm⟩ :=
    local_invariant_circle_strong_leaf T x₀ ρ hρ C hclosed hcircle hp hT hfix
      hreflect hnormal hrealInvariant haxisUnique
  have hxinner : x₀ ∈ D.inner := by rw [hinner]; simp
  have hpaxis : complexifyPoint (axisPoint x₀) = ((x₀ : ℂ), 0) := by
    simp [complexifyPoint, axisPoint]
  have hreal : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn := by
    intro q hq hhorn
    have hball := hcontrol (R.horn_subset hhorn)
    change realifyPoint (complexifyPoint q) ∈ Metric.ball (axisPoint x₀) ρ at hball
    rw [realify_complexify] at hball
    obtain ⟨q', hq', heq⟩ := hrealInvariant q hq hball
    refine ⟨q', hq', ?_, ?_⟩
    · simpa only [hmap] using heq
    · have himage := R.forward hhorn
      simpa only [hmap, heq] using himage
  have haxis : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {axisPoint x₀} := by
    ext q
    constructor
    · rintro ⟨hqC, hhorn, hzero⟩
      have hball := hcontrol (R.horn_subset hhorn)
      change realifyPoint (complexifyPoint q) ∈ Metric.ball (axisPoint x₀) ρ at hball
      rw [realify_complexify] at hball
      have hy : q 1 = 0 := Complex.ofReal_injective hzero
      have hm : q ∈ C ∩ Metric.ball (axisPoint x₀) ρ ∩ {q : Plane | q 1 = 0} :=
        ⟨⟨hqC, hball⟩, hy⟩
      rwa [haxisUnique] at hm
    · intro hq
      have heq : q = axisPoint x₀ := hq
      subst q
      refine ⟨hp, ?_, ?_⟩
      · rw [hpaxis]
        exact R.inner_axis_subset x₀ hxinner
      · simp [hpaxis]
  have hbasin := boundary_germ_eq_local_basin D R C hclosed hcircle
    (axisPoint x₀) (x₀ : ℂ) hp hpaxis (Complex.ofReal_im x₀)
    (by simpa using hxinner) hreal haxis
  simpa only [hmap] using hbasin

