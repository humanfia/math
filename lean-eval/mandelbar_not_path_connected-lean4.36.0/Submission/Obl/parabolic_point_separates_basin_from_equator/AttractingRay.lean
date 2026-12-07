import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.RayLimit
import Submission.Obl.characteristic_basin_antiquadratic_cover.Uniformization
import Submission.Obl.parabolic_characteristic_component_attachment.UniformBasin

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

/-- A univalent attracting Fatou coordinate supplies a real parametrized
access. Its limit follows from uniform convergence on a fundamental interval. -/
lemma exists_attracting_real_ray {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hU : IsOpen U) (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hm : MapsTo ((Tantibar c)^[5]) U U)
    (hconv : ∀ w ∈ U,
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
    (hΦeq : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = starRingEnd ℂ (Φ w) + 1 / 2)
    (hcover : ∃ R : ℝ, ∀ ξ : ℂ, R < ξ.re → ∃ w ∈ U, Φ w = ξ) :
    ∃ (A : ℝ) (ρ : ℝ → ℂ), ContinuousOn ρ (Ici A) ∧ InjOn ρ (Ici A) ∧
      MapsTo ρ (Ici A) U ∧ (∀ x : ℝ, A ≤ x → ρ x ≠ z) ∧
      (∀ x : ℝ, A ≤ x → (Tantibar c)^[5] (ρ x) = ρ (x + 1 / 2)) ∧
      Tendsto ρ atTop (𝓝 z) := by
  obtain ⟨R, hR⟩ := hcover
  obtain ⟨e, hes, het, hef, _, _⟩ :=
    characteristic_basin_antiquadratic_cover.analytic_chart_of_injOn hU hΦd hΦi
  let A := R + 1
  let ρ : ℝ → ℂ := fun x => e.symm (x : ℂ)
  have htarget {x : ℝ} (hx : A ≤ x) : (x : ℂ) ∈ e.target := by
    rw [het]
    exact hR (x : ℂ) (by simpa only [Complex.ofReal_re] using
      (show R < x by dsimp [A] at hx; linarith))
  have hρU {x : ℝ} (hx : A ≤ x) : ρ x ∈ U :=
    hes ▸ e.map_target (htarget hx)
  have hρΦ {x : ℝ} (hx : A ≤ x) : Φ (ρ x) = (x : ℂ) := by
    rw [← hef]
    exact e.right_inv (htarget hx)
  have hρc : ContinuousOn ρ (Ici A) :=
    e.symm.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => htarget hx)
  have hρi : InjOn ρ (Ici A) := by
    intro x hx y hy hxy
    apply Complex.ofReal_injective
    rw [← hρΦ hx, ← hρΦ hy, hxy]
  have hzU : z ∉ U := by
    intro h
    have he := congrArg Complex.re (hΦeq z h)
    rw [hz] at he
    simp only [Complex.add_re, Complex.conj_re] at he
    norm_num at he
  have hstep {x : ℝ} (hx : A ≤ x) :
      (Tantibar c)^[5] (ρ x) = ρ (x + 1 / 2) := by
    apply hΦi (hm (hρU hx)) (hρU (by linarith))
    rw [hΦeq _ (hρU hx), hρΦ hx, hρΦ (by linarith)]
    simp
  have hfull {x : ℝ} (hx : A ≤ x) :
      (parabolic_characteristic_component_properties.returnMap c) (ρ x) = ρ (x + 1) := by
    change (Tantibar c)^[5 + 5] (ρ x) = _
    rw [Function.iterate_add_apply, hstep hx, hstep (by linarith)]
    congr 1
    ring
  have hUbasin : U ⊆ interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z) := by
    apply hU.subset_interior_iff.mpr
    intro w hw
    rw [parabolic_characteristic_component_properties.basin_returnMap]
    exact hconv w hw
  have hcompact : IsCompact (ρ '' Icc A (A + 1)) :=
    isCompact_Icc.image_of_continuousOn (hρc.mono Icc_subset_Ici_self)
  have hsub : ρ '' Icc A (A + 1) ⊆ interior
      (parabolic_characteristic_component_properties.basin
        (parabolic_characteristic_component_properties.returnMap c) z) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hUbasin (hρU hx.1)
  refine ⟨A, ρ, hρc, hρi, fun _ hx => hρU hx,
    fun _ hx h => hzU (h ▸ hρU hx), fun _ hx => hstep hx, ?_⟩
  exact tendsto_ray_of_uniform_iterates (fun _ hx => (hfull hx).symm)
    (parabolic_characteristic_component_attachment.return_iterates_uniformOn_compact
      c z hcompact hsub)

end Submission.Obl.parabolic_point_separates_basin_from_equator
