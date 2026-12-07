import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.BypassExistence
import Submission.Obl.repelling_equator_orbit_meets_basin.PhaseOverlap
import Submission.Obl.equator_julia_point_separates_forward_image.Assembly

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- Separation and accumulating Fatou-free cut points suffice for the exact
return phase. The interior intersection, orbit classification and preparabolic
bypass are constructed in the proof. -/
lemma orbit_meets_basin_of_separation_and_accumulation {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hb : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ,
      ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (hsep : ∀ C : Set ℂ, C ⊆ filledJulia c → IsPreconnected C →
      (∃ w ∈ C, w ∈ connectedComponentIn (interior (basin (returnMap c) z)) c) →
      (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C)
    (hacc : ∀ X : ℝ, ∃ q < X, ∃ᶠ y : ℝ in 𝓝[≠] q,
      y < -R - 1 ∧ ∀ v ∈ interior (filledJulia c),
        Ψ (y : ℂ) ∉ closure (connectedComponentIn (interior (filledJulia c)) v)) :
    ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈
      connectedComponentIn (interior
        {w : ℂ | Tendsto (fun k : ℕ => (Tantibar c)^[10 * k] w) atTop (𝓝 z)}) c := by
  classical
  by_contra hnone
  obtain ⟨m, A, B, d, D, hA, hB, hd, hland, hne, hDc, hD, hDK, hzD, hBD, hdD⟩ :=
    even_preparabolic_bypass_of_no_tenth_return hi hz hper hd1 hd2 ht hΨ hiΨ he hΨt hb hsep hnone
  have hlc := locallyConnected_filledJulia hi hz hper hd1 hd2 ht
  have hreal_limit : Tendsto (fun s : ℝ => Ψ (s : ℂ)) atBot (𝓝 z) := by
    apply (repellingContinuation_left_limit he hΨt).congr'
    filter_upwards [eventually_lt_atBot (-R - 2)] with s hs
    exact repellingContinuation_of_left he hs
  let P : ℝ → Prop := fun y => y < -R - 1 ∧ ∀ v ∈ interior (filledJulia c),
    Ψ (y : ℂ) ∉ closure (connectedComponentIn (interior (filledJulia c)) v)
  have hcut : ∀ y < -R - 1, P y → ∀ C : Set ℂ, C ⊆ filledJulia c →
      IsPreconnected C → z ∈ C → Ψ ((y + 1 : ℝ) : ℂ) ∈ C → Ψ (y : ℂ) ∈ C := by
    intro y hy hPy C hCK hCc hzC hyC
    let : LocallyConnectedSpace (equator_julia_point_separates_forward_image.filled c) := hlc
    exact equator_julia_point_separates_forward_image.equator_separates_of_locallyConnected
      hΨ hiΨ hΨt hb (by linarith : y < y + 1) (by linarith : y + 1 < -R)
      hPy.2 hCK hCc hzC hyC
  exact hnone (orbit_meets_basin_of_even_preparabolic_bypass hi hz hper hd1 hd2 ht hΨ hiΨ he
    hreal_limit hb hA hB hland hne hD hDc hDK hzD hBD
    hd hdD hcut hacc)

end Submission.Obl.repelling_equator_orbit_meets_basin
