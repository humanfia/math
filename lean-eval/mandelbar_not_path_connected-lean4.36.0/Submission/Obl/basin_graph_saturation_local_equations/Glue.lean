import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Extension

/-!
# Gluing the local extensions near the Julia set

The local extensions of the Böttcher conjugacy `Ψ = b'⁻¹ (θ b)` across the Julia set agree on
overlaps: two of them coincide on the escaping points of a small disc centred at a point of the
Julia set, and the identity theorem applies. They glue to a single function `Φ`, equal to `Ψ` on
the escaping set and holomorphic on a uniform neighbourhood of the Julia set.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia criticalTail markedCycle)

/-- A point of the Julia set is a limit of escaping points. -/
lemma exists_escapes_mem_ball {c x : ℂ} (hx : x ∈ frontier (filledJulia c)) {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ ball x r, Escapes c v := by
  have hcl : x ∈ closure (filledJulia c)ᶜ := by
    rw [closure_compl]
    exact hx.2
  obtain ⟨v, hvK, hv⟩ := Metric.mem_closure_iff.mp hcl r hr
  refine ⟨v, by rw [mem_ball, dist_comm]; exact hv, ?_⟩
  by_contra hne
  exact hvK (mem_filledJulia_iff.mpr hne)

/-- Two holomorphic functions on a disc centred at a point of the Julia set that agree at the
escaping points of the disc agree on the disc. -/
lemma eqOn_ball_of_eq_escapes {c x : ℂ} (hx : x ∈ frontier (filledJulia c)) {r : ℝ} (hr : 0 < r)
    (hesc : IsOpen {w : ℂ | Escapes c w}) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball x r)) (hg : DifferentiableOn ℂ g (ball x r))
    (hfg : ∀ v ∈ ball x r, Escapes c v → f v = g v) : EqOn f g (ball x r) := by
  obtain ⟨v₀, hv₀, hv₀e⟩ := exists_escapes_mem_ball hx hr
  have hev : f =ᶠ[𝓝 v₀] g := by
    filter_upwards [(isOpen_ball.inter hesc).mem_nhds ⟨hv₀, hv₀e⟩] with v hv
    exact hfg v hv.1 hv.2
  exact (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_ball) (convex_ball x r).isPreconnected hv₀ hev

variable {c c' : ℂ} {b b' : OpenPartialHomeomorph ℂ ℂ} {θ : ℂ}

/-- **Gluing.** Local holomorphic extensions of radius `ρ` at every point of the Julia set give
one function, equal to `Ψ` on the escaping set and holomorphic on every disc of radius `ρ / 4`
centred on the Julia set. -/
theorem exists_glued_extension (hb : IsBoettcher c b) {Ψ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hext : ∀ x ∈ frontier (filledJulia c), ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball x ρ) ∧
      ∀ v ∈ ball x ρ, Escapes c v → h v = Ψ v) :
    ∃ Φ : ℂ → ℂ, (∀ v, Escapes c v → Φ v = Ψ v) ∧
      ∀ x ∈ frontier (filledJulia c), DifferentiableOn ℂ Φ (ball x (ρ / 4)) := by
  classical
  choose! h hhd hhΨ using hext
  have hesc := hb.isOpen_escapes
  -- compatibility on overlaps
  have hcompat : ∀ x ∈ frontier (filledJulia c), ∀ x' ∈ frontier (filledJulia c),
      ∀ v ∈ ball x (ρ / 4), v ∈ ball x' (ρ / 4) → h x v = h x' v := by
    intro x hx x' hx' v hv hv'
    have hxx' : dist x x' < ρ / 2 := by
      have := dist_triangle x v x'
      rw [mem_ball] at hv hv'
      rw [dist_comm] at hv
      linarith
    have hsub : ball x (ρ / 4) ⊆ ball x' ρ := by
      intro u hu
      rw [mem_ball] at hu ⊢
      have := dist_triangle u x x'
      linarith
    have hsub' : ball x (ρ / 4) ⊆ ball x ρ := ball_subset_ball (by linarith)
    have heq := eqOn_ball_of_eq_escapes hx (by positivity : 0 < ρ / 4) hesc
      ((hhd x hx).mono hsub') ((hhd x' hx').mono hsub)
      (fun u hu hue => (hhΨ x hx u (hsub' hu) hue).trans (hhΨ x' hx' u (hsub hu) hue).symm)
    exact heq hv
  let Φ : ℂ → ℂ := fun v =>
    if Escapes c v then Ψ v
    else if hv : ∃ x ∈ frontier (filledJulia c), v ∈ ball x (ρ / 4) then h hv.choose v else 0
  refine ⟨Φ, fun v hv => by simp only [Φ, if_pos hv], fun x hx => ?_⟩
  have heqOn : EqOn Φ (h x) (ball x (ρ / 4)) := by
    intro v hv
    by_cases hve : Escapes c v
    · simp only [Φ, if_pos hve]
      exact (hhΨ x hx v (ball_subset_ball (by linarith) hv) hve).symm
    · have hex : ∃ x ∈ frontier (filledJulia c), v ∈ ball x (ρ / 4) := ⟨x, hx, hv⟩
      simp only [Φ, if_neg hve, dif_pos hex]
      exact hcompat _ hex.choose_spec.1 x hx v hex.choose_spec.2 hv
  exact ((hhd x hx).mono (ball_subset_ball (by linarith))).congr heqOn

end Submission.Obl.basin_graph_saturation_local_equations
