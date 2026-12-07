import Submission.Port.RealIrreducible
import Submission.Obl.root_repelling_loop_nonzero_height_band.Orbit
import Submission.Obl.normalized_fatou_coordinates_five.Poly

open Complex Set Function Filter Topology
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_repelling_loop_nonzero_height_band

theorem isOpen_leftHalfPlane (R : ℝ) : IsOpen {ξ : ℂ | ξ.re < -R} :=
  isOpen_lt Complex.continuous_re continuous_const

theorem isPreconnected_leftHalfPlane (R : ℝ) :
    IsPreconnected {ξ : ℂ | ξ.re < -R} := by
  have hlin : IsLinearMap ℝ Complex.re :=
    ⟨fun x y => Complex.add_re x y, fun a x => by simp⟩
  exact (convex_halfSpace_lt hlin (-R)).isPreconnected

/-- Applying the normalized half-return twice gives the unit translation on a
smaller half-plane. -/
theorem repelling_translation_far {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 2) :
    (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
  have hξ' : ξ.re < -R - 1 := by linarith
  have hh : (conj ξ + 1 / 2).re < -R - 1 := by
    simp only [add_re, conj_re, div_ofNat_re, one_re]
    linarith
  rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, hhalf ξ hξ',
    hhalf (conj ξ + 1 / 2) hh]
  congr 1
  simp only [map_add, conj_conj, map_div₀, map_one, map_ofNat]
  ring

/-- The identity theorem removes the extra margin from the holomorphic
second-return equation. -/
theorem repelling_translation {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R - 1) :
    (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
  let U : Set ℂ := {u | u.re < -(R + 1)}
  have hU : IsOpen U := isOpen_leftHalfPlane (R + 1)
  have hUc : IsPreconnected U := isPreconnected_leftHalfPlane (R + 1)
  obtain ⟨Q, hQ⟩ := normalized_fatou_coordinates_five.exists_Q c
  have hFd : Differentiable ℂ ((Tantibar c)^[10]) := by
    rw [normalized_fatou_coordinates_five.iterate_ten_eq hQ]
    exact Polynomial.differentiable _
  have hleft : AnalyticOnNhd ℂ (fun u => (Tantibar c)^[10] (Ψ u)) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact hFd.differentiableOn.comp (hd.mono (fun u hu => by
      change u.re < -(R + 1) at hu
      change u.re < -R
      linarith)) (mapsTo_univ _ _)
  have hright : AnalyticOnNhd ℂ (fun u => Ψ (u + 1)) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    refine hd.comp (differentiableOn_id.add_const 1) ?_
    intro u hu
    simp only [U, mem_ofPred_eq] at hu ⊢
    simp only [add_re, one_re]
    linarith
  let u₀ : ℂ := ((-R - 3 : ℝ) : ℂ)
  have hu₀ : u₀ ∈ U := by
    simp only [u₀, U, mem_ofPred_eq, ofReal_re]
    linarith
  have hevent : (fun u => (Tantibar c)^[10] (Ψ u)) =ᶠ[𝓝 u₀]
      (fun u => Ψ (u + 1)) := by
    have hopen : IsOpen {u : ℂ | u.re < -R - 2} :=
      isOpen_lt continuous_re continuous_const
    have hmem : u₀ ∈ {u : ℂ | u.re < -R - 2} := by
      simp only [u₀, mem_ofPred_eq, ofReal_re]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with u hu
    exact repelling_translation_far hhalf hu
  exact hleft.eqOn_of_preconnected_of_eventuallyEq hright hUc hu₀ hevent
    (show ξ ∈ U by dsimp [U]; linarith)

/-- Moving one unit to the left preserves escape. -/
theorem repelling_sub_one_mem_filledJulia_iff {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    {ξ : ℂ} (hξ : ξ.re < -R) :
    Ψ (ξ - 1) ∈ filledJulia c ↔ Ψ ξ ∈ filledJulia c := by
  have hsub : (ξ - 1).re < -R - 1 := by
    simp only [sub_re, one_re]
    linarith
  have heq := repelling_translation hd hhalf hsub
  rw [sub_add_cancel] at heq
  rw [← heq, iterate_mem_filledJulia_iff]

/-- The normalized antiholomorphic half-return reflects the escaping heights. -/
theorem escapingHeight_neg {c : ℂ} {Ψ : ℂ → ℂ} {R t : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (ht : EscapingHeight c Ψ R t) : EscapingHeight c Ψ R (-t) := by
  obtain ⟨ξ, hξ, him, hesc⟩ := ht
  have hsub : (ξ - 1).re < -R - 1 := by
    simp only [sub_re, one_re]
    linarith
  refine ⟨conj (ξ - 1) + 1 / 2, ?_, ?_, ?_⟩
  · simp only [add_re, conj_re, sub_re, one_re, div_ofNat_re]
    linarith
  · simp [him]
  · rw [← hhalf (ξ - 1) hsub, iterate_mem_filledJulia_iff]
    exact fun h => hesc ((repelling_sub_one_mem_filledJulia_iff hd hhalf hξ).mp h)

end Submission.Obl.root_repelling_loop_nonzero_height_band
