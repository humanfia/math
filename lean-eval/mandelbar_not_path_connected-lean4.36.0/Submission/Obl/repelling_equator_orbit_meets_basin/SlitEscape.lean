import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.SlitInverse

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_basin_jordan_boundary

/-- A translated real curve with a left endpoint cannot return to a compact part
of a common domain for all its shrinking inverse branches. -/
lemma real_curve_escapes_compacts_of_inverse_shrinking
    {c z : ℂ} {E : ℝ → ℂ} {D : Set ℂ}
    (hEc : Continuous E) (hleft : Tendsto E atBot (𝓝 z))
    (haway : ∀ t : ℝ, E t ≠ z)
    (hDo : IsOpen D) (hDc : IsPreconnected D) (hDb : Bornology.IsBounded D)
    (houtside : (D ∩ (filledJulia c)ᶜ).Nonempty) (hE0 : E 0 ∈ D)
    (hinverse : ∀ n : ℕ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      (∀ w ∈ D, (Tantibar c)^[10 * n] (g w) = w) ∧
      ∀ t : ℝ, g (E t) = E (t - n))
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∀ᶠ t : ℝ in atTop, E t ∉ K := by
  have hA : IsCompact (E '' Icc 0 1) := isCompact_Icc.image hEc
  have hzA : z ∉ E '' Icc 0 1 := by
    rintro ⟨t, _, ht⟩
    exact haway t ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA.isClosed.isOpen_compl z hzA
  have hdist (t : ℝ) (ht : t ∈ Icc 0 1) : ε ≤ dist (E t) z := by
    by_contra hn
    exact hball (mem_ball.mpr (lt_of_not_ge hn)) (mem_image_of_mem E ht)
  have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hl := ((hleft.comp hneg).dist (tendsto_const_nhds (x := z))).eventually
    (eventually_lt_nhds (show dist z z < ε / 2 by simpa using half_pos hε))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hl
  obtain ⟨N₁, hN₁⟩ := inverse_branches_uniformly_shrink hDo hDc hDb houtside
    (hK.insert (E 0)) (by
      intro w hw
      rcases mem_insert_iff.mp hw with rfl | hw
      · exact hE0
      · exact hKD hw) (half_pos hε)
  refine eventually_atTop.mpr ⟨((max N₀ N₁ : ℕ) : ℝ) + 1, fun t ht htK => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  let n := Nat.floor t
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht0
  have htn : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hn : max N₀ N₁ ≤ n := by
    exact_mod_cast (show ((max N₀ N₁ : ℕ) : ℝ) ≤ (n : ℝ) by linarith)
  obtain ⟨g, hgd, hgi, hgt⟩ := hinverse n
  have hs := hN₁ (5 * n) (by omega) g hgd (by
    intro w hw
    simpa only [show 2 * (5 * n) = 10 * n by omega] using hgi w hw)
    (E t) (mem_insert_of_mem _ htK) (E 0) (mem_insert _ _)
  rw [hgt, hgt, zero_sub] at hs
  have hnsmall : dist (E (-(n : ℝ))) z < ε / 2 :=
    hN₀ n ((le_max_left _ _).trans hn)
  have hfar := hdist (t - n) ⟨by linarith, by linarith⟩
  have htri := dist_triangle (E (t - n)) (E (-(n : ℝ))) z
  linarith

end Submission.Obl.repelling_equator_orbit_meets_basin
