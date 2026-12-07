import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.RealRayAngles

/-! A fixed point of the antiholomorphic quadratic has at most two landing rays. -/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open root_essential_loop_component_classification
open basin_graph_saturation_local_equations

lemma real_landing_at_fixed_eq_third {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hB : BoettcherHyp c b) (hp : Tantibar c p = p)
    (hfin : (anglesAt b p).Finite)
    (h0 : ∀ θ : ℝ, RayLands b θ p → (0 : ℂ) ∉ rayCl b p θ)
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) (hland : RayLands b θ p) :
    θ = 0 ∨ θ = 1 / 3 ∨ θ = 2 / 3 := by
  have hinv := real_landing_action_involutive hB hp hfin h0 θ hθ hland
  obtain ⟨k, hk⟩ := realRayAction_lift θ
  obtain ⟨l, hl⟩ := realRayAction_lift (realRayAction θ)
  rw [hinv] at hl
  have hthree : (3 : ℝ) * θ = ((2 * k - l : ℤ) : ℝ) := by push_cast; linarith
  have hm0 : (0 : ℝ) ≤ ((2 * k - l : ℤ) : ℝ) := by linarith [hθ.1]
  have hm3 : ((2 * k - l : ℤ) : ℝ) < 3 := by linarith [hθ.2]
  have hm0i : 0 ≤ 2 * k - l := by exact_mod_cast hm0
  have hm3i : 2 * k - l < 3 := by exact_mod_cast hm3
  have hm : 2 * k - l = 0 ∨ 2 * k - l = 1 ∨ 2 * k - l = 2 := by omega
  rcases hm with hm | hm | hm
  · rw [hm] at hthree
    exact Or.inl (by norm_num at hthree; linarith)
  · rw [hm] at hthree
    exact Or.inr (Or.inl (by norm_num at hthree; linarith))
  · rw [hm] at hthree
    exact Or.inr (Or.inr (by norm_num at hthree; linarith))

lemma real_landing_at_fixed_at_most_two {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hB : BoettcherHyp c b) (hp : Tantibar c p = p)
    (hfin : (anglesAt b p).Finite)
    (h0 : ∀ θ : ℝ, RayLands b θ p → (0 : ℂ) ∉ rayCl b p θ) :
    ∃ α β : ℝ, ∀ θ : ℝ, θ ∈ Ico (0 : ℝ) 1 → RayLands b θ p → θ = α ∨ θ = β := by
  have hnot : ¬(RayLands b 0 p ∧ RayLands b (1 / 3) p ∧ RayLands b (2 / 3) p) := by
    rintro ⟨ha, hb, hc⟩
    have h := landing_three_has_long_gap hB ha hb hc (by norm_num) (by norm_num)
      (by norm_num) (h0 _ ha) (h0 _ hb) (h0 _ hc)
    norm_num at h
  by_cases ha : RayLands b 0 p
  · by_cases hb : RayLands b (1 / 3) p
    · refine ⟨0, 1 / 3, ?_⟩
      intro θ hθ hland
      rcases real_landing_at_fixed_eq_third hB hp hfin h0 hθ hland with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hnot ⟨ha, hb, h ▸ hland⟩).elim
    · refine ⟨0, 2 / 3, ?_⟩
      intro θ hθ hland
      rcases real_landing_at_fixed_eq_third hB hp hfin h0 hθ hland with h | h | h
      · exact Or.inl h
      · exact (hb (h ▸ hland)).elim
      · exact Or.inr h
  · refine ⟨1 / 3, 2 / 3, ?_⟩
    intro θ hθ hland
    rcases real_landing_at_fixed_eq_third hB hp hfin h0 hθ hland with h | h | h
    · exact (ha (h ▸ hland)).elim
    · exact Or.inl h
    · exact Or.inr h

lemma zero_off_rays_at_fixed {c z p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hData : DataHyp c z) (hB : BoettcherHyp c b) (hp : Tantibar c p = p)
    (θ : ℝ) : (0 : ℂ) ∉ rayCl b p θ := by
  have hp0 : p ≠ 0 := by
    intro hp0
    have hc0 : c = 0 := by simpa [Tantibar, hp0] using hp
    have hbad := hData.2.1 (a₁ := 0) (a₂ := 1) (by simp [hc0, Tantibar])
    norm_num at hbad
  rintro (heq | ⟨ρ, hρ, heq⟩)
  · exact hp0 heq.symm
  · apply Bpt_not_mem_Kset hB hρ θ
    rw [← heq]
    exact zero_mem_Kset hData

lemma fixed_point_real_rays_at_most_two {c z p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hData : DataHyp c z) (hb : IsBoettcher c b) (hp : Tantibar c p = p) :
    ∃ α β : ℝ, ∀ θ : ℝ, θ ∈ Ico (0 : ℝ) 1 → RayLands b θ p → θ = α ∨ θ = β := by
  obtain ⟨hns, hi, hz, hper, hd1, hd2, ht⟩ := hData
  have hB := boettcherHyp_of_isBoettcher hb
  apply real_landing_at_fixed_at_most_two hB hp
    (finite_angles_at_tantibar_fixed hi hz hper hd1 hd2 ht hb hp).1
  intro θ _
  exact zero_off_rays_at_fixed ⟨hns, hi, hz, hper, hd1, hd2, ht⟩ hB hp θ

end Submission.Obl.repelling_equator_orbit_meets_basin
