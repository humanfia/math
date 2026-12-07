import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicOddPeriod
import Submission.Obl.root_essential_loop_component_classification.Portrait

/-!
# The characteristic landing point cannot have period one

If it were fixed by the first iterate, the three orbit angles 101, 404 and
821 would land together. All gaps of this star are shorter than a half turn,
contradicting the critical-sector theorem from the accepted portrait library.
-/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

open Submission.Obl.root_essential_loop_component_classification

lemma bchart_boettcherHyp {c : ℂ} (hc : c ∈ Mandelbar) :
    BoettcherHyp c (bchart c) := bchart_bottcher hc

lemma rayLands_bchart_of_ray {c p : ℂ} {k : ℤ}
    (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p)) :
    RayLands (bchart c) ((k : ℝ) / 1023) p := by
  have h := tendsto_bpt_of_ray hl
  apply h.congr
  intro u
  unfold bpt Bpt rpt
  congr 1
  congr 1
  ring

lemma periodic_ray_landing_ne_zero {c p : ℂ} {k : ℤ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p))
    (hp : (Tantibar c)^[10] p = p) : p ≠ 0 := by
  intro he
  subst p
  have hd2 : HasDerivAt ((Tantibar c)^[2]) 0 0 := by
    rw [iterate_two_eq]
    convert (secondIterate c).hasDerivAt 0 using 1
    simp [derivative_secondIterate]
  have hd10 : HasDerivAt ((Tantibar c)^[10]) 0 0 := by
    have h := ((differentiable_iterate_two_mul c 4) ((Tantibar c)^[2] 0)).hasDerivAt.comp 0 hd2
    simpa only [mul_zero, ← Function.iterate_add] using h
  apply not_attracting_of_landing hc hl hp
  rw [hd10.deriv]
  norm_num

lemma characteristic_three_gap {x : ZMod 1023}
    (hx : x ∈ ({101, 404, 821} : Finset (ZMod 1023))) :
    ∃ y ∈ ({101, 404, 821} : Finset (ZMod 1023)),
      0 < (y - x).val ∧ (y - x).val ≤ 417 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨404, by decide, by decide⟩
  · exact ⟨821, by decide, by decide⟩
  · exact ⟨101, by decide, by decide⟩

lemma landing_star_has_long_gap {c p : ℂ} (hc : c ∈ Mandelbar)
    {L : Finset (ZMod 1023)} (hl : portrait_lands (bchart c) L p)
    (hL : L.Nonempty) (hp0 : p ≠ 0) : ∃ x ∈ L, 512 ≤ gap L x := by
  have hB := bchart_boettcherHyp hc
  have h0K : (0 : ℂ) ∈ Kset c :=
    (mem_filled_iff_green c 0).mpr ((mem_mandelbar_iff_green c).mp hc)
  have hcK : c ∈ Kset c := by
    have h := (iterate_mem_Kset_iff c 0 1).mpr h0K
    simpa [Tantibar] using h
  have hcp : c ≠ Tantibar c p := by
    intro he
    have he' : (starRingEnd ℂ p) ^ 2 = 0 := by
      unfold Tantibar at he
      linear_combination -he
    have hz := sq_eq_zero_iff.mp he'
    exact hp0 (by simpa using hz)
  have h0off := portrait_offStar_of_mem_Kset hB (L := L) h0K (Ne.symm hp0)
  obtain ⟨x, hx, hx0⟩ := portrait_exists_sec_eq_one hB hl hL h0off
  exact ⟨x, hx, portrait_long hB hl hx h0off hx0 hcK hcp⟩

theorem characteristic_landing_not_fixed {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p)) :
    Tantibar c p ≠ p := by
  obtain ⟨q, hq, hlq⟩ := (bchart_bottcher hc).ray_lands 371
  have hqp : q = p := tendsto_nhds_unique hlq hl
  subst q
  have hp0 := periodic_ray_landing_ne_zero hc hl hq
  intro hp
  have hB := bchart_boettcherHyp hc
  have hl0 : ∀ m ∈ ({371} : Finset (ZMod 1023)),
      RayLands (bchart c) ((m.val : ℝ) / 1023) p := by
    intro m hm
    simp only [Finset.mem_singleton] at hm
    subst m
    simpa only [show (371 : ZMod 1023).val = 371 from by decide,
      Nat.cast_ofNat, Int.cast_ofNat] using
      rayLands_bchart_of_ray hl
  have hiter (n : ℕ) : (Tantibar c)^[n] p = p := IsFixedPt.iterate hp n
  have hlands : portrait_lands (bchart c) ({101, 404, 821} : Finset (ZMod 1023)) p := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · have h := portrait_lands_lev hB hl0 3
      rw [hiter] at h
      exact h 101 (by norm_num [lev]; decide)
    · have h := portrait_lands_lev hB hl0 5
      rw [hiter] at h
      exact h 404 (by norm_num [lev]; decide)
    · have h := portrait_lands_lev hB hl0 4
      rw [hiter] at h
      exact h 821 (by norm_num [lev]; decide)
  obtain ⟨x, hx, hlong⟩ := landing_star_has_long_gap hc hlands (by simp) hp0
  obtain ⟨y, hy, hy0, hy417⟩ := characteristic_three_gap hx
  have hyarc : inOpenArc x (gap ({101, 404, 821} : Finset (ZMod 1023)) x) y :=
    ⟨hy0, by omega⟩
  exact not_mem_of_inOpenArc hx hyarc hy

theorem characteristic_common_exact_five {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hcommon : CharacteristicCommonLanding c) :
    (Tantibar c)^[5] p = p ∧ ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p := by
  have hp5 := (characteristic_common_iff_five hc hl).mp hcommon
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmin : minimalPeriod (Tantibar c) p = 5 :=
    minimalPeriod_eq_prime hp5 (characteristic_landing_not_fixed hc hl)
  refine ⟨hp5, ?_⟩
  intro n hn hn5 hfix
  have := (show IsPeriodicPt (Tantibar c) n p from hfix).minimalPeriod_le hn
  omega

/-- The common characteristic portrait supplies the exact period, root
separation and escaping access clauses. A neutral multiplier then equals one. -/
theorem characteristic_neutral_root_access {c p : ℂ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hcommon : CharacteristicCommonLanding c)
    (hneutral : ‖deriv ((Tantibar c)^[10]) p‖ = 1) :
    (Tantibar c)^[5] p = p ∧
      (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p) ∧
      deriv ((Tantibar c)^[10]) p = 1 ∧
      ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {p}) ∧
      Access c p (ray (bchart c) 371) := by
  obtain ⟨hp5, hexact⟩ := characteristic_common_exact_five hc hl hcommon
  exact ⟨hp5, hexact, characteristic_common_neutral_deriv_one hc hl hcommon hneutral,
    (characteristic_common_root hc hl hcommon).2,
    (bchart_bottcher hc).access_of_ray (by norm_num) hl⟩

end Submission.Obl.attachment_periodic_access_height
