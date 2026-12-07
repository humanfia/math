/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/Cap/MixedTails.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

/-
Adapted from this LOT tree, obligation o060, session x0227, branch x0227
at 0abdbddab500b086a8267953388e4c58a7640168, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/MixedTails.lean.
The shared atom, synthesis, scale and moving-window modules are imported from
accepted o110; only the cap-localization helpers are adapted here.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.CellCount

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap

open Submission.Obl.br3_packet_preliminary_rate

open Finset

/-- The scale-ratio loss in a quadratic count cancels against mixed-entry
normalization once the excluded spatial distance is measured at the larger scale. -/
theorem mixed_decay_tail_le {ι : Type*} (S : Finset ι) (d : ι → ℝ) (z : ι → ℂ)
    (P : ι → Prop) [DecidablePred P] {q T D L : ℝ}
    (hq : 1 ≤ q) (hT : 1 ≤ T) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hd : ∀ i ∈ S, 0 ≤ d i) (N : ℕ)
    (hcount : ∀ r : ℝ, 1 ≤ r →
      ((S.filter (fun i => d i ≤ r)).card : ℝ) ≤ (L * q ^ 2) * r ^ 2)
    (hbound : ∀ i ∈ S, ‖z i‖ ≤ (D / q) * (1 / (1 + d i) ^ (N + 3)))
    (hfar : ∀ i ∈ S, ¬P i → T * q ≤ d i) :
    ∑ i ∈ S, ‖if P i then (0 : ℂ) else z i‖ ≤ 8 * D * L / T ^ (N + 1) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hTq : 1 ≤ T * q := by nlinarith
  have hpoint (i : ι) (hi : i ∈ S) :
      ‖if P i then (0 : ℂ) else z i‖ ≤
        if T * q ≤ d i then (D / q) * (1 / (1 + d i) ^ (N + 3)) else 0 := by
    by_cases hp : P i
    · simp only [hp, ite_true, norm_zero]
      have := hd i hi
      split_ifs <;> positivity
    · simpa only [hp, ite_false, hfar i hi hp, ite_true] using hbound i hi
  have hb := br3_restricted_root_packet_bounds.sum_one_add_inv_pow_tail_le S d
    (K := L * q ^ 2) (by positivity) hTq hcount N
  calc
    _ ≤ ∑ i ∈ S, if T * q ≤ d i then (D / q) * (1 / (1 + d i) ^ (N + 3)) else 0 :=
      sum_le_sum hpoint
    _ = (D / q) * ∑ i ∈ S.filter (fun i => T * q ≤ d i),
        1 / (1 + d i) ^ (N + 3) := by
      simp only [sum_filter, mul_sum]
      apply sum_congr rfl
      intro i hi
      split_ifs <;> simp
    _ ≤ (D / q) * (8 * (L * q ^ 2) / (T * q) ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (8 * D * L / T ^ (N + 1)) * (q / q ^ (N + 1)) := by
      rw [mul_pow]
      field_simp <;> ring
    _ ≤ 8 * D * L / T ^ (N + 1) :=
      mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (le_self_pow₀ hq (by omega)))

theorem mixed_cross_tail_le {ι : Type*} [Fintype ι]
    (S : Finset ι) (d : ι → ℝ) (z : ι → ℂ) (P : ι → Prop) [DecidablePred P]
    {q T D L : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hd : ∀ i ∈ S, 0 ≤ d i) (N : ℕ)
    (hcount : ∀ r : ℝ, 1 ≤ r →
      ((S.filter (fun i => d i ≤ r)).card : ℝ) ≤ (L * q ^ 2) * r ^ 2)
    (hbound : ∀ i ∈ S, ‖z i‖ ≤ (D / q) * (1 / (1 + d i) ^ (N + 3)))
    (hfar : ∀ i ∈ S, ¬P i → T * q ≤ d i)
    (hzero : ∀ i ∉ S, z i = 0) :
    ∑ i, ‖if P i then (0 : ℂ) else z i‖ ≤ 8 * D * L / T ^ (N + 1) := by
  classical
  have hsum : (∑ i, ‖if P i then (0 : ℂ) else z i‖) =
      ∑ i ∈ S, ‖if P i then (0 : ℂ) else z i‖ := by
    apply (sum_subset (subset_univ S) _).symm
    intro i hi hn
    simp [hzero i hn]
  rw [hsum]
  exact mixed_decay_tail_le S d z P hq hT hD hL hd N hcount hbound hfar

/-- Natural anisotropic test sites have a quadratic count at any larger
spatial radius, with the explicit squared scale ratio. -/
theorem anisotropic_quadratic_count {ι κ : Type*} [Fintype κ]
    (F : Finset ι) (V X : ι → Plane) (col : ι → κ)
    {ρ δ s K : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hs : 0 < s)
    (hδs : δ ≤ s) (hK : 0 ≤ K)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ δ ≤ ‖X i - X j‖)
    (v x : Plane) (hV : ∀ i ∈ F, ‖V i - v‖ ≤ K * ρ) :
    ∀ r : ℝ, 1 ≤ r →
      ((F.filter (fun i => ‖X i - x‖ / s ≤ r)).card : ℝ) ≤
        (Fintype.card κ * (100 * (8 * K + 2) ^ 2 * (s / δ) ^ 2)) * r ^ 2 := by
  classical
  intro r hr
  let S := F.filter (fun i => ‖X i - x‖ / s ≤ r)
  have hq : 1 ≤ s / δ := (one_le_div hδ).mpr hδs
  have hRq : 1 ≤ r * (s / δ) := by nlinarith
  have hc := colored_phase_space_count_le S V X col hρ hδ hK
    (by positivity : 0 ≤ r * s / δ)
    (fun i hi j hj hij hcol => hsep i (mem_filter.mp hi).1
      j (mem_filter.mp hj).1 hij hcol)
    v x (fun i hi => hV i (mem_filter.mp hi).1)
    (fun i hi => by
      have hh := (div_le_iff₀ hs).mp (mem_filter.mp hi).2
      convert hh using 1 <;> field_simp)
  have heq : r * s / δ = r * (s / δ) := by ring
  rw [heq] at hc
  have h10 : 8 * (r * (s / δ)) + 2 ≤ 10 * r * (s / δ) := by nlinarith
  apply hc.trans
  calc
    _ ≤ Fintype.card κ * ((8 * K + 2) ^ 2 * (10 * r * (s / δ)) ^ 2) := by
      gcongr
    _ = _ := by ring

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap
