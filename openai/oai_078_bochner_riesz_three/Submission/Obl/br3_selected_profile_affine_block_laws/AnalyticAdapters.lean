/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnalyticAdapters.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnalyticAdapters.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o103, branch x0379, commit 0d4e209c639bc053dd5d9470399f9563b10056cf.
Source: Submission/Obl/br3_critical_aspect_plane_certificate/Adapters.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticBasic

/-!
# Adapters between interface variants

Written by session x0379 (Mathlib only).
* `closureIneqs_of_three`: the capped closure inequality follows from the
  midpoint and robust left bounds by linear interpolation in the clock `v`.
* `ClockSetting.ofData`: a clock setting from sorted clocks, edges, capacities,
  a rate map and weights; the facts that the clock-zero rate sits at index `0`
  and the last rate at index `n-1` are derived.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate

open MeasureTheory Filter Topology Set

/-- Three closure bounds give the fourth (capped) one when `z ≤ 1`. -/
theorem closureIneqs_of_three {m s : ℝ} {a : Fin 4 → ℝ} (hm : 0 < m) (hz3 : a 3 ≤ 1)
    (h3 : ∀ x z B F : ℝ, x = a 0 → z = a 3 → B = (∑ j, a j) - 2 →
      F = (∑ j, certClock m j * a j) - m →
      (0 < x → z < 1 → 1 + s ≤ F - (1 + m) / 2 * B) ∧
      (0 < x → 1 + s ≤ F + (1 + m) * (1 - z)) ∧
      (z < 1 → 1 + s ≤ F - (1 + m) * B + (1 + m) * x)) :
    ClosureIneqs m s a := by
  intro x z B F hx hz' hB hF
  obtain ⟨h1, h2, h3⟩ := h3 x z B F hx hz' hB hF
  refine ⟨h1, h2, h3, fun hx0 hz1 v hv hv' => ?_⟩
  have A1 := h2 hx0
  have A2 := h1 hx0 hz1
  have hz1' : 0 ≤ 1 - z := by rw [hz']; linarith [hz3]
  set L := 1 + m with hL
  have hL0 : 0 < L := by linarith
  have hLv : 0 ≤ L - 2 * v := by linarith
  have key : 0 ≤ L * (F - v * B + (L - v) * (1 - z) - (1 + s)) := by
    have e : L * (F - v * B + (L - v) * (1 - z) - (1 + s)) =
        (L - 2 * v) * (F + L * (1 - z) - (1 + s)) + 2 * v * (F - L / 2 * B - (1 + s)) +
          v * (L * (1 - z)) := by ring
    rw [e]
    have t1 := mul_nonneg hLv (by linarith : 0 ≤ F + L * (1 - z) - (1 + s))
    have t2 := mul_nonneg (by linarith : 0 ≤ 2 * v) (by linarith : 0 ≤ F - L / 2 * B - (1 + s))
    have t3 := mul_nonneg hv (mul_nonneg hL0.le hz1')
    linarith
  have := (mul_nonneg_iff_of_pos_left hL0).mp key
  linarith

namespace ClockSetting

/-- Every value of `certClock` lies in `[0, 1+m]`. -/
theorem certClock_mem {m : ℝ} (hm : 0 < m) (j : Fin 4) :
    0 ≤ certClock m j ∧ certClock m j ≤ 1 + m := by
  fin_cases j <;> simp [certClock] <;> linarith

/-- A clock setting from explicit sorted data. -/
noncomputable abbrev ofData {m : ℝ} (hm : 0 < m) (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℝ)
    (hv : StrictMono v) (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (d : Fin (n + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (r : Fin 4 → Fin n) (w : Fin 4 → ℝ)
    (hw : ∀ j, 0 ≤ w j ∧ w j * d (r j).castSucc ≤ 1 ∧ v (r j) = certClock m j)
    (hsum : ∀ k, (∑ j : Fin 4, if r j = k then w j else 0) = 1)
    (hw0 : w 0 = 1) (hw3 : w 3 = 1) : ClockSetting m :=
  have hsurj : ∀ k, ∃ j, r j = k := by
    intro k
    by_contra h
    push Not at h
    have := hsum k
    simp [h] at this
  have hbounds : ∀ k, 0 ≤ v k ∧ v k ≤ 1 + m := by
    intro k
    obtain ⟨j, rfl⟩ := hsurj k
    rw [(hw j).2.2]
    exact certClock_mem hm j
  { n := n
    two_le := hn
    c := v
    mono := hv
    E := E
    E_lt := hE
    d := d
    d_nonneg := hd
    ι := r
    ω := w
    clock := fun j => (hw j).2.2
    weight_sum := by
      intro k
      rw [Finset.sum_filter]
      exact hsum k
    weight_nonneg := fun j => (hw j).1
    weight_cap := fun j => (hw j).2.1
    first := by
      by_contra h
      have hlt : (⟨0, by omega⟩ : Fin n) < r 0 := by
        rw [Fin.lt_def]; simp only; omega
      have h1 := hv hlt
      have h2 : v (r 0) = 0 := by rw [(hw 0).2.2]; simp [certClock]
      have h3 := (hbounds ⟨0, by omega⟩).1
      linarith
    first_weight := hw0
    last := by
      by_contra h
      have hr := (r 3).isLt
      have hlt : r 3 < (⟨n - 1, by omega⟩ : Fin n) := by
        rw [Fin.lt_def]; simp only; omega
      have h1 := hv hlt
      have h2 : v (r 3) = 1 + m := by rw [(hw 3).2.2]; simp [certClock]
      have h3 := (hbounds ⟨n - 1, by omega⟩).2
      linarith
    last_weight := hw3 }

end ClockSetting

end Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate
