import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Bounded

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_parabolic_basin_boettcher

/-- The finite escaping basin. -/
def Escapes (c w : ℂ) : Prop := ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M

/-- The basin in the reciprocal coordinate, including infinity as zero. -/
def reciprocalBasin (c : ℂ) : Set ℂ :=
  {u | u = 0 ∨ (u ≠ 0 ∧ Escapes c u⁻¹)}

lemma escapes_apply_iff (c w : ℂ) : Escapes c (Tantibar c w) ↔ Escapes c w := by
  unfold Escapes
  apply not_congr
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max ‖w‖ M, ?_⟩
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply]
      exact (hM n).trans (le_max_right _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => by simpa only [← Function.iterate_succ_apply] using hM (n + 1)⟩

lemma escapes_iterate_iff (c w : ℂ) (n : ℕ) :
    Escapes c ((Tantibar c)^[n] w) ↔ Escapes c w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', escapes_apply_iff, ih]

lemma escapes_iff_exists_large (c w : ℂ) :
    Escapes c w ↔ ∃ n : ℕ, ‖c‖ + 3 < ‖(Tantibar c)^[n] w‖ := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h ⟨‖c‖ + 3, hn⟩
  · rintro ⟨n, hn⟩ ⟨M, hM⟩
    obtain ⟨k : ℕ, hk⟩ := exists_nat_gt M
    have h := parabolic_characteristic_component_properties.linear_escape
      (show ‖c‖ + 2 ≤ ‖(Tantibar c)^[n] w‖ by linarith) k
    rw [← Function.iterate_add_apply] at h
    have := hM (k + n)
    nlinarith [norm_nonneg ((Tantibar c)^[n] w)]

lemma norm_large_of_norm_large {c w : ℂ} (hw : ‖c‖ + 3 < ‖w‖) :
    ‖c‖ + 3 < ‖Tantibar c w‖ := by
  have := parabolic_characteristic_component_properties.escape_step
    (show ‖c‖ + 2 ≤ ‖w‖ by linarith)
  linarith

lemma not_escapes_zero {c : ℂ} (hc : c ∈ Mandelbar) : ¬ Escapes c 0 := by
  exact fun h => h hc

lemma not_escapes_parameter {c : ℂ} (hc : c ∈ Mandelbar) : ¬ Escapes c c := by
  intro h
  apply not_escapes_zero hc
  apply (escapes_apply_iff c 0).mp
  simpa [Tantibar] using h

lemma escapes_ne_zero {c w : ℂ} (hc : c ∈ Mandelbar) (hw : Escapes c w) : w ≠ 0 := by
  rintro rfl
  exact not_escapes_zero hc hw

lemma zero_mem_reciprocalBasin (c : ℂ) : 0 ∈ reciprocalBasin c := Or.inl rfl

lemma inv_mem_reciprocalBasin_iff {c w : ℂ} (hw : w ≠ 0) :
    w⁻¹ ∈ reciprocalBasin c ↔ Escapes c w := by
  simp [reciprocalBasin, hw]

lemma reciprocalBasin_ne_univ {c : ℂ} (hc : c ∈ Mandelbar) (hcn : c ≠ 0) :
    reciprocalBasin c ≠ univ := by
  intro he
  have h : c⁻¹ ∈ reciprocalBasin c := he.symm ▸ mem_univ _
  exact not_escapes_parameter hc ((inv_mem_reciprocalBasin_iff hcn).mp h)

lemma reciprocalBasin_omits_pole {c : ℂ} (hc : c ∈ Mandelbar) :
    ∀ u ∈ reciprocalBasin c, 1 - c * u ≠ 0 := by
  intro u hu he
  have hcu : c * u = 1 := sub_eq_zero.mp he |>.symm
  have hcn : c ≠ 0 := by intro h; simp [h] at hcu
  have hu' : u = c⁻¹ := by
    apply mul_left_cancel₀ hcn
    rw [hcu, mul_inv_cancel₀ hcn]
  rw [hu'] at hu
  exact not_escapes_parameter hc ((inv_mem_reciprocalBasin_iff hcn).mp hu)

/-- Boundedness needs only the convergence hypothesis among the parabolic data. -/
lemma mem_mandelbar_of_fifth_tendsto {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    c ∈ Mandelbar := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) ht)
  by_contra hc
  have hesc : Escapes c c := by
    have : Escapes c 0 := hc
    simpa [Tantibar] using (escapes_apply_iff c 0).mpr this
  obtain ⟨n, hn⟩ := (escapes_iff_exists_large c c).mp hesc
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (M + n)
  have hnk : n ≤ 5 * k := by
    have hMn : 0 ≤ M := (norm_nonneg c).trans (by simpa using hM c ⟨0, rfl⟩)
    have : (n : ℝ) < k := by linarith
    have : n < k := by exact_mod_cast this
    omega
  have hg := parabolic_characteristic_component_properties.linear_escape
    (show ‖c‖ + 2 ≤ ‖(Tantibar c)^[n] c‖ by linarith) (5 * k - n)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnk] at hg
  have hb := hM _ (mem_range_self (f := fun n : ℕ => (Tantibar c)^[5 * n] c) k)
  rw [Nat.cast_sub hnk, Nat.cast_mul, Nat.cast_ofNat] at hg
  nlinarith [norm_nonneg ((Tantibar c)^[n] c), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

end Submission.Obl.root_parabolic_basin_boettcher
