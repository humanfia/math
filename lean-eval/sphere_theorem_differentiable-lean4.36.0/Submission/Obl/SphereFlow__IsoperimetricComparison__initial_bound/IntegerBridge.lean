import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Assembly

open Set
open scoped Manifold

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma endpoint_bound_of_integer_proximity {a q : ℝ} (n : ℤ)
    (h : |a - (n : ℝ)| ≤ q) : a ≤ q ∨ 1 - a ≤ q := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  by_cases hn : n ≤ 0
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    exact Or.inl (by linarith)
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact Or.inr (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Integer periods of a local area primitive suffice for the comparison.
No global area normalization is needed by this reduction. -/
theorem shortBoundaryEstimate_of_integer_proximity
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {k C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hshort : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      k * diskLength g F ^ 2 / (16 * Real.pi ^ 2) < ε →
      ∃ n : ℤ, |k * diskArea g F / (4 * Real.pi) - (n : ℝ)| ≤
        k * diskLength g F ^ 2 / (16 * Real.pi ^ 2) +
          C * (k * diskLength g F ^ 2 / (16 * Real.pi ^ 2)) ^ 2) :
    ShortBoundaryEstimate g k := by
  refine ⟨C, ε, hC, hε, ?_⟩
  intro F hF hs
  obtain ⟨n, hn⟩ := hshort F hF hs
  exact endpoint_bound_of_integer_proximity n hn

/-- A quantized area difference and a sharp bound for the local flux produce
the short-boundary estimate in the frozen normalization. -/
theorem shortBoundaryEstimate_of_quantized_flux
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {k C r : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hr : 0 < r)
    (hshort : ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F → diskLength g F < r →
      ∃ (B : ℝ) (n : ℤ), k * diskArea g F = k * B + 4 * Real.pi * (n : ℝ) ∧
        4 * Real.pi * |B| ≤ diskLength g F ^ 2 + C * diskLength g F ^ 4) :
    ShortBoundaryEstimate g k := by
  apply shortBoundaryEstimate_of_integer_proximity g
    (C := 16 * Real.pi ^ 2 * C / k) (ε := k * r ^ 2 / (16 * Real.pi ^ 2))
    (by positivity) (by positivity)
  intro F hF hsmall
  have hl : diskLength g F < r := by
    have hh := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 16 * Real.pi ^ 2)).mp hsmall
    have hs := (mul_lt_mul_iff_right₀ hk).mp hh
    nlinarith [diskLength_nonneg g F]
  obtain ⟨B, n, heq, hB⟩ := hshort F hF hl
  refine ⟨n, ?_⟩
  have hid : k * diskArea g F / (4 * Real.pi) - (n : ℝ) = k * B / (4 * Real.pi) := by
    rw [heq]
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_of_pos hk, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  exact normalize_area_length_estimate hk hB

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
