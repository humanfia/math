import Submission.Obl.qsec_clean_polygon_geometry.Polygon

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Obl.qsec_clean_polygon_geometry

lemma chord_projection_same {r : ℝ → Space} {v : Space} {μ a b θ η : ℝ}
    (h : μ * (b - a) ≤ ⟪v, r b - r a⟫) (hθη : θ ≤ η) :
    μ * ((η - θ) * (b - a)) ≤ ⟪v, chord r a b η - chord r a b θ⟫ := by
  rw [chord_sub, inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hθη)]

lemma arc_projection {r : ℝ → Space} {δ a b x y μ : ℝ} {v : Space}
    (hδ : 0 < δ) (hw : 2 * δ ≤ b - a)
    (hx : x ∈ Set.Icc 0 (b - a)) (hy : y ∈ Set.Icc 0 (b - a)) (hxy : x ≤ y)
    (hmon : ∀ s t, a + x - δ ≤ s → s ≤ t → t ≤ a + y + δ →
      μ * (t - s) ≤ ⟪v, r t - r s⟫) :
    μ * (y - x) ≤ ⟪v, arc r δ a b y - arc r δ a b x⟫ := by
  have hδn := hδ.ne'
  by_cases hx₁ : x ≤ δ
  · by_cases hy₁ : y ≤ δ
    · simp only [arc, hx₁, hy₁, ite_true]
      have h := chord_projection_same (θ := x / δ) (η := y / δ)
        (hmon a (a + δ) (by linarith) (by linarith) (by linarith [hy.1]))
        (div_le_div_of_nonneg_right hxy hδ.le)
      convert h using 1; field_simp; ring
    · by_cases hy₂ : y ≤ b - a - δ
      · simp only [arc, hx₁, hy₁, hy₂, ite_true, ite_false]
        have h := chord_projection_order hmon
          (a := a) (b := a + δ) (c := a + y) (d := a + y)
          (θ := x / δ) (η := 0)
          (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
          (div_mem_unit hδ hx.1 hx₁) (by simp)
        simp only [chord_same] at h
        convert h using 1; field_simp; ring
      · simp only [arc, hx₁, hy₁, hy₂, ite_true, ite_false]
        have h := chord_projection_order hmon
          (a := a) (b := a + δ) (c := b - δ) (d := b)
          (θ := x / δ) (η := (y - (b - a - δ)) / δ)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (div_mem_unit hδ hx.1 hx₁)
          (div_mem_unit hδ (by linarith) (by linarith [hy.2]))
        convert h using 1; field_simp; ring
  · have hy₁ : ¬ y ≤ δ := by linarith
    by_cases hx₂ : x ≤ b - a - δ
    · by_cases hy₂ : y ≤ b - a - δ
      · simp only [arc, hx₁, hy₁, hx₂, hy₂, ite_true, ite_false]
        have h := hmon (a + x) (a + y) (by linarith) (by linarith) (by linarith)
        convert h using 1; ring
      · simp only [arc, hx₁, hy₁, hx₂, hy₂, ite_true, ite_false]
        have h := chord_projection_order hmon
          (a := a + x) (b := a + x) (c := b - δ) (d := b)
          (θ := 0) (η := (y - (b - a - δ)) / δ)
          (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
          (by simp) (div_mem_unit hδ (by linarith) (by linarith [hy.2]))
        simp only [chord_same] at h
        convert h using 1; field_simp; ring
    · have hy₂ : ¬ y ≤ b - a - δ := by linarith
      simp only [arc, hx₁, hy₁, hx₂, hy₂, ite_false]
      have h := chord_projection_same (θ := (x - (b - a - δ)) / δ)
        (η := (y - (b - a - δ)) / δ)
        (hmon (b - δ) b (by linarith [hx.2]) (by linarith) (by linarith))
        (div_le_div_of_nonneg_right (by linarith) hδ.le)
      convert h using 1; field_simp; ring

noncomputable def unit (v : Space) : Space := ‖v‖⁻¹ • v

lemma norm_unit {v : Space} (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  simp [unit, norm_smul, norm_ne_zero_iff.mpr hv]

lemma norm_smul_unit (v : Space) : ‖v‖ • unit v = v := by
  by_cases hv : v = 0
  · simp [hv, unit]
  · simp [unit, smul_smul, norm_ne_zero_iff.mpr hv]

lemma normalized_projection {u z : Space} {μ M h : ℝ} (hu : u ≠ 0)
    (hM : 0 < M) (huM : ‖u‖ ≤ M) (hμ : 0 ≤ μ) (hh : 0 ≤ h)
    (hz : μ * h ≤ ⟪u, z⟫) : (μ / M) * h ≤ ⟪unit u, z⟫ := by
  have hn := norm_pos_iff.mpr hu
  rw [unit, real_inner_smul_left, ← div_eq_inv_mul]
  apply (le_div_iff₀ hn).mpr
  calc
    μ / M * h * ‖u‖ ≤ μ / M * h * M :=
      mul_le_mul_of_nonneg_left huM (mul_nonneg (div_nonneg hμ hM.le) hh)
    _ = μ * h := by field_simp
    _ ≤ ⟪u, z⟫ := hz

lemma arc_unit_projection {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b t ρ x y : ℝ} (hδ : 0 < δ) (hw : 2 * δ ≤ b - a)
    (hsize : ρ + δ ≤ C.lam)
    (hx : x ∈ Set.Icc 0 (b - a)) (hy : y ∈ Set.Icc 0 (b - a))
    (hxt : t - ρ ≤ x) (hyt : y ≤ t + ρ) (hxy : x ≤ y) :
    (C.μ / C.M) * (y - x) ≤
      ⟪unit (deriv r (a + t)), arc r δ a b y - arc r δ a b x⟫ := by
  apply normalized_projection (Knot.deriv_ne_zero hr (a + t)) C.M_pos (C.speed (a + t))
    C.μ_pos.le (sub_nonneg.mpr hxy)
  apply arc_projection hδ hw hx hy hxy
  intro s u hs hsu hu
  exact C.monotone (a + t) s u (by linarith) hsu (by linarith)

end Submission.Obl.qsec_clean_polygon_geometry
