import Submission.Obl.qsec_clean_polygon_geometry.LocalCones

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Obl.qsec_clean_polygon_geometry

lemma curve_cone_on_period {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b m : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hw : 2 * δ ≤ b - a) (hwT : b - a ≤ period - 2 * δ) (hm : 0 < m)
    {v₀ v₂ : Space} (hv₀ : ‖v₀‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₀ : m ≤ ⟪v₀, r (a + δ) - r a⟫) (h₃ : m ≤ ⟪v₀, r a - r b⟫)
    (h₂ : m ≤ ⟪v₂, r b - r (b - δ)⟫) (h₃' : m ≤ ⟪v₂, r a - r b⟫)
    (t : ℝ) (ht : t ∈ Set.Icc 0 period) :
    ∃ v : Space, ‖v‖ = 1 ∧ ∀ x ∈ Set.Icc (t - δ / 4) (t + δ / 4),
      ∀ y ∈ Set.Icc (t - δ / 4) (t + δ / 4), x ≤ y →
      min (C.μ / C.M) (m / period) * (y - x) ≤
        ⟪v, curve r δ a b y - curve r δ a b x⟫ := by
  have hwT' : b - a < period := by linarith
  have hlower₀ : ∀ h : ℝ, 0 ≤ h → min (C.μ / C.M) (m / period) * h ≤ (m / period) * h :=
    fun h hh => mul_le_mul_of_nonneg_right (min_le_right _ _) hh
  have hlower₁ : ∀ h : ℝ, 0 ≤ h → min (C.μ / C.M) (m / period) * h ≤ (C.μ / C.M) * h :=
    fun h hh => mul_le_mul_of_nonneg_right (min_le_left _ _) hh
  by_cases ht₀ : t ≤ δ / 2
  · refine ⟨v₀, hv₀, fun x hx y hy hxy => (hlower₀ _ (sub_nonneg.mpr hxy)).trans ?_⟩
    exact seam_projection hδ hw hwT hm.le h₀ h₃
      ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1, ht.1], by linarith [hy.2]⟩ hxy
  by_cases htT : period - δ / 2 ≤ t
  · refine ⟨v₀, hv₀, fun x hx y hy hxy => (hlower₀ _ (sub_nonneg.mpr hxy)).trans ?_⟩
    have h := seam_projection hδ hw hwT hm.le h₀ h₃
      (x := x - period) (y := y - period)
      ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2, ht.2]⟩ (by linarith)
    rw [(curve_periodic r δ a b).sub_eq, (curve_periodic r δ a b).sub_eq] at h
    convert h using 1; ring
  by_cases htarc : t ≤ b - a - δ / 2
  · refine ⟨unit (deriv r (a + t)), norm_unit (Knot.deriv_ne_zero hr (a + t)),
      fun x hx y hy hxy => (hlower₁ _ (sub_nonneg.mpr hxy)).trans ?_⟩
    have hxw : x ∈ Set.Icc 0 (b - a) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hyw : y ∈ Set.Icc 0 (b - a) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [curve_eq_piece hδ hw hwT' ⟨hyw.1, hyw.2.trans hwT'.le⟩,
      curve_eq_piece hδ hw hwT' ⟨hxw.1, hxw.2.trans hwT'.le⟩,
      piece_eq_arc hyw.2, piece_eq_arc hxw.2]
    exact arc_unit_projection hr C hδ hw (by linarith) hxw hyw hx.1 hy.2 hxy
  by_cases htlast : t ≤ b - a + δ / 2
  · refine ⟨v₂, hv₂, fun x hx y hy hxy => (hlower₀ _ (sub_nonneg.mpr hxy)).trans ?_⟩
    exact last_projection hδ hw hwT hm.le h₂ h₃'
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy
  · refine ⟨v₀, hv₀, fun x hx y hy hxy => (hlower₀ _ (sub_nonneg.mpr hxy)).trans ?_⟩
    exact long_projection hδ hw hwT' hm.le h₃
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy

lemma periodic_cones_all {f : ℝ → Space} (hf : Function.Periodic f period)
    {ρ μ : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) period, ∃ v : Space, ‖v‖ = 1 ∧
      ∀ x ∈ Set.Icc (t - ρ) (t + ρ), ∀ y ∈ Set.Icc (t - ρ) (t + ρ), x ≤ y →
        μ * (y - x) ≤ ⟪v, f y - f x⟫) :
    ∀ t : ℝ, ∃ v : Space, ‖v‖ = 1 ∧
      ∀ x ∈ Set.Icc (t - ρ) (t + ρ), ∀ y ∈ Set.Icc (t - ρ) (t + ρ), x ≤ y →
        μ * (y - x) ≤ ⟪v, f y - f x⟫ := by
  intro t
  obtain ⟨v, hv, hcone⟩ := h (phase t) (Set.Ico_subset_Icc_self (phase_mem t))
  refine ⟨v, hv, fun x hx y hy hxy => ?_⟩
  let k : ℝ := (⌊t / period⌋ : ℝ) * period
  have ht : phase t = t - k := rfl
  have h' := hcone (x - k) ⟨by rw [ht]; linarith [hx.1], by rw [ht]; linarith [hx.2]⟩
    (y - k) ⟨by rw [ht]; linarith [hy.1], by rw [ht]; linarith [hy.2]⟩ (by linarith)
  have hx' : f (x - k) = f x := by simpa [k, zsmul_eq_mul] using hf.sub_zsmul_eq (x := x) ⌊t / period⌋
  have hy' : f (y - k) = f y := by simpa [k, zsmul_eq_mul] using hf.sub_zsmul_eq (x := y) ⌊t / period⌋
  rw [hx', hy'] at h'
  convert h' using 1; ring

lemma uniform_cones {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * δ ≤ b s - a s ∧ b s - a s ≤ period - 2 * δ)
    (hclean : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m ∈ Set.Icc (a s + δ) (b s - δ),
      r m ∉ openSegment ℝ (r (a s)) (r (b s))) :
    ∃ ρ μ : ℝ, 0 < ρ ∧ 0 < μ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ t : ℝ, ∃ v : Space, ‖v‖ = 1 ∧
      ∀ x ∈ Set.Icc (t - ρ) (t + ρ), ∀ y ∈ Set.Icc (t - ρ) (t + ρ), x ≤ y →
        μ * (y - x) ≤ ⟪v, curve r δ (a s) (b s) y - curve r δ (a s) (b s) x⟫ := by
  obtain ⟨m, hm, hv⟩ := uniform_corner_directions hr C hδ hδlam hδsep ha hb
    (fun s hs => ⟨(hw s hs).1, by linarith [(hw s hs).2]⟩) hclean
  refine ⟨δ / 4, min (C.μ / C.M) (m / period), by positivity,
    lt_min (div_pos C.μ_pos C.M_pos) (div_pos hm period_pos), fun s hs => ?_⟩
  obtain ⟨⟨v₀, hn₀, h₀, h₃⟩, ⟨v₂, hn₂, h₂, h₃'⟩⟩ := hv s hs
  apply periodic_cones_all (curve_periodic r δ (a s) (b s))
  exact curve_cone_on_period hr C hδ hδlam (hw s hs).1 (hw s hs).2 hm hn₀ hn₂ h₀ h₃ h₂ h₃'

end Submission.Obl.qsec_clean_polygon_geometry
