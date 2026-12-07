import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameCoefficients
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameCommutator

/-! Uniform bounds for the lower-order frame errors on a compact spatial set. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

noncomputable def frameQ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X Y : V → V) (f : V → ℝ) (x : V) : ℝ :=
  fieldD X f x ^ 2 + fieldD Y f x ^ 2

noncomputable def frameH {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X Y : V → V) (f : V → ℝ) (x : V) : ℝ :=
  fieldD X (fieldD X f) x ^ 2 +
    2 * ((fieldD X (fieldD Y f) x + fieldD Y (fieldD X f) x) / 2) ^ 2 +
    fieldD Y (fieldD Y f) x ^ 2

theorem compact_finite_scalar_bounds {ι : Type*} [Finite ι] {Q : Set R2}
    (hQ : IsCompact Q) (a : ι → R2 → ℝ) (ha : ∀ i, ContinuousOn (a i) Q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i z, z ∈ Q → |a i z| ≤ B := by
  have hb (i : ι) := hQ.exists_bound_of_continuousOn (ha i)
  choose b hb using hb
  obtain ⟨B, hB⟩ := Finite.exists_le b
  exact ⟨max 1 B, le_max_left _ _, fun i z hz =>
    (hb i z hz).trans ((hB i).trans (le_max_right _ _))⟩

theorem frame_commutator_bound_algebra {c d p q e₀ e₁ x y h s r B : ℝ}
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hc : |c| ≤ B) (hd : |d| ≤ B) (hp : |p| ≤ B) (hq : |q| ≤ B)
    (he₀ : |e₀| ≤ B) (he₁ : |e₁| ≤ B)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hh : |h| ≤ s)
    {hxy : ℝ} (hmix : |hxy| ≤ 2 * s) :
    |c * hxy + 2 * d * h + (p + e₀) * x + (q + e₁) * y| ≤ 4 * B * (s + r) := by
  have hp' : |p + e₀| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
  have hq' : |q + e₁| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
  calc
    |c * hxy + 2 * d * h + (p + e₀) * x + (q + e₁) * y| ≤
        |c * hxy| + |2 * d * h| + |(p + e₀) * x| + |(q + e₁) * y| := by
      have h1 := abs_add_le (c * hxy) (2 * d * h)
      have h2 := abs_add_le (c * hxy + 2 * d * h) ((p + e₀) * x)
      have h3 := abs_add_le (c * hxy + 2 * d * h + (p + e₀) * x) ((q + e₁) * y)
      linarith only [h1, h2, h3]
    _ ≤ B * (2 * s) + 2 * B * s + (2 * B) * r + (2 * B) * r := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
    _ = _ := by ring

/-- The commutator is controlled by the symmetric frame Hessian and the
frame gradient; every constant depends only on the fixed coefficients. -/
theorem compact_frame_commutator_bound {Ω Q : Set R2} (hΩ : IsOpen Ω)
    (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) (X Y Z : R2 → R2)
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hlin : ∀ z ∈ Ω, LinearIndependent ℝ ![X z, Y z]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : R2 → ℝ, ContDiffOn ℝ ∞ f Ω → ∀ z ∈ Q,
      |fieldD X (frameL X Y Z f) z - frameL X Y Z (fieldD X f) z| ≤
        B * (Real.sqrt (frameH X Y f z) + Real.sqrt (frameQ X Y f z)) := by
  have hbr {A B : R2 → R2} (hA : ContDiffOn ℝ ∞ A Ω) (hB : ContDiffOn ℝ ∞ B Ω) :
      ContDiffOn ℝ ∞ (VectorField.lieBracket ℝ A B) Ω := by
    intro z hz
    exact ((hA.contDiffAt (hΩ.mem_nhds hz)).lieBracket_vectorField
      (hB.contDiffAt (hΩ.mem_nhds hz)) (by simp)).contDiffWithinAt
  obtain ⟨c, d, hc, hd, hcd⟩ :=
    exists_smooth_frame_coefficients X Y _ hX hY (hbr hX hY) hlin
  obtain ⟨e₀, e₁, he₀, he₁, he⟩ :=
    exists_smooth_frame_coefficients X Y _ hX hY (hbr hX hZ) hlin
  let a : Fin 6 → R2 → ℝ := ![c, d, fieldD Y c, fieldD Y d, e₀, e₁]
  have ha : ∀ i, ContDiffOn ℝ ∞ (a i) Ω := by
    intro i
    fin_cases i
    · exact hc
    · exact hd
    · exact contDiffOn_fieldD hΩ hY hc
    · exact contDiffOn_fieldD hΩ hY hd
    · exact he₀
    · exact he₁
  obtain ⟨B, hB, haB⟩ := compact_finite_scalar_bounds hQ a
    (fun i => (ha i).continuousOn.mono hQΩ)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨4 * B, by positivity, ?_⟩
  intro f hf z hz
  have hx : |fieldD X f z| ≤ Real.sqrt (frameQ X Y f z) :=
    Real.abs_le_sqrt (by dsimp [frameQ]; nlinarith only [sq_nonneg (fieldD Y f z)])
  have hy : |fieldD Y f z| ≤ Real.sqrt (frameQ X Y f z) :=
    Real.abs_le_sqrt (by dsimp [frameQ]; nlinarith only [sq_nonneg (fieldD X f z)])
  have hh : |fieldD Y (fieldD Y f) z| ≤ Real.sqrt (frameH X Y f z) :=
    Real.abs_le_sqrt (by
      dsimp [frameH]
      nlinarith only [sq_nonneg (fieldD X (fieldD X f) z),
        sq_nonneg ((fieldD X (fieldD Y f) z + fieldD Y (fieldD X f) z) / 2)])
  have hm : |fieldD X (fieldD Y f) z + fieldD Y (fieldD X f) z| ≤
      2 * Real.sqrt (frameH X Y f z) := by
    have h : |(fieldD X (fieldD Y f) z + fieldD Y (fieldD X f) z) / 2| ≤
        Real.sqrt (frameH X Y f z) := Real.abs_le_sqrt (by
          dsimp [frameH]
          nlinarith only [sq_nonneg (fieldD X (fieldD X f) z), sq_nonneg (fieldD Y (fieldD Y f) z),
          sq_nonneg ((fieldD X (fieldD Y f) z + fieldD Y (fieldD X f) z) / 2)])
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  rw [fieldD_comm_frameL_coefficients hΩ hX hY hZ hf hc hd hcd (hQΩ hz)
    (e₀ z) (e₁ z) (he z (hQΩ hz))]
  exact frame_commutator_bound_algebra hB0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (haB 0 z hz) (haB 1 z hz) (haB 2 z hz) (haB 3 z hz) (haB 4 z hz) (haB 5 z hz)
    hx hy hh hm

/-- A fixed smooth vector field is bounded in the frame-gradient norm on a
compact set. The scalar function itself need not satisfy any equation. -/
theorem compact_frame_direction_bound {Ω Q : Set R2}
    (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) (X Y W : R2 → R2)
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) (hlin : ∀ z ∈ Ω, LinearIndependent ℝ ![X z, Y z]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : R2 → ℝ, ∀ z ∈ Q,
      |fieldD W f z| ≤ B * Real.sqrt (frameQ X Y f z) := by
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_smooth_frame_coefficients X Y W hX hY hW hlin
  obtain ⟨B, hB, hab⟩ := compact_finite_scalar_bounds hQ (![c, d] : Fin 2 → R2 → ℝ)
    (fun i => by fin_cases i; exact hc.continuousOn.mono hQΩ; exact hd.continuousOn.mono hQΩ)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨2 * B, by positivity, ?_⟩
  intro f z hz
  have hx : |fieldD X f z| ≤ Real.sqrt (frameQ X Y f z) :=
    Real.abs_le_sqrt (by dsimp [frameQ]; nlinarith only [sq_nonneg (fieldD Y f z)])
  have hy : |fieldD Y f z| ≤ Real.sqrt (frameQ X Y f z) :=
    Real.abs_le_sqrt (by dsimp [frameQ]; nlinarith only [sq_nonneg (fieldD X f z)])
  rw [fieldD_linearCombination_at X Y W f z _ _ (hcd z (hQΩ hz))]
  have hcB : |c z| ≤ B := hab 0 z hz
  have hdB : |d z| ≤ B := hab 1 z hz
  calc
    |c z * fieldD X f z + d z * fieldD Y f z| ≤
        |c z| * |fieldD X f z| + |d z| * |fieldD Y f z| := by
      simpa only [abs_mul] using abs_add_le (c z * fieldD X f z) (d z * fieldD Y f z)
    _ ≤ B * Real.sqrt (frameQ X Y f z) + B * Real.sqrt (frameQ X Y f z) := by gcongr
    _ = _ := by ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
