import Submission.Seed.Quadrisecant.LocalGraph

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Obl.qsec_clean_polygon_geometry

noncomputable def chord (r : ℝ → Space) (a b θ : ℝ) : Space :=
  r a + θ • (r b - r a)

lemma chord_zero (r : ℝ → Space) (a b : ℝ) : chord r a b 0 = r a := by
  simp [chord]

lemma chord_one (r : ℝ → Space) (a b : ℝ) : chord r a b 1 = r b := by
  simp [chord]

lemma chord_same (r : ℝ → Space) (a θ : ℝ) : chord r a a θ = r a := by
  simp [chord]

lemma chord_sub (r : ℝ → Space) (a b θ η : ℝ) :
    chord r a b η - chord r a b θ = (η - θ) • (r b - r a) := by
  simp only [chord, sub_smul]
  abel

lemma chord_norm_sub_left {r : ℝ → Space} {M a b δ θ : ℝ}
    (hM : 0 ≤ M) (hlip : ∀ s t, ‖r t - r s‖ ≤ M * |t - s|)
    (hab : a ≤ b) (hlen : b - a ≤ δ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖chord r a b θ - r a‖ ≤ M * δ := by
  simp only [chord, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hθ.1]
  calc
    θ * ‖r b - r a‖ ≤ 1 * ‖r b - r a‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
    _ ≤ M * (b - a) := by simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hlip a b
    _ ≤ M * δ := mul_le_mul_of_nonneg_left hlen hM

lemma chord_projection_order {r : ℝ → Space} {v : Space} {μ L U a b c d θ η : ℝ}
    (hmon : ∀ s t, L ≤ s → s ≤ t → t ≤ U → μ * (t - s) ≤ ⟪v, r t - r s⟫)
    (hLa : L ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdU : d ≤ U)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    μ * ((c + η * (d - c)) - (a + θ * (b - a))) ≤
      ⟪v, chord r c d η - chord r a b θ⟫ := by
  have h₁ := hmon a b hLa hab (by linarith)
  have h₂ := hmon b c (by linarith) hbc (by linarith)
  have h₃ := hmon c d (by linarith) hcd hdU
  have heq : chord r c d η - chord r a b θ =
      η • (r d - r c) + (r c - r b) + (1 - θ) • (r b - r a) := by
    simp only [chord, sub_smul, one_smul]
    abel
  rw [heq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ.2)
  have h₃' := mul_le_mul_of_nonneg_left h₃ hη.1
  nlinarith

lemma chord_period_sub {r : ℝ → Space} (hper : Function.Periodic r period)
    (a b θ : ℝ) : chord r (a - period) (b - period) θ = chord r a b θ := by
  simp only [chord, hper.sub_eq]

lemma circular_chord_bound {r : ℝ → Space} (hr : IsSmoothKnot r) {κ : ℝ}
    (hκ : 0 < κ)
    (hbound : ∀ a d : ℝ, |d| ≤ period / 2 → κ * |d| ≤ ‖r (a + d) - r a‖)
    {a b lam : ℝ} (hlam : 0 ≤ lam) (hab : lam ≤ b - a) (hba : lam ≤ period - (b - a)) :
    κ * lam ≤ ‖r b - r a‖ := by
  by_cases hd : b - a ≤ period / 2
  · have h := hbound a (b - a) (by rw [abs_le]; constructor <;> linarith [period_pos])
    have hlow : lam ≤ |b - a| := hab.trans (le_abs_self _)
    have := mul_le_mul_of_nonneg_left hlow hκ.le
    simpa only [add_sub_cancel] using this.trans h
  · have h := hbound a (b - a - period) (by rw [abs_le]; constructor <;> linarith)
    have hlow : lam ≤ |b - a - period| := by
      exact le_trans (by linarith : lam ≤ -(b - a - period)) (neg_le_abs _)
    have hp : r (a + (b - a - period)) = r b := by
      rw [show a + (b - a - period) = b - period by ring, hr.periodic.sub_eq]
    rw [hp] at h
    exact (mul_le_mul_of_nonneg_left hlow hκ.le).trans h

/-- Quantitative data used to replace small disjoint arcs by chords. -/
structure Control (r : ℝ → Space) where
  μ : ℝ
  lam : ℝ
  M : ℝ
  κ : ℝ
  μ_pos : 0 < μ
  lam_pos : 0 < lam
  lam_lt_period : lam < period
  M_pos : 0 < M
  κ_pos : 0 < κ
  monotone : ∀ o s t, o - lam ≤ s → s ≤ t → t ≤ o + lam →
    μ * (t - s) ≤ ⟪deriv r o, r t - r s⟫
  lipschitz : ∀ s t, ‖r t - r s‖ ≤ M * |t - s|
  speed : ∀ t, ‖deriv r t‖ ≤ M
  chordArc : ∀ a d, |d| ≤ period / 2 → κ * |d| ≤ ‖r (a + d) - r a‖

lemma exists_control {r : ℝ → Space} (hr : IsSmoothKnot r) : Nonempty (Control r) := by
  obtain ⟨μ, lam, hμ, hlam, hmon⟩ := Knot.exists_local_monotone hr
  obtain ⟨c, M, hc, hM⟩ := Knot.exists_deriv_bounds hr
  obtain ⟨κ, hκ, -, hchord⟩ := Knot.exists_chordArc hr
  have hMp : 0 < M := hc.trans_le ((hM 0).1.trans (hM 0).2)
  refine ⟨⟨μ, min lam (period / 2), M, κ, hμ, lt_min hlam (half_pos period_pos),
    (min_le_right _ _).trans_lt (half_lt_self period_pos), hMp, hκ, ?_,
    norm_sub_le_lipschitz (Knot.differentiable hr) (fun t => (hM t).2),
    fun t => (hM t).2, hchord⟩⟩
  intro o s t hs hst ht
  exact hmon o s t (by linarith [min_le_left lam (period / 2)]) hst
    (by linarith [min_le_left lam (period / 2)])

/-- Two ordered small chords can only collide at equal interpolated parameters. -/
lemma short_chords_ordered {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ a b c d θ η : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hda : d < a + period)
    (hba : b - a ≤ δ) (hdc : d - c ≤ δ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (heq : chord r a b θ = chord r c d η) :
    a + θ * (b - a) = c + η * (d - c) := by
  have htθ : a + θ * (b - a) ≤ b := by nlinarith [hθ.2, sub_nonneg.mpr hab]
  have htη : c ≤ c + η * (d - c) := by nlinarith [hη.1, sub_nonneg.mpr hcd]
  by_cases hnear : c - a ≤ C.lam / 2
  · have hp := chord_projection_order (v := deriv r a)
      (fun s t hs hst ht => C.monotone a s t hs hst ht)
      (by linarith [C.lam_pos] : a - C.lam ≤ a) hab hbc hcd
      (by linarith : d ≤ a + C.lam) hθ hη
    rw [← heq, sub_self, inner_zero_right] at hp
    nlinarith [C.μ_pos]
  by_cases hwrap : period - (c - a) ≤ C.lam / 2
  · have hp := chord_projection_order (v := deriv r a)
      (fun s t hs hst ht => C.monotone a s t hs hst ht)
      (by linarith : a - C.lam ≤ c - period)
      (by linarith : c - period ≤ d - period)
      (by linarith : d - period ≤ a) hab
      (by linarith [C.lam_pos] : b ≤ a + C.lam) hη hθ
    rw [chord_period_sub hr.periodic, heq, sub_self, inner_zero_right] at hp
    have hηmax : c + η * (d - c) ≤ d := by nlinarith [hη.2, sub_nonneg.mpr hcd]
    have hθmin : a ≤ a + θ * (b - a) := by nlinarith [hθ.1, sub_nonneg.mpr hab]
    have hpos : 0 < (a + θ * (b - a)) -
        (c - period + η * ((d - period) - (c - period))) := by nlinarith
    have := mul_pos C.μ_pos hpos
    linarith
  · have hlo := circular_chord_bound hr C.κ_pos C.chordArc (by linarith [C.lam_pos])
      (by linarith : C.lam / 2 ≤ c - a)
      (by linarith : C.lam / 2 ≤ period - (c - a))
    have h₁ := chord_norm_sub_left C.M_pos.le C.lipschitz hab hba hθ
    have h₂ := chord_norm_sub_left C.M_pos.le C.lipschitz hcd hdc hη
    have hup : ‖r c - r a‖ ≤ 2 * C.M * δ := by
      calc
        ‖r c - r a‖ ≤ ‖r c - chord r c d η‖ + ‖chord r c d η - r a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * C.M * δ := by
          rw [norm_sub_rev, ← heq]
          rw [← heq] at h₂
          linarith
    nlinarith

end Submission.Obl.qsec_clean_polygon_geometry
