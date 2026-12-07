import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_capture

noncomputable section

/-- The inverse deformation parameters. -/
def invA (n : ℕ) (a : ℝ) : ℝ := -a / (1 + 2 * ((n : ℝ) - 1) * a)
def invB (n : ℕ) (b : ℝ) : ℝ := -b / (1 + ((n : ℝ) - 2) * b)

def Good (n : ℕ) (μ M a b p : ℝ) : Prop :=
  0 ≤ 1 + ((n : ℝ) - 2) * b ∧
  (8 * |b| + 4 * |2 * (a - b) / (n : ℝ)|) * M ≤ μ ∧
  |b + 2 * ((n : ℝ) - 1) * (a - b) / (n : ℝ) -
    p * (1 + 2 * ((n : ℝ) - 1) * a) / (n : ℝ)| * M ≤
      (1 + ((n : ℝ) - 2) * b) * μ

/-- Strict inequalities at the zero parameters give one uniform parameter interval. -/
lemma small_parameters (n : ℕ) (μ M : ℝ) (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b p : ℝ,
      |a| ≤ ε → |b| ≤ ε → |p| ≤ ε → Good n μ M (invA n a) (invB n b) p := by
  let A : ℝ × ℝ × ℝ → ℝ := fun z => invA n z.1
  let B : ℝ × ℝ × ℝ → ℝ := fun z => invB n z.2.1
  let r : ℝ × ℝ × ℝ → ℝ := fun z => 1 + ((n : ℝ) - 2) * B z
  let E : ℝ × ℝ × ℝ → ℝ := fun z =>
    (8 * |B z| + 4 * |2 * (A z - B z) / (n : ℝ)|) * M
  let F : ℝ × ℝ × ℝ → ℝ := fun z =>
    |B z + 2 * ((n : ℝ) - 1) * (A z - B z) / (n : ℝ) -
      z.2.2 * (1 + 2 * ((n : ℝ) - 1) * A z) / (n : ℝ)| * M
  have hA : ContinuousAt A 0 := by
    dsimp [A, invA]
    fun_prop (disch := norm_num)
  have hB : ContinuousAt B 0 := by
    dsimp [B, invB]
    fun_prop (disch := norm_num)
  have hr : ContinuousAt r 0 := by dsimp [r]; fun_prop
  have hE : ContinuousAt E 0 := by dsimp [E]; fun_prop
  have hF : ContinuousAt F 0 := by dsimp [F]; fun_prop
  have h1 : ∀ᶠ z in nhds (0 : ℝ × ℝ × ℝ), 0 < r z :=
    continuousAt_const.eventually_lt hr (by simp [r, B, invB])
  have h2 : ∀ᶠ z in nhds (0 : ℝ × ℝ × ℝ), E z < μ :=
    hE.eventually_lt continuousAt_const (by simpa [E, A, B, invA, invB] using hμ)
  have h3 : ∀ᶠ z in nhds (0 : ℝ × ℝ × ℝ), F z < r z * μ :=
    hF.eventually_lt (hr.mul continuousAt_const)
      (by simpa [F, r, A, B, invA, invB] using hμ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  refine ⟨δ / 2, by positivity, ?_⟩
  intro a b p ha hb hp
  have hd : dist (a, b, p) (0 : ℝ × ℝ × ℝ) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero,
      max_lt_iff]
    exact ⟨lt_of_le_of_lt ha (by linarith),
      lt_of_le_of_lt hb (by linarith), lt_of_le_of_lt hp (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := hball hd
  exact ⟨h1.le, h2.le, h3.le⟩

end
end Submission.Obl.SphereFlow__PIC2__bw_cone_capture
