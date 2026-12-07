/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/NeighborhoodB.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Uniform
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Uniform

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- A positive controlled-point gain persists in an open set of both
dimension parameters. The gain, allowance and tolerance are fixed before N. -/
theorem isOpen_B_gain (γ : ℝ) :
    IsOpen {z : ℝ × ℝ | ∃ e : ℝ, 0 < e ∧ B z.1 z.2 ((z.2 + z.1) / 2 - γ + e)} := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨e, he, hB⟩ := hz
  obtain ⟨ν, ψ, η, hν, hψ, hη, hlocal⟩ := hB.locally_uniform he
  refine ⟨ν, hν, ?_⟩
  intro y hy
  have hcoords : |y.1 - z.1| < ν ∧ |y.2 - z.2| < ν := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hy
  refine ⟨e / 2, by positivity, ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨D, c, hD, hc, hbound⟩ := hlocal N hN
  exact ⟨D, c, hD, hc, hbound y.1 y.2 hcoords.1 hcoords.2⟩

/-- Positive B gains on a compact parameter set are uniform on a whole
closed neighborhood of that set. The neighborhood radius, output gain,
point-prefix allowance and tolerance all precede the block size. -/
theorem uniform_B_near_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKne : K.Nonempty) (γ : ℝ)
    (hgain : ∀ z ∈ K, ∃ e : ℝ, 0 < e ∧ B z.1 z.2 ((z.2 + z.1) / 2 - γ + e)) :
    ∃ ν e ψ η : ℝ, 0 < ν ∧ 0 < e ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ z ∈ Metric.cthickening ν K,
          BAt z.1 z.2 ((z.2 + z.1) / 2 - γ + e) ψ η N D c := by
  obtain ⟨ν, hν, hnear⟩ := hK.exists_cthickening_subset_open
    (isOpen_B_gain γ) hgain
  have hKne' : (Metric.cthickening ν K).Nonempty :=
    hKne.mono (Metric.self_subset_cthickening K)
  obtain ⟨e, ψ, η, he, hψ, hη, hbound⟩ :=
    uniform_B_on_compact hK.cthickening hKne' γ (fun z hz => hnear hz)
  exact ⟨ν, e, ψ, η, hν, he, hψ, hη, hbound⟩

/-- A closed portion of the strict core, with a fixed margin at the two
strict boundaries. The original closed boundaries are included. -/
def coreWithMargin (κ γ r : ℝ) : Set (ℝ × ℝ) :=
  Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
    {z | z.2 + z.1 ≤ 2 - r ∧ 2 * γ + r ≤ z.2 - z.1 ∧ 2 * γ ≤ z.1}

theorem isCompact_coreWithMargin (κ γ r : ℝ) : IsCompact (coreWithMargin κ γ r) := by
  apply (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.window_isCompact
    κ).inter_right
  exact (isClosed_le (continuous_snd.add continuous_fst) continuous_const).inter
    ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
      (isClosed_le continuous_const continuous_fst))

/-- The B-family in the frozen theorem supplies uniform estimates on a
closed neighborhood of any nonempty core with positive strict-boundary
margin, including its original lower boundary d=s+kappa. -/
theorem uniform_B_near_core {κ γ r : ℝ} (hr : 0 < r)
    (hne : (coreWithMargin κ γ r).Nonempty)
    (hgain : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
        ∃ e : ℝ, 0 < e ∧ B s d ((d + s) / 2 - γ + e)) :
    ∃ ν e ψ η : ℝ, 0 < ν ∧ 0 < e ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ z ∈ Metric.cthickening ν (coreWithMargin κ γ r),
          BAt z.1 z.2 ((z.2 + z.1) / 2 - γ + e) ψ η N D c := by
  apply uniform_B_near_compact (isCompact_coreWithMargin κ γ r) hne γ
  rintro z ⟨⟨hs, hs1, hsd, _⟩, hstrict, hgap, hγs⟩
  exact hgain z.1 z.2 hs hs1 hsd (by linarith) (by linarith) (by linarith)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
