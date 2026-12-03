/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/SaturationB.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.NeighborhoodB

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)

private theorem cfg_to_longitudinal {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Cfg ρ η s d P m T) :
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Configuration
      ρ η s d m P T :=
  ⟨h.configuration, fun x hx => (h.2.2.2.2.2 x hx).1⟩

/-- A fixed full incidence estimate supplies the controlled-point estimate;
the block size and point-prefix allowance impose no additional cost. -/
theorem B.of_estimate {s d b : ℝ}
    (h : Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Estimate
      s d b 0) : B s d b := by
  classical
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := h
  refine ⟨1, η, zero_lt_one, hη, ?_⟩
  intro N _
  refine ⟨D, c, hD, hc, ?_⟩
  intro ρ hρ hρD _ n _ _ q _ P m T hi
  simpa only [add_zero] using
    hbound ρ hρ hρD P m T hi.1.2.2.2.2.1 (cfg_to_longitudinal hi.1)

/-- The endpoint exponent has a positive controlled-point gain on a whole
strip around the upper boundary, including a collar above it. All choices
precede the block size. -/
theorem B.endpoint_strip {s γ : ℝ} (hγ : 0 < γ)
    (h : Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
      s (2 - s) 1) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ d : ℝ, 2 - s - ν ≤ d → d ≤ 2 - s + γ →
      B s d ((d + s) / 2 - γ + γ / 4) := by
  obtain ⟨ν, hν, hnear⟩ := (h (γ / 4) (by positivity)).nearby
  refine ⟨ν, hν, ?_⟩
  intro d hd hd'
  apply B.of_estimate
  exact (hnear s d (by linarith) hd).mono_output (by linarith)

/-- The strict-core B input and the endpoint estimate cover a compact core
including the upper boundary. Consequently one common B gain, tolerance and
prefix allowance hold on a closed neighborhood of the entire core. -/
theorem uniform_B_near_closed_core {κ γ r : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hr : 0 < r)
    (hne : (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
      {z : ℝ × ℝ | 2 * γ + r ≤ z.2 - z.1 ∧ 2 * γ ≤ z.1}).Nonempty)
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 →
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
        s (2 - s) 1)
    (hgain : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
        ∃ e : ℝ, 0 < e ∧ B s d ((d + s) / 2 - γ + e)) :
    ∃ ν e ψ η : ℝ, 0 < ν ∧ 0 < e ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ z ∈ Metric.cthickening ν
          (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
            {z : ℝ × ℝ | 2 * γ + r ≤ z.2 - z.1 ∧ 2 * γ ≤ z.1}),
          BAt z.1 z.2 ((z.2 + z.1) / 2 - γ + e) ψ η N D c := by
  have hcompact : IsCompact
      (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
        {z : ℝ × ℝ | 2 * γ + r ≤ z.2 - z.1 ∧ 2 * γ ≤ z.1}) :=
    (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.window_isCompact κ).inter_right
      ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
        (isClosed_le continuous_const continuous_fst))
  apply uniform_B_near_compact hcompact hne γ
  rintro z ⟨⟨hs, hs1, hsd, hd⟩, hgap, hγs⟩
  rcases lt_or_eq_of_le hd with hd' | hd'
  · exact hgain z.1 z.2 hs hs1 hsd hd' (by linarith) (by linarith)
  · obtain ⟨ν, hν, hstrip⟩ := B.endpoint_strip hγ
      (hendpoint z.1 (hκ.trans_le hs) (by linarith))
    exact ⟨γ / 4, by positivity, hstrip z.2 (by linarith) (by linarith)⟩

/-- The epsilon and endpoint estimates fill the two edges omitted by the
strict B hypothesis. The resulting uniform B collar covers the full closed
parameter window with `2*gamma <= s`, without a margin from either edge. -/
theorem uniform_B_near_window {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hne : (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
      {z : ℝ × ℝ | 2 * γ ≤ z.1}).Nonempty)
    (hepsilon : ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
          s d (s + e))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 →
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
        s (2 - s) 1)
    (hgain : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
        ∃ e : ℝ, 0 < e ∧ B s d ((d + s) / 2 - γ + e)) :
    ∃ ν e ψ η : ℝ, 0 < ν ∧ 0 < e ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ z ∈ Metric.cthickening ν
          (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
            {z : ℝ × ℝ | 2 * γ ≤ z.1}),
          BAt z.1 z.2 ((z.2 + z.1) / 2 - γ + e) ψ η N D c := by
  obtain ⟨e₀, he₀, hε⟩ := hepsilon
  have hcompact : IsCompact
      (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
        {z : ℝ × ℝ | 2 * γ ≤ z.1}) :=
    (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.window_isCompact κ).inter_right
      (isClosed_le continuous_const continuous_fst)
  apply uniform_B_near_compact hcompact hne γ
  rintro z ⟨⟨hs, hs1, hsd, hd⟩, hγs⟩
  change 2 * γ ≤ z.1 at hγs
  by_cases hgap : γ < (z.2 - z.1) / 2
  · rcases lt_or_eq_of_le hd with hd' | hd'
    · exact hgain z.1 z.2 hs hs1 hsd hd' hgap (by linarith)
    · obtain ⟨ν, hν, hstrip⟩ := B.endpoint_strip hγ
        (hendpoint z.1 (hκ.trans_le hs) (by linarith))
      exact ⟨γ / 4, by positivity, hstrip z.2 (by linarith) (by linarith)⟩
  · refine ⟨e₀ / 4, by positivity, B.of_estimate ?_⟩
    exact (hε z.1 z.2 hs hs1 hsd hd (e₀ / 2) (by positivity)).mono_output (by linarith)

/-- A small overrun of either point-dimension boundary lies in the closed
parameter collar. The pencil dimension is unchanged. -/
theorem pair_mem_window_collar {κ γ s v ν : ℝ}
    (hν : 0 ≤ ν) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ) (hγs : 2 * γ ≤ s)
    (hinterval : s + κ ≤ 2 - s) (hlo : s + κ - ν ≤ v) (hhi : v ≤ 2 - s + ν) :
    (s, v) ∈ Metric.cthickening ν
      (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
        {z : ℝ × ℝ | 2 * γ ≤ z.1}) := by
  let w : ℝ := max (s + κ) (min v (2 - s))
  have hwlo : s + κ ≤ w := le_max_left _ _
  have hwhi : w ≤ 2 - s := max_le hinterval (min_le_right _ _)
  have hmem : (s, w) ∈
      (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
        {z : ℝ × ℝ | 2 * γ ≤ z.1}) :=
    ⟨⟨hs, hs1, hwlo, hwhi⟩, hγs⟩
  apply Metric.mem_cthickening_of_dist_le (s, v) (s, w) ν _ hmem
  rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), abs_le]
  dsimp [w]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- A form directly usable for selected actual point-window slopes: the
same constants work on a slightly larger closed interval of dimensions. -/
theorem uniform_B_fixed_slope {κ γ s : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hs : κ ≤ s) (hs1 : s ≤ 1 - κ) (hγs : 2 * γ ≤ s)
    (hinterval : s + κ ≤ 2 - s)
    (hepsilon : ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
          s d (s + e))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 →
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
        s (2 - s) 1)
    (hgain : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
        ∃ e : ℝ, 0 < e ∧ B s d ((d + s) / 2 - γ + e)) :
    ∃ ν e ψ η : ℝ, 0 < ν ∧ 0 < e ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ v : ℝ, s + κ - ν ≤ v → v ≤ 2 - s + ν →
          BAt s v ((v + s) / 2 - γ + e) ψ η N D c := by
  have hne :
      (Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Window κ ∩
        {z : ℝ × ℝ | 2 * γ ≤ z.1}).Nonempty :=
    ⟨(s, s + κ), ⟨⟨hs, hs1, le_rfl, hinterval⟩, hγs⟩⟩
  obtain ⟨ν, e, ψ, η, hν, he, hψ, hη, hbound⟩ :=
    uniform_B_near_window hκ hγ hne hepsilon hendpoint hgain
  refine ⟨ν, e, ψ, η, hν, he, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨D, c, hD, hc, hB⟩ := hbound N hN
  exact ⟨D, c, hD, hc, fun v hlo hhi =>
    hB (s, v) (pair_mem_window_collar hν.le hs hs1 hγs hinterval hlo hhi)⟩

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
