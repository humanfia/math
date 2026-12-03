/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/Elementary.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Uniform
import Submission.Lib.BR3Wolff

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- The classical energy bound gives exponent `s` whenever `s < d`. -/
theorem classical_incidence_bound {s d : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsd : s < d) : IncidenceBound s d s := by
  classical
  intro α hα
  have hK := Submission.Lib.BR3Incidence.energyConstant_pos hsd
  refine ⟨α / 2, 1, 1 / (64 * Submission.Lib.BR3Incidence.energyConstant d s),
    half_pos hα, zero_lt_one, by positivity, ?_⟩
  intro ρ hρ hρ1 P m T hm hcfg
  have heq : -s + 2 * (α / 2) = -s + α := by ring
  simpa only [heq] using hcfg.toConfiguration.energy_lower_bound hρ hρ1.le
    (half_pos hα).le hs hsd le_rfl hs1

/-- The two-lines estimate gives exponent `d / 2`. -/
theorem wolff_incidence_bound {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    IncidenceBound s d (d / 2) := by
  classical
  intro α hα
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ :=
    Submission.Lib.BR3Wolff.wolff_estimate s d α hs hd hα
  refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  simpa only [neg_div] using h ρ hρ hρsmall P m T hcfg.toConfiguration

/-- Above the classical deficiency, a pointwise gain is elementary. -/
theorem pointwise_gain_of_classical {s d γ : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsd : s < d)
    (hγ : (d - s) / 2 < γ) :
    ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e) := by
  refine ⟨(γ - (d - s) / 2) / 2, by linarith, ?_⟩
  apply (classical_incidence_bound hs hs1 hsd).mono
  linarith

/-- Above the two-lines deficiency, a pointwise gain is elementary. -/
theorem pointwise_gain_of_wolff {s d γ : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hγ : s / 2 < γ) :
    ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e) := by
  refine ⟨(γ - s / 2) / 2, by linarith, ?_⟩
  apply (wolff_incidence_bound hs hd).mono
  linarith

/-- The critical endpoint also gives a strict gain at the top boundary of
every window, for every positive deficiency. -/
theorem pointwise_gain_of_endpoint {s γ : ℝ} (hγ : 0 < γ)
    (h : IncidenceBound s (2 - s) 1) :
    ∃ e : ℝ, 0 < e ∧
      IncidenceBound s (2 - s) (((2 - s) + s) / 2 - γ + e) := by
  refine ⟨γ / 2, half_pos hγ, h.mono ?_⟩
  linarith

/-- Only the small-deficiency, strict subcritical interior needs an
analytic improvement. Compactness and the elementary bounds give the rest. -/
theorem uniform_step_of_small_deficiency_core {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ)
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1)
    (hcore : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ + e) := by
  apply uniform_window_gain
  intro s d hs hs1 hsd hd
  have hspos : 0 < s := hκ.trans_le hs
  have hsone : s < 1 := by linarith
  have hslt : s < d := by linarith
  have hdpos : 0 < d := hspos.trans hslt
  by_cases hclassical : (d - s) / 2 < γ
  · exact pointwise_gain_of_classical hspos.le hsone.le hslt hclassical
  by_cases hwolff : s / 2 < γ
  · exact pointwise_gain_of_wolff hspos hdpos hwolff
  rcases lt_or_eq_of_le hd with hdlt | rfl
  · exact hcore s d hs hs1 hsd hdlt (le_of_not_gt hclassical) (le_of_not_gt hwolff)
  · exact pointwise_gain_of_endpoint hγ (hendpoint s hspos hsone)

/-- A uniform epsilon gain also removes a strip next to the classical
threshold from the analytic core. -/
theorem uniform_step_of_gain_core {κ γ e₁ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (he₁ : 0 < e₁)
    (hgain : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d (s + e₁))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1)
    (hcore : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ + e₁ / 2 ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ + e) := by
  apply uniform_step_of_small_deficiency_core hκ hγ hendpoint
  intro s d hs hs1 hsd hd hγd hγs
  by_cases hgap : γ + e₁ / 2 ≤ (d - s) / 2
  · exact hcore s d hs hs1 hsd hd hgap hγs
  · refine ⟨e₁ / 4, by positivity, ?_⟩
    apply (hgain s d hs hs1 hsd hd.le).mono
    have := lt_of_not_ge hgap
    linarith

/-- The endpoint estimate covers a uniform strip below the critical
boundary on every fixed window. The strip width depends on the output
loss and on the endpoint estimates. -/
theorem endpoint_strip {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → 2 - s - τ ≤ d →
      IncidenceBound s d (1 - γ / 2) := by
  classical
  let S : Set ℝ := Set.Icc κ (1 - κ)
  by_cases hSne : S.Nonempty
  · have hloc : ∀ p : S, ∃ δ : ℝ, 0 < δ ∧ ∀ s d : ℝ,
        (p : ℝ) - δ ≤ s → 2 - (p : ℝ) - δ ≤ d →
        IncidenceBound s d (1 - γ / 2) := by
      intro p
      have hs : 0 < (p : ℝ) := hκ.trans_le p.property.1
      have hs1 : (p : ℝ) < 1 := by
        have := p.property.2
        dsimp [S] at this
        linarith
      exact (hendpoint p hs hs1).nearby_exponent (half_pos hγ)
    choose δ hδ hnear using hloc
    let U (p : S) : Set ℝ :=
      Set.Ioo ((p : ℝ) - δ p / 4) ((p : ℝ) + δ p / 4)
    obtain ⟨t, ht⟩ := (isCompact_Icc : IsCompact S).elim_finite_subcover U
      (fun _ => isOpen_Ioo) (by
        intro p hp
        refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
        change p - δ ⟨p, hp⟩ / 4 < p ∧ p < p + δ ⟨p, hp⟩ / 4
        constructor <;> linarith [hδ ⟨p, hp⟩])
    have htne : t.Nonempty := by
      obtain ⟨p, hp⟩ := hSne
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hp)
      exact ⟨i, hi⟩
    refine ⟨t.inf' htne (fun p => δ p / 4),
      (Finset.lt_inf'_iff htne).mpr (fun p _ => div_pos (hδ p) (by norm_num)), ?_⟩
    intro s d hs hs1 hd
    obtain ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.mp (ht ⟨hs, hs1⟩)
    change (i : ℝ) - δ i / 4 < s ∧ s < (i : ℝ) + δ i / 4 at hsi
    have hτ : t.inf' htne (fun p => δ p / 4) ≤ δ i / 4 :=
      Finset.inf'_le (fun p => δ p / 4) hi
    exact hnear i s d (by linarith [hδ i]) (by linarith [hδ i])
  · exact ⟨1, zero_lt_one, fun s _ hs hs1 _ =>
      False.elim (hSne ⟨s, hs, hs1⟩)⟩

/-- The remaining analytic step may be restricted both away from the
classical threshold and a positive distance below the critical boundary. -/
theorem uniform_step_of_compact_gain_core {κ γ e₁ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (he₁ : 0 < e₁)
    (hgain : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d (s + e₁))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1)
    (hcore : ∀ τ : ℝ, 0 < τ → ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s - τ →
      γ + e₁ / 2 ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ + e) := by
  obtain ⟨τ, hτ, hstrip⟩ := endpoint_strip hκ hγ hendpoint
  apply uniform_step_of_gain_core hκ hγ he₁ hgain hendpoint
  intro s d hs hs1 hsd hd hγd hγs
  by_cases htop : 2 - s - τ ≤ d
  · refine ⟨γ / 4, by positivity, (hstrip s d hs hs1 htop).mono ?_⟩
    linarith
  · exact hcore τ hτ s d hs hs1 hsd (le_of_not_ge htop) hγd hγs

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
