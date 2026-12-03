/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/Uniform.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.API

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- A parameter window is compact, including when it is empty. -/
theorem window_isCompact (κ : ℝ) : IsCompact (Window κ) := by
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 + κ ≤ p.2 ∧ p.2 ≤ 2 - p.1} :=
    (isClosed_le (continuous_fst.add_const κ) continuous_snd).inter
      (isClosed_le continuous_snd (continuous_const.sub continuous_fst))
  have hcompact :=
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc κ (1 - κ) ×ˢ Set.Icc (2 * κ) (2 - κ))).inter_right hclosed
  convert hcompact using 1
  ext p
  simp only [Window, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
    Set.mem_Icc]
  constructor
  · rintro ⟨hs, hs1, hsd, hd⟩
    exact ⟨⟨⟨hs, hs1⟩, ⟨by linarith, by linarith⟩⟩, hsd, hd⟩
  · rintro ⟨⟨⟨hs, hs1⟩, _⟩, hsd, hd⟩
    exact ⟨hs, hs1, hsd, hd⟩

/-- A strictly improved exponent at one parameter pair gives an improved
fixed-exponent estimate on an open neighborhood. -/
theorem incidenceBound_local_gain {b : ℝ × ℝ → ℝ} (hb : Continuous b)
    {p : ℝ × ℝ} {e : ℝ} (he : 0 < e)
    (h : IncidenceBound p.1 p.2 (b p + e)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, Estimate q.1 q.2 (b q + e / 4) 0 := by
  obtain ⟨ε, hε, hnear⟩ := (h (e / 4) (by positivity)).nearby
  let U : Set (ℝ × ℝ) :=
    {q | p.1 - ε < q.1} ∩ {q | p.2 - ε < q.2} ∩
      {q | b q < b p + e / 4}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).inter
        (isOpen_lt hb continuous_const)
  · change (p.1 - ε < p.1 ∧ p.2 - ε < p.2) ∧ b p < b p + e / 4
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro q ⟨⟨hs, hd⟩, hqb⟩
    change b q < b p + e / 4 at hqb
    exact (hnear q.1 q.2 hs.le hd.le).mono_output (by linarith)

/-- Compactness makes a pointwise strict gain uniform. The input loss and
the scale and multiplicative constants may still depend on the parameters. -/
theorem uniform_gain_of_pointwise {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {b : ℝ × ℝ → ℝ} (hb : Continuous b)
    (h : ∀ p ∈ S, ∃ e : ℝ, 0 < e ∧ IncidenceBound p.1 p.2 (b p + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ p ∈ S, IncidenceBound p.1 p.2 (b p + e) := by
  classical
  by_cases hSne : S.Nonempty
  · have hloc : ∀ p : S, ∃ e : ℝ, 0 < e ∧ ∃ U : Set (ℝ × ℝ),
        IsOpen U ∧ p.1 ∈ U ∧
          ∀ q ∈ U, Estimate q.1 q.2 (b q + e) 0 := by
      intro p
      obtain ⟨e, he, hgain⟩ := h p.1 p.2
      obtain ⟨U, hU, hp, hg⟩ := incidenceBound_local_gain hb he hgain
      exact ⟨e / 4, by positivity, U, hU, hp, hg⟩
    choose e he U hU hp hgain using hloc
    obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU (by
      intro p hpS
      exact Set.mem_iUnion.mpr ⟨⟨p, hpS⟩, hp ⟨p, hpS⟩⟩)
    have htne : t.Nonempty := by
      obtain ⟨p, hpS⟩ := hSne
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hpS)
      exact ⟨i, hi⟩
    refine ⟨t.inf' htne e, (Finset.lt_inf'_iff htne).mpr (by
      intro p hpT
      exact he p), ?_⟩
    intro p hpS
    obtain ⟨i, hi, hpU⟩ := Set.mem_iUnion₂.mp (ht hpS)
    apply (hgain i p hpU).to_incidenceBound.mono
    have hmin : t.inf' htne e ≤ e i := Finset.inf'_le e hi
    linarith
  · exact ⟨1, zero_lt_one, fun p hp => False.elim (hSne ⟨p, hp⟩)⟩

/-- The conclusion of the frozen step follows from strict pointwise
improvement on its window. -/
theorem uniform_window_gain {κ γ : ℝ}
    (h : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        IncidenceBound s d ((d + s) / 2 - γ + e) := by
  have hb : Continuous (fun p : ℝ × ℝ => (p.2 + p.1) / 2 - γ) := by
    fun_prop
  obtain ⟨e, he, hbound⟩ := uniform_gain_of_pointwise (window_isCompact κ) hb (by
    rintro p ⟨hs, hs1, hsd, hd⟩
    exact h p.1 p.2 hs hs1 hsd hd)
  exact ⟨e, he, fun s d hs hs1 hsd hd => hbound (s, d) ⟨hs, hs1, hsd, hd⟩⟩

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
