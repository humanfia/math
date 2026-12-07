import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Deficits

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- Growth provides the two actual upper estimates used by the native
composition budget, uniformly before all finite tests and cut data. -/
theorem exists_growth_budget_precision {γ β : ℝ} (hG : PacketGrowth γ β)
    (B' Bₑ : ClassBounds) (hB' : B'.Valid) (hBₑ : Bₑ.Valid)
    {err : ℝ} (herr : 0 < err) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {B : ClassBounds} {T : ScoreTest},
      T.Valid B γ → T.system.ε < ε₀ → T.system.t ≤ 1 →
      ∀ {d bstar : ℝ}, 0 ≤ d → d ≤ T.system.t →
      ∀ A : CompositionData T, A.IsRel γ B' Bₑ d bstar err →
      A.Kstar bstar ≤ T.rootBound + β * (T.system.t - d) + 2 * err ∧
      (∀ j, 0 < A.p j → (A.loc j).nscore γ ≤
        (A.loc j).rootBound + β * d + err) := by
  obtain ⟨εE, hεE, hGE⟩ := PacketGrowth.deficit_ge hG hBₑ herr
  obtain ⟨εL, hεL, hGL⟩ := PacketGrowth.deficit_ge hG hB' herr
  refine ⟨min εE εL, lt_min hεE hεL, ?_⟩
  intro B T hT hsmall ht1 d bstar hd hdt A hrel
  constructor
  · obtain ⟨U, hU, hsame, ht, hK, hlow⟩ := hrel.2.1
    have HG := hGE U hU (by
      rw [PacketSystem.ε_of_sameInput hsame]
      exact hsmall.trans_le (min_le_left _ _))
    unfold ScoreTest.deficit at HG
    rw [ht, hK] at HG
    have he : err * (T.system.t - d) ≤ err := by
      nlinarith only [herr, ht1, hd]
    linarith only [HG, he, hlow]
  · intro j hj
    obtain ⟨hv, ht, hε, _⟩ := hrel.1.2.2.1 j hj
    have HG := hGL (A.loc j) hv (by rw [hε]; exact hsmall.trans_le (min_le_right _ _))
    unfold ScoreTest.deficit at HG
    rw [ht] at HG
    have he : err * d ≤ err := by nlinarith only [herr, hdt, ht1]
    linarith only [HG, he]

end Submission.Obl.br3_forced_root_gap_rate_improvement
