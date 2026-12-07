import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Composition

/-!
# The positive-cut composition contract used by the forced regime

The forced elongated regime never uses the isotropic facts `IsoData` of
`CompositionRelContract`; it only uses the composition data at positive cuts and the
off-boundary local transport bound.  `CompositionRelForcedContract` is that part of the
contract, so o149 depends on no isotropic construction.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- **Composition at positive cuts, forced form** (paper Proposition 10.1 with the local
transport bound of Lemma 10.3, without the isotropic facts). -/
def CompositionRelForcedContract (γ : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ d : ℝ, 0 < d → ∀ rmin : ℝ, 0 < rmin →
    ∀ R : ℝ, 0 < R →
    ∃ B' Bₑ : ClassBounds, B'.Valid ∧ Bₑ.Valid ∧ B'.tlo ≤ d ∧ Bₑ.tlo ≤ rmin ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ bstar : ℝ, 0 ≤ bstar → ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - d →
      (∀ O j, 0 < T.law O j → bstar ≤ (T.aperture j).b) →
      ∃ C : CompositionData T, C.IsRel γ B' Bₑ d bstar R ∧
        (∀ astar : ℝ, (∀ O j, 0 < T.law O j → (T.aperture j).b ≤ bstar + R ∧
            astar ≤ (T.aperture j).a ∧ (T.aperture j).a ≤ astar + R) →
          astar + d + 2 * R ≤ (T.system.HP - (T.system.t - d)) / 2 →
          C.OffBoundary γ d R)

/-- The full contract (with the isotropic facts) gives the forced one. -/
theorem CompositionRelContract.toForced {γ : ℝ} (h : CompositionRelContract γ) :
    CompositionRelForcedContract γ := by
  intro B hB d hd rmin hrmin R hR
  obtain ⟨B', Bₑ, hB', hBₑ, hd', hr', ε₀, hε₀, H⟩ := h B hB d hd rmin hrmin R hR
  refine ⟨B', Bₑ, hB', hBₑ, hd', hr', ε₀, hε₀, ?_⟩
  intro bstar hb T hT hε hr hbge
  obtain ⟨C, hrel, -, hoff⟩ := H bstar hb T hT hε hr hbge
  exact ⟨C, hrel, hoff⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement
