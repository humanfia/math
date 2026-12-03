import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.UniformRelative
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.PhysicalOffBoundary
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Attainable

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

/-- The relative composition used on actual high-output restrictions.
The output floor exponent is fixed before precision and all finite tests. -/
def CompositionRelHighFloorContract (γ : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ floorPower d : ℝ, 0 < d →
    ∀ rmin : ℝ, 0 < rmin → ∀ R : ℝ, 0 < R →
    ∃ B' Bₑ : ClassBounds, B'.Valid ∧ Bₑ.Valid ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ bstar : ℝ, 0 ≤ bstar → ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - d →
      (∀ O, T.system.ε ^ floorPower * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O) →
      (∀ O j, 0 < T.law O j → bstar ≤ (T.aperture j).b) →
      ∃ A : CompositionData T, A.IsRel γ B' Bₑ d bstar R ∧
        (∀ astar : ℝ, (∀ O j, 0 < T.law O j → (T.aperture j).b ≤ bstar + R ∧
          astar ≤ (T.aperture j).a ∧ (T.aperture j).a ≤ astar + R) →
          astar + d + 2 * R ≤ (T.system.HP - (T.system.t - d)) / 2 →
          A.OffBoundary γ d R)

/-- The native relative family and the physical local transport theorem
supply the entire high-output forced composition contract. -/
theorem compositionRelHighFloorContract
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    CompositionRelHighFloorContract γ := by
  classical
  intro B hB floorPower d hd rmin hrmin err herr
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  let τ := min d B.Hhi
  have hτ : 0 < τ := lt_min hd hH
  obtain ⟨B', Bₑ, εC, hB', hBₑ, hεC, hcomposition⟩ :=
    Cut.uniform_high_floor_relative_composition γ hγ.le hγ1.le B hB
      τ rmin floorPower err hτ (min_le_right _ _) hrmin herr
  obtain ⟨εT, hεT, htransport⟩ :=
    CompositionData.exists_physical_offBoundary_precision_with_loss htransport B' hB'
      hγ hγ1 (show 0 < err / 2 by positivity) herr
  refine ⟨B', Bₑ, hB', hBₑ, min εC εT, lt_min hεC hεT, ?_⟩
  intro bstar hb T hT hε hr hfloor hbase
  let x := Chain.ofEndpointLaw hT.2.2
  have hx : x.toTest T.rootBound = T := by
    unfold ExtendedLaw.toTest
    rw [show x.physicalTable = T.law from Chain.ofEndpointLaw_physicalTable hT.2.2]
  obtain ⟨i, hi⟩ := PacketSystem.nonzero_coeff_of_endpointLaw hT.2.2
  have henergy : 0 < ∑ i, ‖T.system.co i‖ ^ 2 :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => sq_nonneg ‖T.system.co i‖)).mpr
      ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have htot : 0 < ∑ O, ∑ a, T.law O a := by rw [hT.2.2.2.1]; norm_num
  obtain ⟨O, -, hO⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg (fun a _ => hT.2.2.1 O a))).mp htot
  obtain ⟨a, -, ha⟩ := (Finset.sum_pos_iff_of_nonneg (fun a _ => hT.2.2.1 O a)).mp hO
  have hbHP : 2 * bstar ≤ T.system.HP - T.system.t := by
    have hs := (hT.2.2.2.2 O a ha).1
    linarith [hbase O a ha, hs.2.1, hs.2.2]
  have hxbase : ∀ ω, 0 < x.probability ω → bstar ≤ (T.aperture (x.label ω)).b := by
    intro ω hω
    exact hbase ω.1 ω.2 hω
  obtain ⟨A, hrel, hgeom, -, hHP, hcaps, hdepth⟩ := hcomposition T.system hT.1
    (hε.trans_le (min_le_left _ _)) henergy hfloor (T.system.t - d) bstar hr hb hbHP
    (by dsimp only [τ]; linarith [min_le_left d B.Hhi])
    T.labels T.aperture (Fin T.system.m × Fin T.labels) x T.rootBound hT.2.1 hxbase
  have htime : T.system.t - (T.system.t - d) = d := by ring
  rw [htime] at hrel hgeom
  have hresult : ∃ A : CompositionData (x.toTest T.rootBound),
      A.IsRel γ B' Bₑ d bstar err ∧
      (∀ astar : ℝ, (∀ O j, 0 < T.law O j → (T.aperture j).b ≤ bstar + err ∧
        astar ≤ (T.aperture j).a ∧ (T.aperture j).a ≤ astar + err) →
        astar + d + 2 * err ≤ (T.system.HP - (T.system.t - d)) / 2 →
        A.OffBoundary γ d err) := by
    refine ⟨A, hrel, ?_⟩
    intro astar hshape hguard
    have hcap' : ∀ J, 0 < A.p J → ∀ b a : ℝ, 0 ≤ b → b ≤ a →
        a ≤ (A.loc J).system.HP / 2 → ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((PacketSystem.activeRootCap (A.loc J).system U z w b a).card : ℝ) ≤
          (1 / (A.loc J).system.ε) ^ (A.g J + err / 10 - apWeight γ b a) := by
      intro J hJ
      rw [(hrel.1.2.2.1 J hJ).2.2.1]
      exact hcaps J hJ
    have hs := htransport (x.toTest T.rootBound) A d bstar err (err / 10)
      (hε.trans_le (min_le_right _ _)) hrel.1 hgeom hcap' (by
        intro J hJ O j hOj
        rw [hHP J]
        have hh := hdepth astar err (fun ω hω => (hshape ω.1 ω.2 hω).2.2) J hJ O j hOj
        linarith)
    intro J hJ
    have hh := hs J hJ
    change (A.loc J).nscore γ ≤ A.A J + γ * d / 2 + err
    linarith
  rw [hx] at hresult
  exact hresult

end Submission.Obl.br3_forced_root_gap_rate_improvement
