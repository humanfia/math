import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleRetention
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentEvents

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace IsotropicSample

/-- Restrict a full current law and retain its incoming credit while
keeping the actual preselected physical winner map. All conditional local
laws are recomputed from this same restricted full sample. -/
theorem uniform_retained_winners_event {γ β ν : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem), S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (B' : ClassBounds) (r bstar floorPower Ccut Q E Kenergy : ℝ) (H : ℕ → ℝ)
        (F : Cut.GeometricCutFamily S B B' r bstar floorPower Ccut Q E Kenergy H)
        (n : ℕ) (D : Fin n → Aperture) (Ω P W : Type)
        [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [Fintype P] [Fintype W]
        (k α h C δ θ c : ℝ) (s : IsotropicSample S D Ω P W k α h C)
        (R : F.CurrentRefinement s.x) (q : ℕ)
        (prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q)
        (w : F.CurrentWinnerData s.x R prep),
      0 ≤ δ → (s.x.toTest K).deficit γ β ≤ δ → 0 < θ →
      S.ε ^ θ ≤ 1 / 2 → 0 < c →
      ∀ (A : Ω → Prop) [DecidablePred A], c ≤ s.x.eventMass A →
      ∃ (s' : IsotropicSample S D Ω P W k (α + θ + Real.log (1 / c) / S.ℓ) h C)
        (R' : F.CurrentRefinement s'.x) (w' : F.CurrentWinnerData s'.x R' prep),
        w'.win = w.win ∧ s'.x.site = s.x.site ∧ s'.x.label = s.x.label ∧
        (∀ ω, 0 < s'.x.probability ω → A ω ∧ 0 < s.x.probability ω) ∧
        (s'.x.toTest K).deficit γ β ≤
          2 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / c := by
  classical
  obtain ⟨ε₀, hε₀, hretain⟩ := uniform_retained_event hG hB hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε K hK B' r bstar floorPower Ccut Q E Kenergy H F n D Ω P W _ _ _ _ _
    k α h C δ θ c s R q prep w hδ hsat hθ hhalf hc A _ hmass
  obtain ⟨good, _, hE, s', hmassE, hx, hdef⟩ :=
    hretain S hS hε K hK n D Ω P W k α h C δ θ c s
      hδ hsat hθ hhalf hc A hmass
  obtain ⟨wc, hwc⟩ := w.exists_condition_on_event
    (fun ω => A ω ∧ good (s.coarse ω)) hE
  obtain ⟨R', w', hw'⟩ := wc.exists_of_equal_law hx
  refine ⟨s', R', w', hw'.trans hwc, ?_, ?_, ?_, hdef⟩
  · rw [hx]
    rfl
  · rw [hx]
    rfl
  · intro ω hω
    rw [hx] at hω
    have hh := s.x.condition_support _ hE hω
    exact ⟨hh.1.1, hh.2⟩

end IsotropicSample

end Submission.Obl.br3_critical_packet_forced_root_reduction
