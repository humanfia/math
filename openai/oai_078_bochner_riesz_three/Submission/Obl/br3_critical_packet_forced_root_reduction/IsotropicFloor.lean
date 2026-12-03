import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleRetention

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3Homogenization

namespace IsotropicSample

/-- Apply the physical high-output floor while retaining the full
incoming isotropic credit. Every site of the resulting system has the
quantitative floor, so the actual cut factory can be applied there. -/
theorem uniform_physical_floor {γ β δ ν : ℝ} {B : ClassBounds}
    (hB : B.Valid) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (hG : PacketGrowth γ β) (hδ : 0 < δ) (hν : 0 < ν)
    (hgap : 8 * δ ≤ β * B.tlo) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem), S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (n : ℕ) (D : Fin n → Aperture) (Ω P W : Type)
        [Fintype Ω] [Fintype P] [Fintype W]
        (k α h C θ : ℝ) (s : IsotropicSample S D Ω P W k α h C),
      (s.x.toTest K).deficit γ β ≤ δ → 0 < θ → S.ε ^ θ ≤ 1 / 2 →
      ∃ s' : IsotropicSample (Cut.PacketSystem.fiberSystem S (physicalFloorTag S B) true)
        D Ω P W k (α + θ + Real.log 2 / S.ℓ) h C,
        (s'.x.toTest K).Valid B γ ∧ (s'.x.toTest K).HasPhysicalFloor B ∧
        (s'.x.toTest K).deficit γ β ≤
          4 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) ∧
        s'.x.label = s.x.label ∧
        (∀ ω, 0 < s'.x.probability ω → 0 < s.x.probability ω) := by
  classical
  obtain ⟨εH, hεH, hhigh⟩ := ScoreTest.uniform_highOutput hB hγ hγ1 hβ hG hδ hgap
  obtain ⟨εR, hεR, hretain⟩ := uniform_retained_event hG hB hν
  refine ⟨min εH εR, lt_min hεH hεR, ?_⟩
  intro S hS hε K hK n D Ω P W _ _ _ k α h C θ s hsat hθ hhalf
  have hT := s.x.toTest_valid hS hK
  have hmass := (hhigh (s.x.toTest K) hT (hε.trans_le (min_le_left _ _)) hsat).1
  let A : Ω → Prop := fun ω =>
    S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (s.x.site ω)
  have hA : (1 / 2 : ℝ) ≤ s.x.eventMass A := by
    rw [s.x.eventMass_physical (fun O _ =>
      S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)]
    change (1 / 2 : ℝ) ≤ ∑ O, ∑ j,
      if decide (S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) = true
        then s.x.physicalTable O j else 0 at hmass
    simpa only [decide_eq_true_eq] using hmass
  have hret := hretain S hS (hε.trans_le (min_le_right _ _)) K hK n D Ω P W
      k α h C δ θ (1 / 2) s hδ.le hsat hθ hhalf (by norm_num) A hA
  obtain ⟨good, _, hE, sE, hEmass, hxE, hdefE⟩ := hret
  have hfloor (ω) (hω : 0 < sE.x.probability ω) :
      S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (sE.x.site ω) := by
    rw [hxE] at hω ⊢
    exact (s.x.condition_support _ hE hω).1.1
  have hEvalid : (sE.x.toTest K).Valid B γ := sE.x.toTest_valid hS hK
  have hEfloor : (sE.x.toTest K).HasOutputFloor B :=
    FiniteObservations.table_property_of_support sE.x.nonneg sE.x.site sE.x.label
      (fun O _ => S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) hfloor
  obtain ⟨s', hprob, hlabel, hrecover, htest⟩ := sE.exists_restrictPhysicalFloor B hfloor
  let s'' := s'.weaken hS.1 hS.2.1.le
    (show k - (α + θ + Real.log 2 / S.ℓ) ≤
      k - (α + θ + Real.log (1 / (1 / 2 : ℝ)) / S.ℓ) by norm_num)
  have hxx : s''.x = s'.x := rfl
  refine ⟨s'', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxx, htest]
    exact ScoreTest.valid_restrictPhysicalFloor hEvalid hEfloor
  · rw [hxx, htest]
    exact ScoreTest.hasPhysicalFloor_restrictPhysicalFloor _ B
  · rw [hxx, htest, ScoreTest.deficit_restrictPhysicalFloor hEvalid hEfloor]
    have hh : 2 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / (1 / 2) =
        4 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) := by ring
    simpa only [hh] using hdefE
  · rw [hxx, hlabel, hxE]
    rfl
  · intro ω hω
    rw [hxx, hprob, hxE] at hω
    exact (s.x.condition_support _ hE hω).2

end IsotropicSample

end Submission.Obl.br3_critical_packet_forced_root_reduction
