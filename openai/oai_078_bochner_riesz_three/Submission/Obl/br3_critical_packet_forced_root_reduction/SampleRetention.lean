import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicSample
import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleBudget

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace ExtendedLaw

/-- An event of the physical observables has the same mass on any full
sample extension of their joint law. -/
theorem eventMass_physical {S : PacketSystem} {n : ℕ} {D : Fin n → Aperture}
    {Ω : Type*} [Fintype Ω] (x : ExtendedLaw S D Ω)
    (A : Fin S.m → Fin n → Prop) [∀ O j, Decidable (A O j)] :
    x.eventMass (fun ω => A (x.site ω) (x.label ω)) =
      ∑ O, ∑ j, if A O j then x.physicalTable O j else 0 :=
  (Submission.Lib.BR3Homogenization.FiniteObservations.table_event
    x.probability x.site x.label A).symm

end ExtendedLaw

namespace IsotropicSample

/-- Uniform saturation and incoming credit survive a positive-probability
preparation event after deleting the coarse fibers on which that event is
rare. The numerical loss uses a lower bound `c` on the event probability. -/
theorem uniform_retained_event {γ β ν : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem), S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (n : ℕ) (D : Fin n → Aperture) (Ω P W : Type)
        [Fintype Ω] [Fintype P] [Fintype W]
        (k α h C δ θ c : ℝ) (s : IsotropicSample S D Ω P W k α h C),
      0 ≤ δ → (s.x.toTest K).deficit γ β ≤ δ → 0 < θ →
      S.ε ^ θ ≤ 1 / 2 → 0 < c →
      ∀ (A : Ω → Prop) [DecidablePred A], c ≤ s.x.eventMass A →
      ∃ (good : P → Prop) (_ : DecidablePred good)
        (hE : 0 < s.x.eventMass (fun ω => A ω ∧ good (s.coarse ω)))
        (s' : IsotropicSample S D Ω P W k
          (α + θ + Real.log (1 / c) / S.ℓ) h C),
        c / 2 ≤ s.x.eventMass (fun ω => A ω ∧ good (s.coarse ω)) ∧
        s'.x = s.x.condition (fun ω => A ω ∧ good (s.coarse ω)) hE ∧
        (s'.x.toTest K).deficit γ β ≤
          2 * (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / c := by
  classical
  obtain ⟨ε₀, hε₀, hbudget⟩ := ExtendedLaw.condition_deficit_le hG hB hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε K hK n D Ω P W _ _ _ k α h C δ θ c s hδ hsat hθ hθhalf hc A _ hmass
  letI : MeasurableSpace Ω := ⊤
  have hA : 0 < s.x.eventMass A := hc.trans_le hmass
  obtain ⟨good, _, hE, hmassE, hpoint⟩ :=
    IsotropicRetention.exists_retained_rpow_condition s.x s.coarse s.fine
      hS.1 hS.2.1 hθ s.credit A hA
  have hEbound : c / 2 ≤ s.x.eventMass (fun ω => A ω ∧ good (s.coarse ω)) := by
    have h1 : 1 / 2 ≤ 1 - S.ε ^ θ := by linarith
    have h2 := mul_le_mul hmass h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) hA.le
    linarith
  let sE := s.condition (fun ω => A ω ∧ good (s.coarse ω)) hE hpoint
  have hell := PacketSystem.ℓ_pos_of_inClass hS
  have hlog : Real.log (1 / s.x.eventMass A) / S.ℓ ≤ Real.log (1 / c) / S.ℓ := by
    apply div_le_div_of_nonneg_right _ hell.le
    exact Real.log_le_log (one_div_pos.mpr hA) (one_div_le_one_div_of_le hc hmass)
  let s' := sE.weaken hS.1 hS.2.1.le
    (show k - (α + θ + Real.log (1 / c) / S.ℓ) ≤
      k - (α + θ + Real.log (1 / s.x.eventMass A) / S.ℓ) by linarith)
  refine ⟨good, inferInstance, hE, s', hEbound, rfl, ?_⟩
  have hb := hbudget S hS hε K hK n D Ω s.x
    (fun ω => A ω ∧ good (s.coarse ω)) hE
  have hcost : 0 ≤ δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t := by
    have ht := PacketSystem.t_pos_of_inClass hB hS
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  change ((s.x.condition (fun ω => A ω ∧ good (s.coarse ω)) hE).toTest K).deficit γ β ≤ _
  calc
    _ ≤ ((s.x.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
        s.x.eventMass (fun ω => A ω ∧ good (s.coarse ω)) := hb
    _ ≤ (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
        s.x.eventMass (fun ω => A ω ∧ good (s.coarse ω)) :=
      div_le_div_of_nonneg_right (by linarith) hE.le
    _ ≤ (δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / (c / 2) :=
      div_le_div_of_nonneg_left hcost (by positivity) hEbound
    _ = _ := by ring

end IsotropicSample

end Submission.Obl.br3_critical_packet_forced_root_reduction
