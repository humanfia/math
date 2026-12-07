import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleRetention
import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleSelection
import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleIntersections

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace IsotropicSample

/-- Select one common numerical tag with small physical deficit, then
retain incoming coarse fibers inside that tag. Saturation is charged
against the conditional tag law, so its loss has no tag-cardinality
factor; only the incoming credit pays the logarithmic tag cost. -/
theorem uniform_retained_saturated_tag {γ β δ ν : ℝ}
    (hG : PacketGrowth γ β) {B : ClassBounds} (hB : B.Valid)
    (hδ : 0 < δ) (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem), S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (n : ℕ) (D : Fin n → Aperture) (Ω P W J : Type)
        [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [Fintype P] [Fintype W] [Fintype J] [DecidableEq J]
        [MeasurableSpace J] [MeasurableSingletonClass J]
        (k α h C θ : ℝ) (s : IsotropicSample S D Ω P W k α h C)
        (tag : Ω → J),
      (s.x.toTest K).deficit γ β ≤ δ →
      (3 / 2 : ℝ) * Real.log (Fintype.card J) ≤ δ * S.ℓ →
      0 < θ → S.ε ^ θ ≤ 1 / 2 →
      ∃ (j : J) (good : P → Prop) (_ : DecidablePred good)
        (hE : 0 < s.x.eventMass (fun ω => tag ω = j ∧ good (s.coarse ω)))
        (s' : IsotropicSample S D Ω P W k
          (α + θ + Real.log (2 * (Fintype.card J : ℝ)) / S.ℓ) h C),
        s'.x = s.x.condition (fun ω => tag ω = j ∧ good (s.coarse ω)) hE ∧
        (s'.x.toTest K).deficit γ β ≤
          2 * (8 * δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) := by
  classical
  have hHhi : 0 < B.Hhi := (hB.2.1.trans_le hB.2.2.1).trans_le hB.2.2.2.1
  let νu := δ / (B.Hhi + 1)
  have hνu : 0 < νu := div_pos hδ (by positivity)
  obtain ⟨εU, hεU, hupper⟩ := ExtendedLaw.growth_bound hG hB hνu
  obtain ⟨εD, hεD, hbudget⟩ := ExtendedLaw.condition_deficit_le hG hB hν
  refine ⟨min εU εD, lt_min hεU hεD, ?_⟩
  intro S hS hε K hK n D Ω P W J _ _ _ _ _ _ _ _ _
    k α h C θ s tag hsat hcost hθ hhalf
  have hell := PacketSystem.ℓ_pos_of_inClass hS
  have hnut : νu * S.t ≤ δ := by
    have ht : S.t ≤ B.Hhi := hS.2.2.2.2.2.2.1.trans hS.2.2.2.2.1
    have hh : νu * (B.Hhi + 1) = δ := by dsimp [νu]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht hνu.le]
  have hupper' (y : ExtendedLaw S D Ω) : y.score γ ≤ (K + β * S.t + δ) * S.ℓ := by
    have hh := hupper S hS (hε.trans_le (min_le_left _ _)) K hK n D Ω y
    exact hh.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hnut]) hell.le)
  obtain ⟨j, hj, hmassj, hdefj⟩ :=
    s.x.exists_large_saturated_sample_tag tag hell hδ hsat hcost hupper'
  obtain ⟨good, _, hE, hmassE, hpoint⟩ :=
    IsotropicRetention.exists_retained_rpow_condition s.x s.coarse s.fine
      hS.1 hS.2.1 hθ s.credit (fun ω => tag ω = j) hj
  let sE := s.condition (fun ω => tag ω = j ∧ good (s.coarse ω)) hE hpoint
  letI : Nonempty J := ⟨j⟩
  have hcard : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog : Real.log (1 / s.x.eventMass (fun ω => tag ω = j)) / S.ℓ ≤
      Real.log (2 * (Fintype.card J : ℝ)) / S.ℓ := by
    apply div_le_div_of_nonneg_right _ hell.le
    apply Real.log_le_log (one_div_pos.mpr hj)
    apply (div_le_iff₀ hj).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * (Fintype.card J : ℝ))).mp hmassj
    nlinarith only [hh]
  let s' := sE.weaken hS.1 hS.2.1.le
    (show k - (α + θ + Real.log (2 * (Fintype.card J : ℝ)) / S.ℓ) ≤
      k - (α + θ + Real.log (1 / s.x.eventMass (fun ω => tag ω = j)) / S.ℓ) by linarith)
  have hxx : s'.x = s.x.condition (fun ω => tag ω = j ∧ good (s.coarse ω)) hE := rfl
  let y := s.x.condition (fun ω => tag ω = j) hj
  let G : Ω → Prop := fun ω => good (s.coarse ω)
  have hrelative : (1 / 2 : ℝ) ≤ y.eventMass G := by
    rw [s.x.condition_eventMass]
    apply (le_div_iff₀ hj).mpr
    nlinarith only [hmassE, hhalf, hj.le]
  have hGpos : 0 < y.eventMass G := lt_of_lt_of_le (by norm_num) hrelative
  have hinter : y.condition G hGpos = s'.x :=
    (s.x.condition_inter (fun ω => tag ω = j) G hj hGpos hE).trans hxx.symm
  have hb := hbudget S hS (hε.trans_le (min_le_right _ _)) K hK n D Ω y G hGpos
  have hnonneg : 0 ≤ 8 * δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t := by
    have ht := PacketSystem.t_pos_of_inClass hB hS
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨j, good, inferInstance, hE, s', hxx, ?_⟩
  rw [hinter] at hb
  calc
    _ ≤ ((y.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
        y.eventMass G := hb
    _ ≤ (8 * δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / y.eventMass G :=
      div_le_div_of_nonneg_right (by linarith only [hdefj]) hGpos.le
    _ ≤ (8 * δ + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) / (1 / 2) :=
      div_le_div_of_nonneg_left hnonneg (by norm_num) hrelative
    _ = _ := by ring

end IsotropicSample

end Submission.Obl.br3_critical_packet_forced_root_reduction
