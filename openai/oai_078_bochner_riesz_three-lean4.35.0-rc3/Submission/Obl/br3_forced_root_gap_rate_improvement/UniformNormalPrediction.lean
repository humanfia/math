import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalPredictor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

set_option maxHeartbeats 800000

namespace ExtendedLaw

/-- Actual uniform normal prediction from packet growth. The saturation
accuracy is chosen before the analytic class; its precision threshold then
precedes every physical system, full sample extension and possible earlier
atom family. No replacement, entropy-list or intersection premise remains. -/
theorem exists_uniform_normal_predictor {γ β h η e₀ : ℝ}
    (hG : PacketGrowth γ β) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh : 0 < h) (hη : 0 ≤ η) (hmargin : 40 * h + 4 * η < 2 * γ * e₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid → ∀ C : ℝ, 1 ≤ C →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
        ∀ K : ℝ, S.RootBoundedS γ K →
        ∀ r u b : ℝ, 0 ≤ r → S.t - r = 2 * h → u = (S.HP - S.t) / 2 →
          0 ≤ b → b ≤ u → e₀ ≤ u - b →
        ∀ (T : Type) (cT : T → ℝ) (VT YT : T → E2) (j : Fin 16)
          (M : BufferedMenu S cT VT YT C r u j)
          (k : ℕ) (D : Fin k → Aperture) (Ω : Type) [Fintype Ω]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω),
          (p.toTest K).deficit γ β ≤ δ →
          (∀ ω, 0 < p.probability ω → b ≤ (D (p.label ω)).b ∧
            (D (p.label ω)).b ≤ b + η ∧ u - 2 * h ≤ (D (p.label ω)).a) →
        ∃ predict : Fin M.count → Fin k, (3 / 4 : ℝ) ≤ p.eventMass
          (fun ω => apertureNormalsNear S.ε (4 * h) D
            (predict (M.output (p.site ω))) (p.label ω)) := by
  let δ := (2 * γ * e₀ - 40 * h - 4 * η) / 100
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, hδ, ?_⟩
  intro B hB C hC
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  let ν := δ / B.Hhi
  have hν : 0 < ν := div_pos hδ hH
  obtain ⟨εcond, hεcond, hcondition⟩ := condition_deficit_le hG hB hν
  obtain ⟨εrep, hεrep, hreplacement⟩ := isotropic_replacement_entropy_le hG hB hν
  obtain ⟨εlog, hεlog, hlog⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := max (normalPredictionCost B C) ((3 / 2 : ℝ) * Real.log 2)) hδ
  refine ⟨min εcond (min εrep εlog), lt_min hεcond (lt_min hεrep hεlog), ?_⟩
  intro S hS hε K hK r u b hr htime hu hb hbu haspect T cT VT YT j M k D Ω _ _ _ p hdef hshape
  have hεc := hε.trans_le (min_le_left _ _)
  have hεr := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεl := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hℓ := PacketSystem.logPrecision_pos hS
  have htH : S.t ≤ B.Hhi := hS.2.2.2.2.2.2.1.trans hS.2.2.2.2.1
  have hνt : ν * S.t ≤ δ := by
    calc
      _ ≤ ν * B.Hhi := mul_le_mul_of_nonneg_left htH hν.le
      _ = δ := div_mul_cancel₀ _ hH.ne'
  have hlog' := hlog S.ε hS.1 (lt_min hεl hS.2.1)
  have hcost : normalPredictionCost B C / S.ℓ ≤ δ :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hℓ.le).trans hlog'.le
  have hbinary : (3 / 2 : ℝ) * Real.log 2 / S.ℓ ≤ δ :=
    (div_le_div_of_nonneg_right (le_max_right _ _) hℓ.le).trans hlog'.le
  have hmargin' : 40 * h + 4 * η + 4 * (13 * δ) + normalPredictionCost B C / S.ℓ <
      2 * γ * e₀ := by
    have hd : 100 * δ = 2 * γ * e₀ - 40 * h - 4 * η := by dsimp [δ]; ring
    nlinarith only [hd, hδ, hcost]
  let N := finiteMenu (baseGridKey M b)
  let Times := finiteMenu (fun O : Fin S.m => S.box (S.c O))
  let Ibig := isotropicMenu S u
  let Ismall := isotropicMenu S b
  apply aperture_predictor_of_copy_replacement_control hB hS hC hr hh htime hu hbu hη hγ hγ1
    haspect hmargin' M N Times Ibig Ismall p hshape
  intro hmass hA
  let coarse := fun ω => M.output (p.site ω)
  let A := fun z : (Fin M.count × Ω) × Ω =>
    ¬ apertureNormalsNear S.ε (4 * h) D (p.label z.1.2) (p.label z.2)
  let qL := (p.copyLeft coarse).condition A hA
  let qR := (p.copyRight coarse).condition A hA
  have hdefL : (qL.toTest K).deficit γ β ≤ 12 * δ := by
    have hbound := hcondition S hS hεc K hK k D ((Fin M.count × Ω) × Ω)
      (p.copyLeft coarse) A hA
    rw [p.copyLeft_deficit coarse] at hbound
    refine hbound.trans ((div_le_iff₀ hA).mpr ?_)
    nlinarith only [hmass, hdef, hbinary, hνt, hδ]
  have hdefR : (qR.toTest K).deficit γ β ≤ 12 * δ := by
    have hbound := hcondition S hS hεc K hK k D ((Fin M.count × Ω) × Ω)
      (p.copyRight coarse) A hA
    rw [p.copyRight_deficit coarse] at hbound
    refine hbound.trans ((div_le_iff₀ hA).mpr ?_)
    nlinarith only [hmass, hdef, hbinary, hνt, hδ]
  have hu0 : 0 ≤ u := by rw [hu]; linarith [hS.2.2.2.2.2.2.1]
  have hbig := hreplacement S hS hεr K hK k D ((Fin M.count × Ω) × Ω)
    qL u Ibig hu0 hu.le
  have hsmall := hreplacement S hS hεr K hK k D ((Fin M.count × Ω) × Ω)
    qR b Ismall hb (hbu.trans hu.le)
  constructor
  · exact hbig.trans (by nlinarith only [hdefL, hνt, hℓ])
  · exact hsmall.trans (by nlinarith only [hdefR, hνt, hℓ])

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
