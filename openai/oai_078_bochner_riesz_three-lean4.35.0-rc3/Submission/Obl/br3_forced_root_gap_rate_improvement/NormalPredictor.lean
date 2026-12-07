import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalReplacement
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

set_option maxHeartbeats 500000

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

noncomputable def normalPredictionCost (B : ClassBounds) (C : ℝ) : ℝ :=
  Real.log (bufferMultiplicity B C + 1) + Real.log 2 + 4 * Real.log (2048 * C + 5) +
    8 * Real.log 11 + 4 * Real.log 41 + Real.log 4

def apertureNormalsNear {k : ℕ} (e d : ℝ) (D : Fin k → Aperture) (i j : Fin k) : Prop :=
  |(apertureFrame (D j) / apertureFrame (D i)).im| < e ^ d

namespace ExtendedLaw

/-- The finite normal-prediction step. Its entropy lists and intersection
estimate are derived from the physical sites; the only quantitative input
is the actual replacement loss on the two conditioned physical marginals. -/
theorem aperture_predictor_of_copy_replacement_control
    {S : PacketSystem} {B : ClassBounds} (hB : B.Valid) (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2}
    {C r u b η γ h error e₀ : ℝ}
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hh : 0 < h) (htime : S.t - r = 2 * h)
    (hu : u = (S.HP - S.t) / 2) (hbu : b ≤ u) (hη : 0 ≤ η)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (haspect : e₀ ≤ u - b)
    (hmargin : 40 * h + 4 * η + 4 * error + normalPredictionCost B C / S.ℓ < 2 * γ * e₀)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    (N : FiniteMenu (baseGridKey M b))
    (Times : FiniteMenu (fun O : Fin S.m => S.box (S.c O)))
    (Ibig : IsotropicMenu S u) (Ismall : IsotropicMenu S b)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω)
    (hshape : ∀ ω, 0 < p.probability ω → b ≤ (D (p.label ω)).b ∧
      (D (p.label ω)).b ≤ b + η ∧ u - 2 * h ≤ (D (p.label ω)).a)
    (hcontrol : (1 / 4 : ℝ) ≤ (p.copyLeft (fun ω => M.output (p.site ω))).eventMass
        (fun z : (Fin M.count × Ω) × Ω => ¬ apertureNormalsNear S.ε (4 * h) D (p.label z.1.2) (p.label z.2)) →
      ∀ hA : 0 < (p.copyLeft (fun ω => M.output (p.site ω))).eventMass
        (fun z : (Fin M.count × Ω) × Ω => ¬ apertureNormalsNear S.ε (4 * h) D (p.label z.1.2) (p.label z.2)),
      let A := fun z : (Fin M.count × Ω) × Ω => ¬ apertureNormalsNear S.ε (4 * h) D (p.label z.1.2) (p.label z.2)
      let qL := (p.copyLeft (fun ω => M.output (p.site ω))).condition A hA
      let qR := (p.copyRight (fun ω => M.output (p.site ω))).condition A hA
      (conditional (tableMeasure qL.probability) qL.site (fun z => Ibig.index (qL.site z)) -
        conditional (tableMeasure qL.probability) qL.site qL.label +
        S.ℓ * (2 * u - qL.meanWeight γ) ≤ 2 * error * S.ℓ) ∧
      (conditional (tableMeasure qR.probability) qR.site (fun z => Ismall.index (qR.site z)) -
        conditional (tableMeasure qR.probability) qR.site qR.label +
        S.ℓ * (2 * b - qR.meanWeight γ) ≤ 2 * error * S.ℓ)) :
    ∃ predict : Fin M.count → Fin k, (3 / 4 : ℝ) ≤ p.eventMass
      (fun ω => apertureNormalsNear S.ε (4 * h) D (predict (M.output (p.site ω))) (p.label ω)) := by
  let coarse := fun ω => M.output (p.site ω)
  let A := fun z : (Fin M.count × Ω) × Ω =>
    ¬ apertureNormalsNear S.ε (4 * h) D (p.label z.1.2) (p.label z.2)
  have hrt : r ≤ S.t := by linarith
  have hℓ := PacketSystem.logPrecision_pos hS
  have hfar : (p.copyLeft coarse).eventMass A < (1 / 4 : ℝ) := by
    by_contra! hfar
    have hA : 0 < (p.copyLeft coarse).eventMass A := lt_of_lt_of_le (by norm_num) hfar
    let qL := (p.copyLeft coarse).condition A hA
    let qR := (p.copyRight coarse).condition A hA
    let μ := tableMeasure qL.probability
    letI := tableMeasure_probability qL.probability qL.nonneg qL.total
    have hpositive := Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive qL.probability qL.nonneg
    have hfacts (z : (Fin M.count × Ω) × Ω) (hz : 0 < qL.probability z) :
        A z ∧ 0 < p.probability z.1.2 ∧ 0 < p.probability z.2 ∧
          M.output (p.site z.1.2) = z.1.1 ∧ M.output (p.site z.2) = z.1.1 := by
      obtain ⟨hAz, hcopy⟩ := (p.copyLeft coarse).condition_support A hA hz
      obtain ⟨hl, hr', hpl, hpr⟩ := p.copy_support coarse hcopy
      exact ⟨hAz, hpl, hpr, hl, hr'⟩
    have hupper (ω : Ω) (hω : 0 < p.probability ω) : (D (p.label ω)).a ≤ u := by
      rw [hu]
      exact (p.support ω hω).1.2.2
    have hshapeL (z : (Fin M.count × Ω) × Ω) (hz : 0 < qL.probability z) :
        (D (qL.label z)).b ≤ b + η ∧ (D (qL.label z)).a ≤ u :=
      ⟨(hshape _ (hfacts z hz).2.1).2.1, hupper _ (hfacts z hz).2.1⟩
    have hshapeR (z : (Fin M.count × Ω) × Ω) (hz : 0 < qR.probability z) :
        b ≤ (D (qR.label z)).b ∧ (D (qR.label z)).b ≤ b + η ∧ (D (qR.label z)).a ≤ u :=
      ⟨(hshape _ (hfacts z hz).2.2.1).1, (hshape _ (hfacts z hz).2.2.1).2.1,
        hupper _ (hfacts z hz).2.2.1⟩
    obtain ⟨hbig, hsmall⟩ := hcontrol hfar hA
    have hlower := qL.physical_coarse_lower_of_big_replacement hS hB.2.2.2.2.2.1
      hC hr hrt hu hγ hγ1 M Ibig hshapeL hbig
    have hinfo := qR.physical_coarse_information_upper_of_small_replacement hS
      hC hr hrt hbu hγ hγ1 M N Times Ismall hshapeR hsmall
    have hbase := qL.base_grid_entropy_given_aperture hS hC hrt hbu M N
      (fun z hz => (hshape _ (hfacts z hz).2.1).1)
    have hcL : (fun z => M.output (p.site z.1.2)) =ᵐ[μ] (fun z => z.1.1) :=
      hpositive.mono (fun z hz => (hfacts z hz).2.2.2.1)
    have hcR : (fun z => M.output (p.site z.2)) =ᵐ[μ] (fun z => z.1.1) :=
      hpositive.mono (fun z hz => (hfacts z hz).2.2.2.2)
    have hbL := hcL.mono (fun z hz => congrArg N.index hz)
    have hbR := hcR.mono (fun z hz => congrArg N.index hz)
    change _ ≤ conditional μ (fun z => M.output (p.site z.1.2)) (fun z => p.label z.1.2) at hlower
    rw [conditional_congr_ae μ hcL (Filter.EventuallyEq.rfl)] at hlower
    change conditional μ (fun z => N.index (M.output (p.site z.1.2))) (fun z => p.label z.1.2) ≤ _ at hbase
    rw [conditional_congr_ae μ hbL (Filter.EventuallyEq.rfl)] at hbase
    change information μ (fun z => M.output (p.site z.2)) (fun z => p.label z.2)
      (fun z => N.index (M.output (p.site z.2))) ≤ _ at hinfo
    rw [information_eq_conditional,
      conditional_congr_ae μ hcR hbR,
      conditional_congr_ae μ hcR ((Filter.EventuallyEq.rfl).prodMk hbR),
      ← information_eq_conditional] at hinfo
    have hinter := p.copied_normal_intersection_entropy hS hC hrt
      (show u - 2 * h ≤ u by linarith) (show (0 : ℝ) ≤ 4 * h by positivity) M
      (fun ω hω => (hshape ω hω).2.2) A hA (fun z hz => le_of_not_gt hz)
    change conditional μ (fun z => z.1.1) (fun z => (p.label z.1.2, p.label z.2)) ≤ _ at hinter
    have hswap := conditional_comp_injective μ (measurable_of_finite (fun z => z.1.1))
      (measurable_of_finite (fun z => (p.label z.1.2, p.label z.2))) Prod.swap Prod.swap_injective
    change conditional μ (fun z => z.1.1) (fun z => (p.label z.2, p.label z.1.2)) =
      conditional μ (fun z => z.1.1) (fun z => (p.label z.1.2, p.label z.2)) at hswap
    rw [← hswap] at hinter
    have hdep := p.copy_event_information_increment coarse N.index A hA
    have hlog : Real.log (1 / (p.copyLeft coarse).eventMass A) ≤ Real.log 4 := by
      apply Real.log_le_log (one_div_pos.mpr hA)
      apply (div_le_iff₀ hA).mpr
      nlinarith only [hfar]
    have hgap := normal_copy_entropy_gap μ (fun z => z.1.1) (fun z => p.label z.1.2)
      (fun z => p.label z.2) (fun z => N.index z.1.1)
      (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
      hlower hinfo hinter hbase (hdep.trans hlog)
    have hnorm : 2 * γ * (u - b) ≤ 40 * h + 2 * (1 + γ) * η + 4 * error +
        normalPredictionCost B C / S.ℓ := by
      apply (mul_le_mul_iff_left₀ hℓ).mp
      unfold normalPredictionCost
      field_simp [hℓ.ne']
      rw [htime] at hgap
      nlinarith only [hgap]
    have he0 := mul_le_mul_of_nonneg_left haspect (show 0 ≤ 2 * γ by positivity)
    have heta : 2 * (1 + γ) * η ≤ 4 * η := by nlinarith
    linarith
  exact p.exists_aperture_predictor coarse (apertureNormalsNear S.ε (4 * h) D) hfar

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
