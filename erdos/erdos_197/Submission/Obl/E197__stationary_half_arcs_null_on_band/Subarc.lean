import Submission.Lib.LayerHalfArcs
import Submission.Lib.ResidueArcs
import Submission.Lib.PhaseFlows.Slopes

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs
open Submission.Lib.PhaseFlows Submission.Lib.ResidueArcs
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
noncomputable section

abbrev Angle := AddCircle (1 : ℝ)

def openArc (a b : ℝ) : Set Angle :=
  ((↑) : ℝ → Angle) '' Ioo a b

theorem isOpen_openArc (a b : ℝ) : IsOpen (openArc a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- The residues on which the indicated arc carries the same colour throughout the band. -/
def pureResidues (m : Model) (lo hi : ℝ) (γ : ℕ →₀ ℤ) (c : Bool) (a b : ℝ) : Set Phase :=
  {s | ∀ᵐ x ∂volume.restrict (Ioo lo hi), ∀ᵐ p ∂fibreLaw m s,
    characterValue γ p ∈ openArc a b → weight m.law m.haar false (x,p) = if c then 0 else 1}

theorem measurableSet_pureResidues (m : Model) (lo hi : ℝ) (γ : ℕ →₀ ℤ) (c : Bool) (a b : ℝ) :
    MeasurableSet (pureResidues m lo hi γ c a b) := by
  let μ := (volume : Measure ℝ).restrict (Ioo lo hi)
  let S : Set (ℝ × Phase) := {z | characterValue γ z.2 ∈ openArc a b →
    weight m.law m.haar false z = if c then 0 else 1}
  have hS : MeasurableSet S := by
    apply MeasurableSet.imp
    · exact ((continuous_characterValue γ).measurable.comp measurable_snd) (isOpen_openArc a b).measurableSet
    · exact measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toReal measurable_const
  let := fibre_markov m
  let κ : Kernel Phase (ℝ × Phase) := (Kernel.const _ μ) ×ₖ (fibre m)
  convert (κ.measurable_coe hS.compl) (measurableSet_singleton 0) using 1
  ext s
  change (∀ᵐ x ∂μ, ∀ᵐ p ∂fibre m s, (x,p) ∈ S) ↔ κ s Sᶜ = 0
  rw [← Measure.ae_prod_iff_ae_ae (p := fun z ↦ z ∈ S) hS]
  change (μ.prod (fibre m s)) Sᶜ = 0 ↔ _
  rw [show κ s = μ.prod (fibre m s) from Kernel.prod_apply _ _ s]

/-- The two-carry case and the case with a boundary at zero. -/
def usableArc (a b : ℝ) : Prop :=
  (0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 2*a-b < 0 ∧ 1 < 2*b-a) ∨ (a = 1/2 ∧ b = 1)

private theorem exists_two_carry_subinterval {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) :
    ∃ a b : ℚ, t < (a : ℝ) ∧ (b : ℝ) < t+1/2 ∧ usableArc a b := by
  let ε := min t (1/2-t) / 4
  have he : 0 < ε := div_pos (lt_min ht (sub_pos.mpr ht')) (by norm_num)
  have he₁ : 4*ε ≤ t := by dsimp [ε]; linarith [min_le_left t (1/2-t)]
  have he₂ : 4*ε ≤ 1/2-t := by dsimp [ε]; linarith [min_le_right t (1/2-t)]
  obtain ⟨a, hta, ha⟩ := exists_rat_btwn (show t < t+ε by linarith)
  obtain ⟨b, hb, hbt⟩ := exists_rat_btwn (show t+1/2-ε < t+1/2 by linarith)
  exact ⟨a,b,hta,hbt,Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

private theorem mem_arc_of_dif {w t : ℝ} (h : w - t ∈ Ioo (0 : ℝ) (1 / 2)) :
    ((w : Angle) - (t : Angle)) ∈ openArc 0 (1 / 2) :=
  ⟨w-t,h, AddCircle.coe_sub ..⟩

private theorem not_mem_arc_of_dif {w t : ℝ} (h : w - t ∈ Ioo (1 / 2 : ℝ) 1) :
    ((w : Angle) - (t : Angle)) ∉ openArc 0 (1 / 2) := by
  rintro ⟨v,hv,hv'⟩
  rw [← AddCircle.coe_sub] at hv'
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
    (a := (0 : ℝ)) (x := v) (y := w-t)
    ⟨hv.1.le, by linarith [hv.2]⟩ ⟨by linarith [h.1], by linarith [h.2]⟩).mp hv'
  linarith [hv.2,h.1]

/-- Take a shared rational subarc without making a measurable choice of the original cut. -/
theorem exists_usableArc_of_stationary {m : Model} {lo hi : ℝ} {s : Phase}
    {γ : ℕ →₀ ℤ} {θ : Angle}
    (h : ∀ᵐ x ∂volume.restrict (Ioo lo hi), ArcAt m s x γ θ) :
    ∃ (c : Bool) (a b : ℚ), usableArc a b ∧ s ∈ pureResidues m lo hi γ c a b := by
  classical
  let t : ℝ := AddCircle.equivIco (1 : ℝ) 0 θ
  have ht₀ : 0 ≤ t := (AddCircle.equivIco (1 : ℝ) 0 θ).2.1
  have ht₁ : t < 1 := by simpa [t] using (AddCircle.equivIco (1 : ℝ) 0 θ).2.2
  have hθ : (t : Angle) = θ := AddCircle.coe_equivIco
  have inside (a b : ℚ) (hu : usableArc a b)
      (ht : ∀ w ∈ Ioo (a : ℝ) b, (w : Angle) - θ ∈ openArc 0 (1/2)) :
      ∃ (c : Bool) (a b : ℚ), usableArc a b ∧ s ∈ pureResidues m lo hi γ c a b := by
    refine ⟨false,a,b,hu,?_⟩
    filter_upwards [h] with x hx
    filter_upwards [hx] with p hp hmem
    obtain ⟨w,hw,hw'⟩ := hmem
    exact hp.trans (indicator_of_mem (hw' ▸ ht w hw) _)
  have outside (a b : ℚ) (hu : usableArc a b)
      (ht : ∀ w ∈ Ioo (a : ℝ) b, (w : Angle) - θ ∉ openArc 0 (1/2)) :
      ∃ (c : Bool) (a b : ℚ), usableArc a b ∧ s ∈ pureResidues m lo hi γ c a b := by
    refine ⟨true,a,b,hu,?_⟩
    filter_upwards [h] with x hx
    filter_upwards [hx] with p hp hmem
    obtain ⟨w,hw,hw'⟩ := hmem
    exact hp.trans (indicator_of_notMem (hw' ▸ ht w hw) _)
  have hbound : usableArc ((1/2 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := Or.inr (by norm_num)
  rcases ht₀.eq_or_lt with hz | hpos
  · apply outside (1/2) 1 hbound
    intro w hw
    norm_num at hw
    rw [← hθ, ← hz]
    exact not_mem_arc_of_dif (by simpa using hw)
  rcases lt_trichotomy t (1/2) with hlt | heq | hgt
  · obtain ⟨a,b,hta,hbt,hu⟩ := exists_two_carry_subinterval hpos hlt
    apply inside a b hu
    intro w hw
    rw [← hθ]
    exact mem_arc_of_dif ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · apply inside (1/2) 1 hbound
    intro w hw
    norm_num at hw
    rw [← hθ, heq]
    exact mem_arc_of_dif ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · obtain ⟨a,b,hta,hbt,hu⟩ := exists_two_carry_subinterval
        (show 0 < t-1/2 by linarith) (by linarith)
    apply outside a b hu
    intro w hw
    have hper : ((t-1 : ℝ) : Angle) = θ := by rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, hθ]
    rw [← hper]
    exact not_mem_arc_of_dif ⟨by linarith [hw.1], by linarith [hw.2]⟩

theorem stationary_null_of_pureResidues_null (m : Model) (lo hi : ℝ)
    (hn : ∀ (γ : ℕ →₀ ℤ), NontrivialOnConnected m γ → ∀ (c : Bool) (a b : ℚ),
      usableArc a b → m.ordinaryHaar (pureResidues m lo hi γ c a b) = 0) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ (γ : ℕ →₀ ℤ) (θ : Angle), NontrivialOnConnected m γ →
      ¬ (∀ᵐ x ∂volume.restrict (Ioo lo hi), ArcAt m s x γ θ) := by
  have h (γ : ℕ →₀ ℤ) (c : Bool) (a b : ℚ) : ∀ᵐ s ∂m.ordinaryHaar,
      NontrivialOnConnected m γ → usableArc a b → s ∉ pureResidues m lo hi γ c a b := by
    by_cases hg : NontrivialOnConnected m γ
    · by_cases hu : usableArc a b
      · exact (measure_eq_zero_iff_ae_notMem.mp (hn γ hg c a b hu)).mono fun _ hs _ _ ↦ hs
      · exact .of_forall fun _ _ h' ↦ (hu h').elim
    · exact .of_forall fun _ h' ↦ (hg h').elim
  filter_upwards [ae_all_iff.mpr fun γ ↦ ae_all_iff.mpr fun c ↦
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (h γ c a)] with s hs γ θ hg hbad
  obtain ⟨c,a,b,hu,hpur⟩ := exists_usableArc_of_stationary hbad
  exact hs γ c a b hg hu hpur

end
end Submission.Obl.E197__stationary_half_arcs_null_on_band
