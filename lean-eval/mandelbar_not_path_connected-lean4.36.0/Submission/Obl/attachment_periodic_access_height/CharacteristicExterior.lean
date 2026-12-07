import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicSide

/-!
# The exterior boundary of the characteristic side

Continuity of the canonical parameter coordinate suffices here; injectivity
or a parameter uniformization is not required.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma arg_rpt_of_half_turn (u : ℝ) {φ : ℝ} (hφ : φ ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    (rpt u φ).arg = 2 * Real.pi * φ := by
  rw [rpt, Complex.arg_exp]
  have him : (((u : ℂ) + 2 * Real.pi * φ * I) : ℂ).im = 2 * Real.pi * φ := by simp
  rw [him]
  apply (toIocMod_eq_self Real.two_pi_pos).mpr
  constructor <;> nlinarith [hφ.1, hφ.2, Real.pi_pos]

lemma parameter_angle_arg {c : ℂ} (hc : c ∉ Mandelbar) :
    ppar c = rpt (2 * green c 0) ((ppar c).arg / (2 * Real.pi)) := by
  rw [rpt, Complex.exp_add]
  have harg : (2 * Real.pi : ℂ) * ((ppar c).arg / (2 * Real.pi) : ℝ) =
      ((ppar c).arg : ℂ) := by
    have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    push_cast
    field_simp
  rw [harg, ← Complex.ofReal_exp, ← norm_ppar hc]
  exact (Complex.norm_mul_exp_arg_mul_I (ppar c)).symm

/-- An exterior parameter strictly inside the angular sector is an interior
point of the characteristic side. -/
lemma mem_interior_characteristicSide_of_angle {c : ℂ} (hc : c ∉ Mandelbar)
    {φ : ℝ} (hφ : φ ∈ Ioo ((371 : ℝ) / 1023) (404 / 1023))
    (heq : ppar c = rpt (2 * green c 0) φ) : c ∈ interior characteristicSide := by
  have harg : (ppar c).arg = 2 * Real.pi * φ := by
    rw [heq]
    apply arg_rpt_of_half_turn
    constructor <;> linarith [hφ.1, hφ.2]
  have hpparne : ppar c ≠ 0 := by rw [heq]; exact rpt_ne_zero _ _
  have hslit : ppar c ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, hpparne⟩
    rw [harg]
    have hφhalf : φ < 1 / 2 := by linarith [hφ.2]
    nlinarith [Real.pi_pos]
  have hpc : ContinuousAt ppar c :=
    continuousOn_ppar.continuousAt (isClosed_mandelbar.isOpen_compl.mem_nhds hc)
  have hac : ContinuousAt (fun a : ℂ => (ppar a).arg / (2 * Real.pi)) c :=
    ((Complex.continuousAt_arg hslit).comp hpc).div_const _
  have hv : (ppar c).arg / (2 * Real.pi) = φ := by
    rw [harg]
    field_simp
  have hnear := hac.eventually (isOpen_Ioo.mem_nhds (hv.symm ▸ hφ))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [isClosed_mandelbar.isOpen_compl.mem_nhds hc, hnear] with a ha haφ
  exact Or.inr ⟨ha, (ppar a).arg / (2 * Real.pi), haφ, parameter_angle_arg ha⟩

lemma normalized_rpt (u φ : ℝ) : rpt u φ / (‖rpt u φ‖ : ℂ) = rpt 0 φ := by
  rw [norm_rpt, rpt, Complex.exp_add, ← Complex.ofReal_exp]
  have hu : (Real.exp u : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero u
  rw [mul_div_cancel_left₀ _ hu]
  simp [rpt]

lemma parameter_phase_eq_of_angle {c : ℂ} {φ : ℝ}
    (heq : ppar c = rpt (2 * green c 0) φ) :
    ppar c / (‖ppar c‖ : ℂ) = rpt 0 φ := by
  rw [heq, normalized_rpt]

/-- The angular interval closes without adding any other exterior angle. -/
lemma closure_characteristicSide_angle {c : ℂ} (hc : c ∉ Mandelbar)
    (hcl : c ∈ closure characteristicSide) :
    ∃ φ ∈ Icc ((371 : ℝ) / 1023) (404 / 1023), ppar c = rpt (2 * green c 0) φ := by
  let K : Set ℂ := (fun φ : ℝ => rpt 0 φ) '' Icc ((371 : ℝ) / 1023) (404 / 1023)
  have hK : IsCompact K := isCompact_Icc.image (f := fun φ : ℝ => rpt 0 φ)
    (by unfold rpt; fun_prop)
  have hpc : ContinuousAt ppar c :=
    continuousOn_ppar.continuousAt (isClosed_mandelbar.isOpen_compl.mem_nhds hc)
  have hnz : (‖ppar c‖ : ℂ) ≠ 0 := by
    rw [norm_ppar hc]
    exact_mod_cast Real.exp_ne_zero (2 * green c 0)
  have hphase : ContinuousAt (fun a => ppar a / (‖ppar a‖ : ℂ)) c :=
    hpc.div (Complex.continuous_ofReal.continuousAt.comp hpc.norm) hnz
  have hfreq : ∃ᶠ a in 𝓝 c, ppar a / (‖ppar a‖ : ℂ) ∈ K := by
    have hf := (mem_closure_iff_frequently.mp hcl).and_eventually
      (isClosed_mandelbar.isOpen_compl.mem_nhds hc)
    apply hf.mono
    rintro a ⟨ha, haM⟩
    obtain ⟨φ, hφ, heq⟩ := (ha.resolve_left (fun h => haM h.1)).2
    exact ⟨φ, ⟨hφ.1.le, hφ.2.le⟩, (parameter_phase_eq_of_angle heq).symm⟩
  obtain ⟨φ, hφ, heq⟩ := hK.isClosed.mem_of_frequently_of_tendsto hfreq hphase
  change rpt 0 φ = ppar c / (‖ppar c‖ : ℂ) at heq
  refine ⟨φ, hφ, ?_⟩
  have heq' : ppar c = (‖ppar c‖ : ℂ) * rpt 0 φ := by
    rw [heq]
    exact (mul_div_cancel₀ _ hnz).symm
  rw [heq', norm_ppar hc]
  simp [rpt, Complex.exp_add, Complex.ofReal_exp]

/-- Away from the Mandelbar set, the candidate boundary consists only of
the two canonical parameter rays. -/
theorem frontier_characteristicSide_exterior {c : ℂ} (hc : c ∉ Mandelbar)
    (hf : c ∈ frontier characteristicSide) :
    ppar c = rpt (2 * green c 0) ((371 : ℝ) / 1023) ∨
      ppar c = rpt (2 * green c 0) ((404 : ℝ) / 1023) := by
  obtain ⟨φ, hφ, heq⟩ := closure_characteristicSide_angle hc hf.1
  by_cases hleft : φ = (371 : ℝ) / 1023
  · exact Or.inl (hleft ▸ heq)
  by_cases hright : φ = (404 : ℝ) / 1023
  · exact Or.inr (hright ▸ heq)
  have hφ' : φ ∈ Ioo ((371 : ℝ) / 1023) (404 / 1023) :=
    ⟨lt_of_le_of_ne hφ.1 (Ne.symm hleft), lt_of_le_of_ne hφ.2 hright⟩
  exact (hf.2 (mem_interior_characteristicSide_of_angle hc hφ' heq)).elim

end Submission.Obl.attachment_periodic_access_height
