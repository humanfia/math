-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/UniformNominalCut.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/UniformNominalCut.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalCutLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LowOutput

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

noncomputable def systemCutRadius (B : ClassBounds) : ℝ := max B.R 3

noncomputable def PacketSystem.cutInput (S : PacketSystem) (B : ClassBounds)
    (bstar : ℝ) (V : E2) : E2 → ℂ :=
  velocityCutInput Finset.univ S.lam S.ρ0 S.Φ S.V S.X S.η S.co V (S.ε ^ bstar)
    (cutSourceRadius (systemCutRadius B) B.R)

/-- The phase used by the physical cut is the ACCEPTED mixed-decay phase
class, with the literal Gevrey envelope supplied by ClassBounds.Valid. -/
theorem PacketSystem.phaseHyp_of_envelope {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {A₀ : ℝ}
    (henv : ∀ k, B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) :
    PhaseHyp B.a₀ B.a₁ A₀ S.σ S.ζ S.Φ :=
  Submission.Obl.br3_packet_preliminary_rate.PacketSystem.phaseClass_mixed
    hS.2.2.2.2.2.2.2.1 henv

/-- A nontrivial local frequency forces the ORIGINAL root support scale
below the localizer velocity scale. This is derived, not a cut premise. -/
theorem PacketSystem.root_scale_le_nominal_velocity {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {r bstar : ℝ} (hr : 0 ≤ r)
    (hΛ : 1 ≤ S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) : S.ρ0 ≤ S.ε ^ bstar := by
  have he := hS.1
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos he _
  have hsc1 : S.ε ^ r ≤ 1 := Real.rpow_le_one he.le hS.2.1.le hr
  have hΛ0 : 1 ≤ S.lam * (S.ε ^ bstar) ^ 2 := hΛ.trans (by
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsc1 (sq_nonneg (S.ε ^ bstar))) hlam.le)
  have hs1 := Real.rpow_le_one_of_one_le_of_nonpos hΛ0 (by norm_num : -(1 : ℝ) / 2 ≤ 0)
  have heq : S.ε ^ bstar * (S.lam * (S.ε ^ bstar) ^ 2) ^ (-(1 : ℝ) / 2) = S.ρ0 := by
    simpa only [PacketSystem.ρ0, Real.rpow_zero, one_mul, zero_div, neg_zero, mul_one] using
      local_earlier_velocity_scale he hlam 0 bstar
  calc
    _ = _ := heq.symm
    _ ≤ S.ε ^ bstar := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hsv.le

/-- ONE set of constants supplies the actual central physical cut at
EVERY nominal localizer of EVERY system in the fixed original class.
The input norm is that of the literal fixed-margin source restriction;
the canonical coefficients and all errors test the SAME original input.
No cut existence premise remains. -/
theorem uniform_system_central_cut (B : ClassBounds) (hB : B.Valid) (P : ℝ) (hP : 0 < P) :
    ∃ (D C Q E : ℝ) (J : ℕ) (H : ℕ → ℝ),
      cutInputRadius (systemCutRadius B) B.R ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ E ∧
      0 < J ∧ (∀ k, 0 ≤ H k) ∧
      ∀ S : PacketSystem, S.InClass B → ∀ (r bstar Cr : ℝ) (V X : E2),
      0 ≤ r → 0 ≤ bstar →
      Cr ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2) →
      2 ≤ S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2) →
      HasCentralPhysicalCut (systemCutRadius B) D C Q E P J H B.M
        S.lam (S.ε ^ bstar) (S.ε ^ r) Cr
        ((S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2))
        V X S.Φ S.input (eLpNorm ((PacketSystem.cutInput S) B bstar V) 2 volume).toReal := by
  obtain ⟨A₀, hA₀, henv⟩ := hB.2.2.2.2.2.2
  have hR : 1 ≤ systemCutRadius B := hB.2.2.2.2.1.trans (le_max_left _ _)
  have hRη : 0 ≤ B.R := by linarith [hB.2.2.2.2.1]
  obtain ⟨D, C, Q, E, J, H, hRD, hD, hC, hQ, hE, hJ, hH, hcut⟩ :=
    uniform_central_cut (systemCutRadius B) B.R B.a₀ B.a₁ A₀ P hR hRη hB.1 hA₀ hP B.M
  refine ⟨D, C, Q, E, J, H, hRD, hD, hC, hQ, hE, hJ, hH, ?_⟩
  intro S hS r bstar Cr V X hr hb hCr hlam
  have he := hS.1
  have he1 := hS.2.1
  have hlamS : 0 < S.lam := by linarith [hS.2.2.1]
  have hρ : 0 < S.ρ0 := Real.rpow_pos_of_pos hlamS _
  have hρsv := PacketSystem.root_scale_le_nominal_velocity hS hr (by linarith :
    1 ≤ S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2))
  have hroot := hS.2.2.2.2.2.2.2.2.2.2.1
  have hh := hcut S.lam (S.ε ^ bstar) (S.ε ^ r) Cr V X
    (Real.rpow_pos_of_pos he bstar) (Real.rpow_le_one he.le he1.le hb)
    (Real.rpow_pos_of_pos he r) (Real.rpow_le_one he.le he1.le hr) hCr hlam
    S.σ hS.2.2.2.2.2.2.2.1.1 S.ζ S.Φ (PacketSystem.phaseHyp_of_envelope hS henv)
    _ rfl S.ρ0 hρ hρsv S.n Finset.univ S.V S.X S.η S.co
    (fun i _ => ⟨(hroot i).2.2.1.continuous, (hroot i).2.2.2.1⟩)
  have hin : (fun v => ∑ i ∈ (Finset.univ : Finset (Fin S.n)),
      S.co i * rootAtom S.lam S.ρ0 S.Φ (S.V i) (S.X i) (S.η i) v) = S.input := by
    funext v
    simp only [PacketSystem.input, synth, rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom, mul_assoc]
  exact hin ▸ hh

/-- The fixed-margin input of EVERY cut has its actual L2 energy bounded
by the literal source-cutoff coefficient energy. The constant is chosen
before the system, localizer center and velocity scale. -/
theorem uniform_system_cut_input_energy (B : ClassBounds) (hB : B.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B → ∀ (bstar : ℝ) (V : E2),
      (eLpNorm ((PacketSystem.cutInput S) B bstar V) 2 volume).toReal ^ 2 ≤
        C * ∑ i ∈ Finset.univ.filter (fun i => ‖S.V i - V‖ ≤
          cutSourceRadius (systemCutRadius B) B.R * S.ε ^ bstar), ‖S.co i‖ ^ 2 := by
  obtain ⟨A₀, hA₀, henv⟩ := hB.2.2.2.2.2.2
  have hR : 0 ≤ B.R := by linarith [hB.2.2.2.2.1]
  obtain ⟨C, hC, hb⟩ := uniform_velocity_cut_input_energy B.R B.a₀ B.a₁ A₀
    hR hB.1 hA₀ B.J B.M
  refine ⟨C, hC, ?_⟩
  intro S hS bstar V
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hρ : 0 < S.ρ0 := Real.rpow_pos_of_pos hlam _
  have hρ1 : S.ρ0 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hS.2.2.1.le (by norm_num)
  have hnat := Submission.Lib.BR3PacketAssembly.TimeBoxes.natural_scale_facts
    hlam hS.1 (t := 0) (by simpa only [zero_mul] using Real.log_nonneg hS.2.2.1.le)
  have hrecip : (S.lam * S.ρ0)⁻¹ = S.ρ0 := by
    simpa only [PacketSystem.ρ0, Submission.Lib.BR3PacketAssembly.TimeBoxes.velocityScale,
      Submission.Lib.BR3PacketAssembly.TimeBoxes.positionScale,
      zero_div, neg_zero, Real.rpow_zero, mul_one] using hnat.2.2.2.1
  have hcol := hS.2.2.2.2.2.2.2.2.1
  have hsep := hS.2.2.2.2.2.2.2.2.2.1
  have hroot := hS.2.2.2.2.2.2.2.2.2.2.1
  let col : Fin S.n → Fin B.J := fun i => ⟨S.col i, hcol i⟩
  exact hb S.lam hlam S.σ hS.2.2.2.2.2.2.2.1.1 S.ζ S.Φ
    (PacketSystem.phaseHyp_of_envelope hS henv) S.ρ0 hρ hρ1 S.n S.V S.X S.η col
    (fun i j hij hc => by
      have hh := hsep i j hij (congrArg Fin.val hc)
      simpa only [hrecip] using hh)
    (fun i => ⟨(hroot i).2.2.1, (hroot i).2.2.2.1, (hroot i).2.2.2.2⟩)
    S.co Finset.univ V (S.ε ^ bstar) (cutSourceRadius (systemCutRadius B) B.R)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
