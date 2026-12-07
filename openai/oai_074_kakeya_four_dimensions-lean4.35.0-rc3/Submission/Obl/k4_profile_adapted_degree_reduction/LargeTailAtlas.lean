import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasSelection
import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasReplacement
import Submission.Obl.k4_profile_adapted_degree_reduction.FitBudget
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowStateCertificates

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- A retained half of the original mass is a genuine atlas at doubled slack.
The original parent map, assignments and terminal/deeper lists are retained. -/
theorem AtlasData.Valid.mask_of_half_mass
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hgap : 2 ≤ Nk^α) (keep : Fin d.C₂ → Prop)
    (hmass : ENNReal.ofReal (Nk^(-α)*κ⁻¹/32) ≤ (d.mask keep).mass ω ν γ H) :
    (d.mask keep).Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q (2*α) e
      C lev γ j R A F H := by
  have hd' := hd.mono_slack hN hκ hB (show α ≤ 2*α by linarith)
  apply hd'.mask (by linarith) keep
  apply le_trans (half_original_floor (zero_lt_one.trans_le hN) hκ ?_) hmass
  simpa only [show 2*α-α = α by ring] using hgap

/-- A nonempty original masked incidence identifies an actually retained label. -/
theorem AtlasData.mask_nonempty_iff {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (b : Fin d.C₂) :
    ((d.mask keep).F₂ b).Nonempty ↔ keep b ∧ (d.F₂ b).Nonempty := by
  classical
  by_cases hb : keep b <;> simp [AtlasData.mask, hb]

/-- At every retained label both normalized gauge potentials, and hence the
higher-part mass, are precisely those of the unmasked original atlas. -/
theorem AtlasData.mask_nativePotential {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (b : Fin d.C₂) (hb : keep b) (i : Fin 2) :
    (d.mask keep).nativePotential T j b i = d.nativePotential T j b i := by
  classical
  simp only [AtlasData.nativePotential, AtlasData.frameOf, AtlasData.mask, ite_eq_left hb]

theorem AtlasData.mask_higherMass {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (b : Fin d.C₂) (hb : keep b) :
    (d.mask keep).higherMass T j b = d.higherMass T j b := by
  classical
  simp only [AtlasData.higherMass, AtlasData.frameOf, AtlasData.mask, ite_eq_left hb]

/-- Every actual nonempty label of the doubled-slack mask retains the
original high-tail inequality, weakened only by the larger chart slack. -/
theorem AtlasData.mask_large_tail {W C : ℕ} (d : AtlasData W C)
    {Nk α e : ℝ} {q : ℕ} (T : ℕ → ℕ) (j : Fin C → ℕ) (r : ℕ → ℝ)
    (keep : Fin d.C₂ → Prop) (hN : 1 ≤ Nk) (hα : 0 ≤ α)
    (hlarge : ∀ b, keep b →
      δ Nk (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*α)*d.higherMass T j b) :
    ∀ b, ((d.mask keep).F₂ b).Nonempty →
      δ Nk (r (d.mask keep).i+(e/2)*(Real.log ((2 : ℝ)^T (d.mask keep).i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*(2*α))*(d.mask keep).higherMass T j b := by
  intro b hb
  have hk := ((d.mask_nonempty_iff keep b).mp hb).1
  rw [d.mask_higherMass keep T j b hk]
  have hM : 0 ≤ d.higherMass T j b :=
    Submission.Lib.K4ChartLifting.coeffL1_nonneg _
  apply (hlarge b hk).trans_le
  gcongr
  nlinarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
