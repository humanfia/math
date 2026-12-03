import Submission.Obl.k4_profile_adapted_degree_reduction.PreparedNativeGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupedManyBroadSources
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowPowerScales

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

/-- An actual broad original source family. Each witness comes from the same
original own-intercept group as its source event, and all group and cell
references retain their original laws. The union, not an assumed single group,
carries the stated original weighted mass. -/
def AtlasData.BroadOriginalGroupsAt {W C : ℕ} (d : AtlasData W C)
    (Nk α e g : ℝ) (q : ℕ) (hq : 2 ≤ q)
    (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W)
    (R : Fin C → Po) (H : Fin W → Set Ev) (B ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (aL baseMesh : ℝ) (bad : Fin W → Set Ev) : Prop :=
  ∃ hfin : ∀ w, IsFiniteMeasure (originalLaw ν E w),
  letI : ∀ w, IsFiniteMeasure (originalLaw ν E w) := hfin
  let mesh := Nk^(-(narrowPowerCost q : ℝ)*g)
  let width := 4*d.originalFitError Nk r T α e
  let θ := ENNReal.ofReal (Nk^(-20*α))
  ∃ G : Finset ℤ, ∃ U V : (Fin d.C₂ × G) → Set Ev,
    OriginalPreparedFamily (originalLaw ν E)
      (fun a : Fin d.C₂ × G => γ (d.Χ a.1)) (fun w => obs (B w) aL)
      (d.groupSource T j R γ hj (fun _ => True) H width G)
      (fun a => d.nativeCell T j γ B aL baseMesh a.1) bad θ θ U ∧
    (∀ a, MeasurableSet (V a) ∧ V a ⊆ U a ∧
      (∀ p ∈ V a, d.ManyJetsAt (2*q+1) Nk α e r T j γ B aL baseMesh mesh q hq a.1 (U a) p) ∧
      V a ⊆ U a \ d.groupNarrowMask G ν E T j γ B aL baseMesh mesh θ U a ∧
      (originalLaw ν E (γ (d.Χ a.1))).restrict (V a) =
        (originalLaw ν E (γ (d.Χ a.1))).restrict
          (U a \ d.groupNarrowMask G ν E T j γ B aL baseMesh mesh θ U a)) ∧
    ENNReal.ofReal (Nk^(-4*α)) ≤ d.sourceMass ω ν E γ (d.groupUnion G V) ∧
    (∀ b, MeasurableSet (d.groupUnion G V b) ∧
      d.groupUnion G V b ⊆ d.selectedEvents (fun _ => True) γ H b)

/-- Legacy choice: the source grid has the same width as the strip test. -/
abbrev AtlasData.BroadOriginalGroups {W C : ℕ} (d : AtlasData W C)
    (Nk α e g : ℝ) (q : ℕ) (hq : 2 ≤ q)
    (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ) (γ : Fin C → Fin W)
    (R : Fin C → Po) (H : Fin W → Set Ev) (B ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (aL : ℝ) (bad : Fin W → Set Ev) : Prop :=
  d.BroadOriginalGroupsAt Nk α e g q hq r T j γ R H B ω ν E hj aL
    (Nk^(-(narrowPowerCost q : ℝ)*g)) bad

end
end Submission.Obl.k4_profile_adapted_degree_reduction
