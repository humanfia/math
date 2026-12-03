import Submission.Obl.k4_profile_adapted_degree_reduction.GroupedBroadSources
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupPreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.GeneralNarrowSourceCover
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateSourceMass

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1000000 in
/-- Narrow states of the prepared genuine groups are covered by the exact
global two-gauge template union. Their original retained strip fraction is
preserved without any loss for groups, cells, slope codes, or gauges. -/
theorem AtlasData.Valid.grouped_narrow_template_mass
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (keep : Fin d.C₂ → Prop)
    (hH : ∀ w, MeasurableSet (H w)) (width : ℝ) (Jg : Finset ℤ)
    {velocityMesh baseMesh stripWidth sep Krow Kround : ℝ} {n : ℕ}
    (hvelocityMesh : 0 < velocityMesh) (hbaseMesh : 0 < baseMesh)
    (hstripWidth : 0 ≤ stripWidth) (hn : 0 < n)
    (hKrow : 1 ≤ Krow) (hKround : 1 ≤ Kround) (hrow : 4 * Nk^α ≤ Krow)
    (hsmall : 2 * (baseMesh + 4 * stripWidth + 4 * Nk^α * (n : ℝ)⁻¹) ≤ 1)
    (hsep : Krow⁻¹ ≤ sep) (hscale : Nk^α * (2 * stripWidth + 2 * sep) ≤ velocityMesh)
    (density : Fin W → Ob → ENNReal) (hdensity : ∀ w, Measurable (density w))
    (hmap : ∀ w, Measure.map (obs (B w) (δ Nk L)) (originalLaw ν E w) =
      (volume.prod Measure.count).withDensity (density w))
    (angle : Fin W → (Ob × (Fin 2 → ℤ)) → ENNReal) (hangle : ∀ w, Measurable (angle w))
    (hmapG : ∀ w, Measure.map (fun p : Ev =>
        (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a / velocityMesh⌋)) (originalLaw ν E w) =
      ((volume.prod Measure.count).prod Measure.count).withDensity (angle w))
    (bad : Fin W → Set Ev) (θ aG ag stateShare stripShare : ENNReal)
    (hθ : θ ≠ 0) (hag : ag ≠ 0)
    (hgood : ∀ w p, p ∉ bad w →
      angle w (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a / velocityMesh⌋) ≤ aG ∧
      ag ≤ density w (obs (B w) (δ Nk L) p))
    (U : (Fin d.C₂ × Jg) → Set Ev)
    (hPrep : OriginalPreparedFamily (originalLaw ν E)
      (fun a : Fin d.C₂ × Jg => γ (d.Χ a.1)) (fun w => obs (B w) (δ Nk L))
      (d.groupSource T j R γ hj keep H width Jg)
      (fun a => d.nativeCell T j γ B (δ Nk L) baseMesh a.1) bad θ stateShare U)
    (hballBudget : ((q + 1 : ℕ) : ENNReal) * 9 * ((aG / ag) / θ) ≤ stripShare * stateShare) :
    stripShare * d.groupMass Jg ω ν E γ (fun a => U a ∩
      d.groupNarrowMask Jg ν E T j γ B (δ Nk L) baseMesh stripWidth stripShare U a) ≤
    ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * ((ν (γ (d.Χ b))).prod volume)
      (d.F₂ b ∩ Prod.fst ⁻¹' (⋃ i, GaugeTemplateParents.templateSet (d.stripParent T γ j R hj)
        (d.nativePotential T j) q (FiniteSlopePalette.slope n)
        (fun b _ => d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b)
        Kround (FiniteSlopePalette.codeRange Kround (2 * Nk^α)) b i)) ∧
    stripShare * d.groupMass Jg ω ν E γ (fun a => U a ∩
      d.groupNarrowMask Jg ν E T j γ B (δ Nk L) baseMesh stripWidth stripShare U a) ≤
    ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * ∑ i,
      ((ν (γ (d.Χ b))).prod volume)
        ((GaugeTemplateParents.parent (d.stripParent T γ j R hj)
          (d.nativePotential T j) q (FiniteSlopePalette.slope n)
          (fun b _ => d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b)
          Kround (FiniteSlopePalette.codeRange Kround (2 * Nk^α)) (b,i)).incidences ∩
            H (γ (d.Χ b))) := by
  classical
  let S := d.groupSource T j R γ hj keep H width Jg
  have hSf (a : Fin d.C₂ × Jg) : S a ⊆ d.F₂ a.1 := fun p hp => hp.2.1
  have hcert (a : Fin d.C₂ × Jg) := hd.original_narrow_source_cover_from_source
    hq hN hB hα hj a.1 (S a) (hd.groupSource_measurable hj keep hH width Jg a) (hSf a)
    hvelocityMesh hbaseMesh hstripWidth hn hKrow hKround hrow hsmall hsep hscale
    (density _) (hdensity _) (hmap _) (angle _) (hangle _) (hmapG _) (U a) (hPrep a).1
    θ aG ag stateShare stripShare hθ hag
    (show U a ⊆ S a ∩ {p | θ ≤ Submission.Lib.K4AngularCharge.labelShare
        (originalLaw ν E (γ (d.Χ a.1))) (obs (B (γ (d.Χ a.1))) (δ Nk L)) (S a) p} ∩
      {p | angle (γ (d.Χ a.1))
          (obs (B (γ (d.Χ a.1))) (δ Nk L) p, fun b => ⌊v p.1 b / velocityMesh⌋) ≤ aG ∧
        ag ≤ density (γ (d.Χ a.1)) (obs (B (γ (d.Χ a.1))) (δ Nk L) p)} from
      fun p hp => ⟨⟨(hPrep a).2.1 hp, ((hPrep a).2.2 p hp).1⟩,
        hgood _ p ((hPrep a).2.2 p hp).2.1⟩)
    (fun p hp => ((hPrep a).2.2 p hp).2.2.2) hballBudget
  choose V hVm hVU hVmass hVcert hVbroad using hcert
  have hVS (a : Fin d.C₂ × Jg) : V a ⊆ S a := fun p hp => (hPrep a).2.1 (hVU a hp)
  have hUnionF (a : Fin d.C₂) : d.groupUnion Jg V a ⊆ d.F₂ a := by
    intro p hp
    obtain ⟨g, hg⟩ := mem_iUnion.mp hp
    exact hSf (a, g) (hVS (a, g) hg)
  have hP (a : Fin d.C₂) (i : Fin 2) : (d.nativePotential T j a i).totalDegree ≤ q :=
    (NormalizedPotentialTests.normPotential_degree _ _).trans
      (hd.2.2.2.2.2.2.2.2.1 a).2.2.2.2.2.2.1
  have hstart : stripShare * d.groupMass Jg ω ν E γ (fun a => U a ∩
      d.groupNarrowMask Jg ν E T j γ B (δ Nk L) baseMesh stripWidth stripShare U a) ≤
      d.sourceMass ω ν E γ (d.groupUnion Jg V) := by
    calc
      _ ≤ d.groupMass Jg ω ν E γ V := by
        apply d.groupMass_retained_fraction Jg ω ν E γ _ V stripShare
        intro a
        exact hVmass a
      _ = d.sourceMass ω ν E γ (d.groupUnion Jg V) :=
        (d.groupUnion_mass hj keep width Jg V hVm hVS).symm
  have hUnionCert : ∀ b p, p ∈ d.groupUnion Jg V b → ∃ i : Fin 2,
      ∃ c ∈ FiniteSlopePalette.codeRange Kround (2 * Nk^α),
      p.1 ∈ CoarsePlaneAssignments.assignment (gaugeFrame (d.frameOf T j b) i)
        (d.nativePotential T j b i) q (FiniteSlopePalette.slope n)
        (d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b) Kround c := by
    intro b p hp
    obtain ⟨g,hg⟩ := mem_iUnion.mp hp
    exact hVcert (b,g) p hg
  constructor
  · apply hstart.trans
    exact hd.sourceMass_le_template_cover hN hB hj (d.nativePotential T j) hP
      (FiniteSlopePalette.slope n)
      (fun b _ => d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b)
      Kround (FiniteSlopePalette.codeRange Kround (2 * Nk^α)) (d.groupUnion Jg V)
      hUnionF hUnionCert
  · apply hstart.trans
    apply hd.sourceMass_le_template_parent_sum_on_H hN hB hj (d.nativePotential T j) hP
      (FiniteSlopePalette.slope n)
      (fun b _ => d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b)
      Kround (FiniteSlopePalette.codeRange Kround (2 * Nk^α)) (d.groupUnion Jg V)
      (d.groupUnion_measurable Jg V hVm) hUnionF ?_ hUnionCert
    intro b p hp
    obtain ⟨g,hg⟩ := mem_iUnion.mp hp
    exact (hVS (b,g) hg).1.2.2

end
end Submission.Obl.k4_profile_adapted_degree_reduction
