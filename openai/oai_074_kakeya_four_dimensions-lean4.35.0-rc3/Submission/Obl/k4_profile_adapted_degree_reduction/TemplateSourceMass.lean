import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePartition
import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentTemplateGeometry
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowSourceCover
import Submission.Lib.K4PotentialStripAtlas.GaugeRefinementMass

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates

noncomputable section

/-- The two gauges of the actual strip parents are the gauges in the native
row certificates, with all frame fields unchanged. -/
theorem AtlasData.stripParent_gauge_frame {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (γ : Fin C → Fin W) (j : Fin C → ℕ) (R : Fin C → Po)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂) (i : Fin 2) :
    PlaneTemplateRefinement.nativeFrame
      (GaugeTemplateParents.gauge (d.stripParent T γ j R hj b) i) =
        gaugeFrame (d.frameOf T j b) i := by
  unfold GaugeTemplateParents.gauge gaugeFrame
  split_ifs <;> rfl

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Actual native whole-row certificates retain all the covered original
source mass in the precise template union consumed by the Width exit. -/
theorem AtlasData.Valid.sourceMass_le_template_cover
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    {m' : ℕ} (P : Fin d.C₂ → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q)
    (slope : Fin m' → ℝ) (ε : Fin d.C₂ → Fin 2 → ℝ)
    (K : ℝ) (codes : Finset (ℤ × ℤ)) (V : Fin d.C₂ → Set Ev)
    (hVF : ∀ b, V b ⊆ d.F₂ b)
    (hcert : ∀ b p, p ∈ V b → ∃ i : Fin 2, ∃ c ∈ codes,
      p.1 ∈ CoarsePlaneAssignments.assignment (gaugeFrame (d.frameOf T j b) i)
        (P b i) q slope (ε b i) K c) :
    d.sourceMass ω ν E γ V ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ Prod.fst ⁻¹'
        (⋃ i, GaugeTemplateParents.templateSet (d.stripParent T γ j R hj)
          P q slope ε K codes b i)) := by
  classical
  let p := d.stripParent T γ j R hj
  have hp : ∀ b, (p b).Valid Nk Mf Df (Nk ^ α) (r d.i) B E :=
    fun b => hd.stripParent hN hB hj b
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul' le_rfl
  calc
    originalLaw ν E (γ (d.Χ b)) (V b) ≤ ((ν (γ (d.Χ b))).prod volume) (V b) :=
      Measure.restrict_apply_le _ _
    _ ≤ ∑ i, ((ν (γ (d.Χ b))).prod volume)
        (GaugeTemplateParents.parent p P q slope ε K codes (b, i)).incidences := by
      apply GaugeTemplateParents.source_mass_le_parents p hp P q hP slope ε K codes V hVF
      intro b' x hx
      simpa only [p, d.stripParent_gauge_frame T γ j R hj] using hcert b' x hx
    _ = _ := GaugeTemplateParents.sum_parent_measure p P q hP slope ε K codes
      (fun b => (hp b).2.2.2.2.2.2.1) (fun b => (hp b).2.2.2.2.2.2.2.1) _ b

/-- The actual priority-parent mass cover can be restricted to the SAME
original terminal set. This retains the source needed for an atlas upgrade. -/
theorem AtlasData.Valid.sourceMass_le_template_parent_sum_on_H
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    {m' : ℕ} (P : Fin d.C₂ → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q)
    (slope : Fin m' → ℝ) (ε : Fin d.C₂ → Fin 2 → ℝ)
    (K : ℝ) (codes : Finset (ℤ × ℤ)) (V : Fin d.C₂ → Set Ev)
    (hVm : ∀ b, MeasurableSet (V b))
    (hVF : ∀ b, V b ⊆ d.F₂ b) (hVH : ∀ b, V b ⊆ H (γ (d.Χ b)))
    (hcert : ∀ b x, x ∈ V b → ∃ i : Fin 2, ∃ c ∈ codes,
      x.1 ∈ CoarsePlaneAssignments.assignment (gaugeFrame (d.frameOf T j b) i)
        (P b i) q slope (ε b i) K c) :
    d.sourceMass ω ν E γ V ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      ∑ i, ((ν (γ (d.Χ b))).prod volume)
        ((GaugeTemplateParents.parent (d.stripParent T γ j R hj)
          P q slope ε K codes (b,i)).incidences ∩ H (γ (d.Χ b))) := by
  classical
  let p := d.stripParent T γ j R hj
  have hp : ∀ b, (p b).Valid Nk Mf Df (Nk^α) (r d.i) B E :=
    fun b => hd.stripParent hN hB hj b
  have hPm b i : MeasurableSet (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences :=
    gauge_template_incidence_measurable p P q hP slope ε K codes
      (fun b => (hp b).2.2.2.2.2.2.1) (fun b => (hp b).2.2.2.2.2.2.2.1) b i
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul' le_rfl
  calc
    originalLaw ν E (γ (d.Χ b)) (V b) ≤ ((ν (γ (d.Χ b))).prod volume) (V b) :=
      Measure.restrict_apply_le _ _
    _ = (((ν (γ (d.Χ b))).prod volume).restrict (H (γ (d.Χ b)))) (V b) := by
      rw [Measure.restrict_apply (hVm b), inter_eq_left.mpr (hVH b)]
    _ ≤ ∑ i, (((ν (γ (d.Χ b))).prod volume).restrict (H (γ (d.Χ b))))
        (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences := by
      apply GaugeTemplateParents.source_mass_le_parents p hp P q hP slope ε K codes V hVF
      intro b' x hx
      simpa only [p, d.stripParent_gauge_frame T γ j R hj] using hcert b' x hx
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Measure.restrict_apply (hPm b i)

/-- Heavy narrow selections pay their explicit strip fraction, with no loss
for the number of base cells, slope codes or gauges. -/
theorem AtlasData.narrow_cover_mass {W C : ℕ} (d : AtlasData W C)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (γ : Fin C → Fin W) (Narrow V : Fin d.C₂ → Set Ev) (share : ENNReal)
    (hmass : ∀ b, share * originalLaw ν E (γ (d.Χ b)) (Narrow b) ≤
      originalLaw ν E (γ (d.Χ b)) (V b)) :
    share * d.sourceMass ω ν E γ Narrow ≤ d.sourceMass ω ν E γ V := by
  unfold AtlasData.sourceMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  calc
    share * (ENNReal.ofReal (ω (γ (d.Χ b))) * originalLaw ν E (γ (d.Χ b)) (Narrow b)) =
        ENNReal.ofReal (ω (γ (d.Χ b))) * (share * originalLaw ν E (γ (d.Χ b)) (Narrow b)) := by
      ring
    _ ≤ _ := mul_le_mul' le_rfl (hmass b)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
