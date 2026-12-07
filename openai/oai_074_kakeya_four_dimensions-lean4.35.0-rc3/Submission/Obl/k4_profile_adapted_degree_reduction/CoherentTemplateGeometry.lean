import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentTemplateChoice

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing Submission.Lib.K4FinitePlankAtlases
open Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
open scoped RealInnerProductSpace

noncomputable section

/-- A two-gauge plane normal expressed in the ORIGINAL fragment frame. -/
def templateNormal (K : ℝ) (codes : Finset (ℤ × ℤ)) (i : Fin (2*codes.card)) : P2 :=
  let n := CoarsePlaneAssignments.normal K
    (PlaneTemplateRefinement.decode codes (GaugeTemplateParents.split codes i).2)
  if (GaugeTemplateParents.split codes i).1 = 0 then n else swapPlane n

def templateOffset (K : ℝ) (codes : Finset (ℤ × ℤ)) (i : Fin (2*codes.card)) : ℝ :=
  CoarsePlaneAssignments.offset K
    (PlaneTemplateRefinement.decode codes (GaugeTemplateParents.split codes i).2)

theorem norm_templateNormal (K : ℝ) (codes : Finset (ℤ × ℤ)) (i : Fin (2*codes.card)) :
    ‖templateNormal K codes i‖ = 1 := by
  unfold templateNormal
  split_ifs <;> simp only [norm_swapPlane, CoarsePlaneAssignments.norm_normal]

/-- Measurability of the actual priority assignment uses only the old
measurable chart sets and the polynomial template predicates. -/
theorem gauge_template_incidence_measurable {ι : Type} {W T m : ℕ}
    (p : ι → StripParent W T) (P : ι → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m → ℝ)
    (ε : ι → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (hAm : ∀ b, MeasurableSet (p b).trajectories)
    (hFm : ∀ b, MeasurableSet (p b).incidences) (b : ι) (i : Fin (2*codes.card)) :
    MeasurableSet (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences := by
  rw [GaugeTemplateParents.parent_incidences]
  exact (hFm b).inter ((measurableSet_firstAssignment _
    (GaugeTemplateParents.templateSet_measurable p P q hP slope ε K codes hAm b) i).preimage
      measurable_fst)

/-- Actual priority-assigned template incidences lie in their advertised
unit-normal strip in the ORIGINAL frame, in either coordinate gauge. -/
theorem template_strip_in_original_frame {ι : Type} {W T m : ℕ}
    (p : ι → StripParent W T) (P : ι → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : ι → Fin 2 → ℝ)
    (K U : ℝ) (codes : Finset (ℤ × ℤ)) (hK : 0 < K) (hU : 0 ≤ U)
    (hvel : ∀ b i l, l ∈ (p b).trajectories →
      |((PlaneTemplateRefinement.nativeFrame (GaugeTemplateParents.gauge (p b) i)).normTraj l).2 3| ≤ U)
    (b : ι) (i : Fin (2*codes.card)) {x : Ev}
    (hx : x ∈ (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences) :
    |inner ℝ (CoarsePlaneAssignments.nativeVelocity (PlaneTemplateRefinement.nativeFrame (p b)) x.1)
      (templateNormal K codes i)-templateOffset K codes i| ≤ (1+U)/K := by
  rw [GaugeTemplateParents.parent_incidences] at hx
  have hline : x.1 ∈ (p b).trajectories ∧
      x.1 ∈ CoarsePlaneAssignments.assignment
        (PlaneTemplateRefinement.nativeFrame (GaugeTemplateParents.gauge (p b)
          (GaugeTemplateParents.split codes i).1))
        (P b (GaugeTemplateParents.split codes i).1) q slope
        (ε b (GaugeTemplateParents.split codes i).1) K
        (PlaneTemplateRefinement.decode codes (GaugeTemplateParents.split codes i).2) := hx.2.1
  have hstrip := CoarsePlaneAssignments.assignment_strip _ _ q slope _ K U _
    hK hU hline.2 (hvel b _ x.1 hline.1)
  rw [← CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity] at hstrip
  by_cases hi : (GaugeTemplateParents.split codes i).1 = 0
  · simpa only [templateNormal, templateOffset, GaugeTemplateParents.gauge, if_pos hi] using hstrip
  · simp only [GaugeTemplateParents.gauge, if_neg hi] at hstrip
    change |inner ℝ (CoarsePlaneAssignments.nativeVelocity
        (swapFrame (PlaneTemplateRefinement.nativeFrame (p b))) x.1)
        (CoarsePlaneAssignments.normal K
          (PlaneTemplateRefinement.decode codes (GaugeTemplateParents.split codes i).2))-
        templateOffset K codes i| ≤ _ at hstrip
    rw [swapFrame_nativeVelocity] at hstrip
    unfold templateNormal
    rw [if_neg hi, ← inner_swapPlane _ (swapPlane _), swapPlane_involutive]
    exact hstrip

/-- Choose one actual coherent native strip per original fragment. Empty
fragments receive a harmless unit normal and the empty source. -/
theorem exists_coherent_template_sources {ι : Type} [Fintype ι] {W T m : ℕ}
    (p : ι → StripParent W T) (P : ι → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (q : ℕ) (slope : Fin m → ℝ) (ε : ι → Fin 2 → ℝ)
    (K U : ℝ) (codes : Finset (ℤ × ℤ)) (S : ι → Set Ev) (μ : ι → Measure Ev)
    (hK : 0 < K) (hU : 0 ≤ U)
    (hvel : ∀ b i l, l ∈ (p b).trajectories →
      |((PlaneTemplateRefinement.nativeFrame (GaugeTemplateParents.gauge (p b) i)).normTraj l).2 3| ≤ U)
    (hSm : ∀ b, MeasurableSet (S b))
    (hPm : ∀ b i, MeasurableSet
      (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences)
    (hcard : ∀ b, (activeTemplateMenu p P q slope ε K codes S b).card ≤ 18*q) :
    ∃ (V : ι → Set Ev) (normal : ι → P2) (offset : ι → ℝ),
      (∀ b, MeasurableSet (V b)) ∧ (∀ b, V b ⊆ (p b).incidences ∩ S b) ∧
      (∀ b, ‖normal b‖ = 1) ∧
      (∀ b x, x ∈ V b →
        |inner ℝ (CoarsePlaneAssignments.nativeVelocity (PlaneTemplateRefinement.nativeFrame (p b)) x.1)
          (normal b)-offset b| ≤ (1+U)/K) ∧
      ∀ b, (∑ i, μ b ((GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b)) ≤
        (18*q : ℕ)*μ b (V b) := by
  classical
  obtain ⟨select,hselect⟩ := choose_one_template_per_fragment p P q slope ε K codes S μ hcard
  let V b := (select b).elim ∅
    (fun i => (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b)
  let normal b := (select b).elim (CoarsePlaneAssignments.normal K (0,0)) (templateNormal K codes)
  let offset b := (select b).elim 0 (templateOffset K codes)
  refine ⟨V, normal, offset, ?_, ?_, ?_, ?_, hselect⟩
  · intro b
    cases hs : select b with
    | none => exact (by simpa only [V,hs,Option.elim_none] using MeasurableSet.empty)
    | some i => exact (by simpa only [V,hs,Option.elim_some] using (hPm b i).inter (hSm b))
  · intro b x hx
    cases hs : select b with
    | none => simpa only [V,hs,Option.elim_none,Set.mem_empty_iff_false] using hx
    | some i =>
      have hx' : x ∈ (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b := by
        simpa only [V,hs,Option.elim_some] using hx
      have hxp := hx'.1
      rw [GaugeTemplateParents.parent_incidences] at hxp
      exact ⟨hxp.1,hx'.2⟩
  · intro b
    cases hs : select b with
    | none => simpa only [normal,hs,Option.elim_none] using CoarsePlaneAssignments.norm_normal K (0,0)
    | some i => simpa only [normal,hs,Option.elim_some] using norm_templateNormal K codes i
  · intro b x hx
    cases hs : select b with
    | none => simpa only [V,hs,Option.elim_none,Set.mem_empty_iff_false] using hx
    | some i =>
      have hx' : x ∈ (GaugeTemplateParents.parent p P q slope ε K codes (b,i)).incidences ∩ S b := by
        simpa only [V,hs,Option.elim_some] using hx
      simpa only [normal,offset,hs,Option.elim_some] using
        template_strip_in_original_frame p P q slope ε K U codes hK hU hvel b i hx'.1

end
end Submission.Obl.k4_profile_adapted_degree_reduction
