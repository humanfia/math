/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/GlobalTemplateMenus.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.GaugeTemplateMenus

namespace Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing
open Submission.Lib.K4ChartLifting

noncomputable section

/-- The actual plane menu meeting ANY source has bounded cardinality.
In particular no extra base diameter is required for a deep original packet. -/
theorem global_nearbyPlanes_card (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} {W T m : ℕ}
      (p : α → StripParent W T) (P : α → MvPolynomial (Fin 3) ℝ),
      (∀ b, (P b).totalDegree ≤ q) →
      ∀ (slope : Fin m → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : α → ℝ) (K U : ℝ) (codes : Finset (ℤ × ℤ)) (S : Set Event) (b : α),
      1 ≤ K → 0 ≤ ε b → 0 ≤ U → 2 * U ≤ K →
      (∀ x ∈ (p b).incidences ∩ S,
        |((nativeFrame (p b)).normTraj x.1).2 3| ≤ U ∧
        |((nativeFrame (p b)).normTraj x.1).2 4| ≤ U ∧
        ∀ j, |TrajectoryPlaneTemplates.nativeBase (nativeFrame (p b)) x.1 (1 / 2) j| ≤ U) →
      C * K ^ (2 * q * (q + 1)) * (1 + U) ^ (2 * q * (q + 1)) * ε b <
        coeffL1 (PlaneTailTransport.higherPart (P b)) →
      (nearbyPlanes p P q slope ε K codes S b).card ≤ 9 * q := by
  obtain ⟨C, hC, hm⟩ := GlobalPlaneMenus.nonflat_global_template_codes_card q hq
  refine ⟨C, hC, ?_⟩
  intro α W T m p P hP slope hslope ε K U codes S b hK hε hU hUK hgeom hlarge
  classical
  let planes := nearbyPlanes p P q slope ε K codes S b
  have hh := hm (ι := planes) (nativeFrame (p b)) (P b) (hP b) K (ε b) U
    (fun i => decode codes i.val) hK hε hU hUK hlarge
    (fun i j hij => Subtype.ext (decode_injective codes hij)) ?_
  · simpa only [Fintype.card_coe] using hh
  · intro i
    obtain ⟨x, hx, hline⟩ := (Finset.mem_filter.mp i.property).2
    obtain ⟨k, hg, hc⟩ := CoarsePlaneAssignments.assignment_witness _ _ _ _ _ _ _ hline
    obtain ⟨hv0, hv1, hb⟩ := hgeom x hx
    exact ⟨slope k, x.1, hslope k, hg, hv0, hv1, hb, hc⟩

end

end Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement

namespace Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing CoordinateGauges
open Submission.Lib.K4ChartLifting

noncomputable section

/-- The actual two-gauge parent menu is bounded for every source, including
whole original fine packets. Only the original old-parent list is counted. -/
theorem global_parentMenu_card (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [DecidableEq α] {W T m : ℕ}
      (p : α → StripParent W T) (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ),
      (∀ b i, (P b i).totalDegree ≤ q) →
      ∀ (slope : Fin m → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : α → Fin 2 → ℝ) (K U : ℝ) (codes : Finset (ℤ × ℤ))
        (S : Set Event) (oldList : Finset α),
      1 ≤ K → 0 ≤ U → 2 * U ≤ K →
      (∀ b ∈ oldList, ∀ i : Fin 2, 0 ≤ ε b i) →
      (∀ b ∈ oldList, ∀ i : Fin 2, ∀ x ∈ (gauge (p b) i).incidences ∩ S,
        |((PlaneTemplateRefinement.nativeFrame (gauge (p b) i)).normTraj x.1).2 3| ≤ U ∧
        |((PlaneTemplateRefinement.nativeFrame (gauge (p b) i)).normTraj x.1).2 4| ≤ U ∧
        ∀ j, |TrajectoryPlaneTemplates.nativeBase
          (PlaneTemplateRefinement.nativeFrame (gauge (p b) i)) x.1 (1 / 2) j| ≤ U) →
      (∀ b ∈ oldList, ∀ i : Fin 2,
        C * K ^ (2 * q * (q + 1)) * (1 + U) ^ (2 * q * (q + 1)) * ε b i <
          coeffL1 (PlaneTailTransport.higherPart (P b i))) →
      (parentMenu p P q slope ε K codes S oldList).card ≤ oldList.card * (18 * q) := by
  obtain ⟨C, hC, hm⟩ := PlaneTemplateRefinement.global_nearbyPlanes_card q hq
  refine ⟨C, hC, ?_⟩
  intro α inst W T m p P hP slope hslope ε K U codes S oldList hK hU hUK hε hgeom hlarge
  have hh := parentMenu_card p P q slope ε K codes S oldList
    (Q := 9 * q) (fun b hb i => hm (fun b => gauge (p b) i) (fun b => P b i)
      (fun b => hP b i) slope hslope (fun b => ε b i) K U codes S b hK
      (hε b hb i) hU hUK (hgeom b hb i) (hlarge b hb i))
  convert hh using 1 <;> congr 1 <;> omega

end

end Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
