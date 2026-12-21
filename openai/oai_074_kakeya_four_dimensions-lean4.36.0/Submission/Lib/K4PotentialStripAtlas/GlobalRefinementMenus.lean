/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/GlobalRefinementMenus.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.NativeChartBounds
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripNearbyMultiplicity

namespace Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Narrowing CoordinateGauges
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

open Classical in
/-- The genuine two-gauge strip fragments meeting any original source have
bounded multiplicity. The plane labels are global; only midpoint bins use
the ordinary base diameter at the strip radius. -/
theorem global_refined_multiplicity (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α] {W T m M D Mg Dg H : ℕ}
      {N κ depth δ : ℝ} {B : Fin W → ℝ} {E : Fin W → Set Event}
      (p : α → StripParent W T), (∀ b, (p b).Valid N M D κ depth B E) →
      1 ≤ κ → ∀ (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ),
      (∀ b i, (P b i).totalDegree ≤ q) →
      ∀ (slope : Fin m → ℝ), (∀ i, |slope i| ≤ 1) →
      ∀ (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)) (bins : ℕ),
      (∀ a, (parent p P q slope ε K codes a).Valid N Mg Dg κ depth B E) →
      ∀ (S : Set Event) (oldList : Finset α)
        (x0 : α × Fin (2 * codes.card) → Fin 3 → ℝ),
      1 ≤ K → 4 * κ ≤ K → 0 ≤ δ →
      (∀ b ∈ oldList, ∀ i : Fin 2, 0 ≤ ε b i) →
      (∀ b x, x ∈ (p b).incidences ∩ S → b ∈ oldList) →
      (∀ b ∈ oldList, ∀ i : Fin 2,
        C * K ^ (2 * q * (q + 1)) * (1 + 2 * κ) ^ (2 * q * (q + 1)) * ε b i <
          coeffL1 (PlaneTailTransport.higherPart (P b i))) →
      (∀ a ∈ parentMenu p P q slope ε K codes S oldList,
        ∀ x ∈ (parent p P q slope ε K codes a).incidences ∩ S, ∀ j,
          |x0 a j - PacketBaseDiameter.baseAt
            (PlaneTemplateRefinement.nativeFrame (parent p P q slope ε K codes a)) x.1 x.2 j| ≤ δ) →
      2 * δ + δ * (4 * κ + (⌈1 + 2 * κ⌉₊ : ℝ) * K⁻¹) ≤ (H : ℝ) * K⁻¹ →
      (Finset.univ.filter (fun a : (refinement (α := α) K (2 * κ) codes bins).Label =>
        ((refinement K (2 * κ) codes bins).incidence (parent p P q slope ε K codes) a ∩ S).Nonempty)).card ≤
        oldList.card * (18 * q * (2 * (⌈1 + 2 * κ⌉₊ + H) + 1)) := by
  obtain ⟨C, hC, hm⟩ := global_parentMenu_card_of_valid q hq
  refine ⟨C, hC, ?_⟩
  intro α inst W T m M D Mg Dg H N κ depth δ B E p hp hκ P hP slope hslope ε K codes bins
    hpG S oldList x0 hK hκK hδ hε hknown hlarge hbase hsmall
  classical
  let pt := parent p P q slope ε K codes
  let d := refinement (α := α) K (2 * κ) codes bins
  let parents := parentMenu p P q slope ε K codes S oldList
  have hpcard : parents.card ≤ oldList.card * (18 * q) :=
    hm p hp hκ P hP slope hslope ε K codes S oldList hK hκK hε hlarge
  have hh := d.nearby_multiplicity pt hpG S parents x0
    (inv_pos.mpr (zero_lt_one.trans_le hK)) hδ
    (fun _ _ => CoarsePlaneAssignments.norm_normal _ _)
    (fun a x hx => mem_parentMenu p P q slope ε K codes S oldList hknown a x hx)
    hbase (V := 4 * κ) ?_ hsmall
  · apply hh.trans
    have hh' := Nat.mul_le_mul_right (2 * (⌈1 + 2 * κ⌉₊ + H) + 1) hpcard
    simpa only [d, refinement, one_mul, mul_assoc] using hh'
  · intro a ha x hx
    have hl := ((hpG a).2.2.2.2.2.2.2.2.2.2.1 x hx.1).2.1
    obtain ⟨hv0, hv1, _⟩ := PlaneTemplateRefinement.chart_native_bounds (pt a) (hpG a) hκ x.1 hl
    change ‖packetVelocity (PlaneTemplateRefinement.nativeFrame (pt a)).q
      (PlaneTemplateRefinement.nativeFrame (pt a)).D
      (PlaneTemplateRefinement.nativeFrame (pt a)).u x.1‖ ≤ 4 * κ
    rw [← CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity
      (PlaneTemplateRefinement.nativeFrame (pt a))]
    apply (euclidean_norm_le_sum_abs _).trans
    simp only [Fin.sum_univ_two]
    change |((PlaneTemplateRefinement.nativeFrame (pt a)).normTraj x.1).2 3| +
      |((PlaneTemplateRefinement.nativeFrame (pt a)).normTraj x.1).2 4| ≤ 4 * κ
    linarith

end

end Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
