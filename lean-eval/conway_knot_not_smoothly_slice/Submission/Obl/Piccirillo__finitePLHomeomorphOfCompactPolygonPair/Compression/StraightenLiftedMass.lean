-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/StraightenLiftedMass.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RealizedBand
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GlobalSheetHeight

/-! A single ambient homeomorphism straightens the global smooth height to
the polyhedral one and preserves both the prescribed level and its side. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
namespace MarkedPatchData

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open scoped ContDiff

variable {Y ι : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
    {F : LiftedCells q T ι} [Fintype ι] [Fintype F.vertices] [DecidableEq F.vertices]
    {S U : Set Y} {level side : Set R3} (D : MarkedPatchData F S U level side)

theorem straighten_mass (b : C(Y,ℝ)) (low : ∀ x, D.height x ≤ 1/4 → b x < 1/2)
    (high : ∀ x, 3/4 ≤ D.height x → 1/2 < b x)
    (inc : ∀ z : D.midWeights, StrictMonoOn (fun t => b (D.intervalPoint z t)) (Icc (1/4:ℝ) (3/4))) :
    ∃ g : Y ≃ₜ Y, EqOn g id D.closedBandᶜ ∧
      ∀ y, (1/2 ≤ D.height y ↔ 1/2 ≤ b (g y)) ∧ (D.height y = 1/2 ↔ b (g y) = 1/2) ∧
        ∀ A ∈ ({level,side} : Set (Set R3)), q y ∈ A ↔ q (g y) ∈ A := by
  let := isCompact_iff_compactSpace.mp D.midWeights_compact
  obtain ⟨p,pt⟩ := D.closed_coordinates
  let tval (t : unitInterval) : ℝ := 1/4+(t:ℝ)/2
  have box (t : unitInterval) : tval t ∈ Icc (1/4:ℝ) (3/4) := by
    dsimp [tval]; constructor <;> linarith [t.property.1,t.property.2]
  have inner (t : unitInterval) : tval t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [(box t).1],by linarith [(box t).2]⟩
  have wt (z : D.midWeights) (t : unitInterval) : D.height (p (z,t)).val = tval t :=
    (congrArg D.height (pt z t)).trans (D.intervalPoint_height z (Ioo_subset_Icc_self (inner t)))
  let H : C(D.midWeights × unitInterval,ℝ) := ⟨fun v => b (p v).val-1/2,
    (b.continuous.comp (continuous_subtype_val.comp p.continuous)).sub continuous_const⟩
  have ends (x : D.closedBand) (front : x.val ∈ frontier D.closedBand) :
      (p.symm x).2 = 0 ∨ (p.symm x).2 = 1 := by
    obtain ⟨⟨z,t⟩,rfl⟩ := p.surjective x
    rw [p.symm_apply_apply]
    by_contra! both
    have tl : (0:ℝ) < t := lt_of_le_of_ne t.property.1 (fun h => both.1 (Subtype.ext h.symm))
    have th : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => both.2 (Subtype.ext h))
    have inOpen : D.height (p (z,t)).val ∈ Ioo (1/4:ℝ) (3/4) := by
      rw [wt]
      dsimp [tval]
      constructor <;> linarith
    exact front.2 (interior_maximal (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage D.height_continuous) inOpen)
  have bot (z : D.midWeights) : H (z,0) < 0 := by
    apply sub_neg.mpr
    apply low
    rw [wt]
    norm_num [tval]
  have top (z : D.midWeights) : 0 < H (z,1) := by
    apply sub_pos.mpr
    apply high
    rw [wt]
    norm_num [tval]
  have strict (z : D.midWeights) : StrictMono (fun t : unitInterval => H (z,t)) := by
    intro t u tu
    apply sub_lt_sub_right
    rw [pt,pt]
    apply inc z (box t) (box u)
    change 1/4+(t:ℝ)/2 < 1/4+(u:ℝ)/2
    linarith [show (t:ℝ) < (u:ℝ) from tu]
  obtain ⟨g,off,along⟩ := straighten_interval_collar (isClosed_Icc.preimage D.height_continuous) p ends H bot top strict
  refine ⟨g,off,?_⟩
  intro y
  by_cases hy : y ∈ D.closedBand
  · obtain ⟨⟨z,t⟩,hp⟩ := p.surjective ⟨y,hy⟩
    have ey : (p (z,t)).val = y := congrArg Subtype.val hp
    obtain ⟨u,maps,sgn,zero⟩ := along z t
    rw [← ey,maps,wt]
    change ((1/2:ℝ) ≤ tval t ↔ 1/2 ≤ b (p (z,u)).val) ∧ (tval t = 1/2 ↔ b (p (z,u)).val = 1/2) ∧ _
    change (1/2:ℝ) ≤ (t:ℝ) ↔ 0 ≤ b (p (z,u)).val-1/2 at sgn
    change (t:ℝ) = 1/2 ↔ b (p (z,u)).val-1/2 = 0 at zero
    refine ⟨?_,?_,?_⟩
    · dsimp [tval]
      exact (by constructor <;> intro h <;> linarith : (1/2:ℝ) ≤ 1/4+(t:ℝ)/2 ↔ 1/2 ≤ (t:ℝ)) |>.trans (sgn.trans sub_nonneg)
    · dsimp [tval]
      exact (by constructor <;> intro h <;> linarith : (1/4:ℝ)+(t:ℝ)/2 = 1/2 ↔ (t:ℝ) = 1/2) |>.trans (zero.trans sub_eq_zero)
    · intro A mem
      rw [pt,pt]
      exact D.intervalPoint_preserves A mem z (inner t) (inner u)
  · rw [off hy]
    change ((1/2:ℝ) ≤ D.height y ↔ 1/2 ≤ b y) ∧ (D.height y = 1/2 ↔ b y = 1/2) ∧ _
    have sides : D.height y < 1/4 ∨ 3/4 < D.height y := by
      by_contra! h
      exact hy ⟨h.1,h.2⟩
    rcases sides with small | big
    · have v := low y small.le
      exact ⟨by constructor <;> intro a <;> linarith,by constructor <;> intro a <;> linarith,fun _ _ => Iff.rfl⟩
    · have v := high y big.le
      exact ⟨by constructor <;> intro a <;> linarith,by constructor <;> intro a <;> linarith,fun _ _ => Iff.rfl⟩

end MarkedPatchData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
