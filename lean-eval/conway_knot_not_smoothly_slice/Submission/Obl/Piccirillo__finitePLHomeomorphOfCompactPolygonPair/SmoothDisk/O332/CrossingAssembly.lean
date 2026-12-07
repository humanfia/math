import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SheetMove
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SmoothOver

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {e : C(Disk, Y)} {z w : Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.CrossingAt, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/CrossingAssembly.lean:14-25, lib 73afa41051ce.
def CrossingAt (q : Y → E) (ρ : E → ℝ) (e : C(Disk, Y)) (z w : Disk) : Prop :=
  ∃ (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
    IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ w ∈ V ∧ Disjoint U V ∧
    InjOn e U ∧ InjOn e V ∧ e ⁻¹' O = U ∪ V ∧
    IsOpen O ∧ e z ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
    φ (q (e z)) = (0, 0) ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    (‖(z : ℂ)‖ < 1 → ∀ x ∈ O,
      (x ∈ e '' U ↔ (φ (q x)).2 = 0) ∧ (x ∈ e '' V ↔ (φ (q x)).1.im = 0)) ∧
    (‖(z : ℂ)‖ = 1 → ∀ x ∈ O,
      (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
      (x ∈ e '' V ↔ (φ (q x)).1.im = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
      (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.crossingAt_of_chart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/CrossingAssembly.lean:27-84, lib 73afa41051ce.
theorem crossingAt_of_chart (hq : IsLocalHomeomorph q) (he : AtMostDouble e)
    (hne : z ≠ w) (heq : e z = e w) {U V : Set Disk}
    (hU : IsOpen U) (hV : IsOpen V) (hzU : z ∈ U) (hwV : w ∈ V)
    (hdis : Disjoint U V) (hiU : InjOn e U) (hiV : InjOn e V)
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} (hφ : IsSmoothChart φ)
    (hzφ : q (e z) ∈ φ.source) (hcenter : φ (q (e z)) = (0, 0))
    {B : Set Y} (hB : IsOpen B) (hzB : e z ∈ B)
    (hint : ‖(z : ℂ)‖ < 1 → ∀ x ∈ B, q x ∈ φ.source →
      (x ∈ e '' U ↔ (φ (q x)).2 = 0) ∧ (x ∈ e '' V ↔ (φ (q x)).1.im = 0))
    (hbd : ‖(z : ℂ)‖ = 1 → ∀ x ∈ B, q x ∈ φ.source →
      (x ∈ e '' U ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
      (x ∈ e '' V ↔ (φ (q x)).1.im = 0 ∧ (φ (q x)).1.re ≤ 0) ∧
      (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)) : CrossingAt q ρ e z w := by
  let Q := hq.localInverseAt (e z)
  let O := (B ∩ Q.target) ∩ q ⁻¹' φ.source
  have hO : IsOpen O := (hB.inter Q.open_target).inter (φ.open_source.preimage hq.continuous)
  have hzO : e z ∈ O := ⟨⟨hzB, hq.self_mem_localInverseAt_target⟩, hzφ⟩
  obtain ⟨P, hzP, hwP, hPU, hPV, hPO⟩ :=
    exists_twoSheetPatch he hne heq hU hV hzU hwV hdis hiU hiV hO hzO
  have hsource : q '' P.O ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hPO hy).2
  let ψ := φ.restrOpen (q '' P.O) (hq.isOpenMap P.O P.open_O)
  have hfirst (y : Y) (hy : y ∈ P.O) : y ∈ e '' P.U ↔ y ∈ e '' U := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hPU hv, rfl⟩
    · rintro ⟨v, hv, hvy⟩
      have hvP : v ∈ P.U ∪ P.V := by
        rw [← P.cover]
        change e v ∈ P.O
        rwa [hvy]
      rcases hvP with h | h
      · exact ⟨v, h, hvy⟩
      · exact False.elim (disjoint_left.mp hdis hv (hPV h))
  have hsecond (y : Y) (hy : y ∈ P.O) : y ∈ e '' P.V ↔ y ∈ e '' V := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hPV hv, rfl⟩
    · rintro ⟨v, hv, hvy⟩
      have hvP : v ∈ P.U ∪ P.V := by
        rw [← P.cover]
        change e v ∈ P.O
        rwa [hvy]
      rcases hvP with h | h
      · exact False.elim (disjoint_left.mp hdis (hPU h) hv)
      · exact ⟨v, h, hvy⟩
  refine ⟨P.U, P.V, P.O, ψ, P.open_U, P.open_V, hzP, hwP, P.disjoint,
    P.inj_U, P.inj_V, P.cover, P.open_O, P.mapsTo_U hzP,
    hq.injOn_localInverseAt_target.mono (fun y hy => (hPO hy).1.2),
    (inter_eq_right.mpr hsource).symm, hcenter,
    hφ.1.mono inter_subset_left, hφ.2.mono inter_subset_left, ?_, ?_⟩
  · intro hz y hy
    have h := hint hz y (hPO hy).1.1 (hPO hy).2
    exact ⟨(hfirst y hy).trans h.1, (hsecond y hy).trans h.2⟩
  · intro hz y hy
    have h := hbd hz y (hPO hy).1.1 (hPO hy).2
    exact ⟨(hfirst y hy).trans h.1, (hsecond y hy).trans h.2.1, h.2.2⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
