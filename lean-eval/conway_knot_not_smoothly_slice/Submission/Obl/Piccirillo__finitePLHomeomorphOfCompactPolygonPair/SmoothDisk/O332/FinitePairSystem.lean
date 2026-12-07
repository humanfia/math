import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairNeighborhood
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairSard

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FinitePairSystem, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FinitePairSystem.lean:14-20, lib 73afa41051ce.
structure FinitePairSystem (S : FiniteNormalSystem q ρ d) where
  n : ℕ
  first : Fin n → Disk
  second : Fin n → Disk
  collision : ∀ i, d (first i) = d (second i)
  patch : ∀ i, PairNeighborhood S (first i) (second i)
  cover : collisionPairs d ⊆ ⋃ i, (patch i).N

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_finitePairSystem, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FinitePairSystem.lean:22-47, lib 73afa41051ce.
theorem exists_finitePairSystem {requireEssential : Bool} (S : FiniteNormalSystem q ρ d) (hd : GoodImmersion q ρ d requireEssential)
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) : Nonempty (FinitePairSystem S) := by
  classical
  let Z := collisionPairs d
  have hp (p : Z) : Nonempty (PairNeighborhood S p.val.1 p.val.2) := by
    obtain ⟨R⟩ := exists_pairSard S hq hρ hreg hd.2.1 p.property.1 p.property.2
    exact exists_pairNeighborhood R hq.continuous p.property.2
  let P (p : Z) := Classical.choice (hp p)
  obtain ⟨s, hs⟩ := (isCompact_collisionPairs hd.2.2.2).elim_finite_subcover
    (fun p : Z => (P p).N) (fun p => (P p).open_N) (by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, (P ⟨p, hp⟩).mem_N⟩)
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨{
    n := Fintype.card s
    first := fun i => (e i).val.val.1
    second := fun i => (e i).val.val.2
    collision := fun i => (e i).val.property.2
    patch := fun i => P (e i).val
    cover := ?_ }⟩
  intro p hp
  obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp (hs hp)
  refine mem_iUnion.mpr ⟨e.symm ⟨j, hj⟩, ?_⟩
  have hh := congrArg (fun k : s => p ∈ (P k.val).N) (e.apply_symm_apply ⟨j, hj⟩)
  exact Eq.mpr hh hpj

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
