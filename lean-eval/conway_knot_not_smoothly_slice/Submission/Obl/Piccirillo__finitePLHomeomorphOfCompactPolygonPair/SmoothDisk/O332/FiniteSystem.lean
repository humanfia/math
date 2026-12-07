import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.NormalPatch
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SheetMove
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SupportedFamily

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

open scoped Classical

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:14-19, lib 73afa41051ce.
structure FiniteNormalSystem (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) where
  n : ℕ
  first : Fin n → Disk
  second : Fin n → Disk
  patch : ∀ i, NormalPatch q ρ d (first i) (second i)
  cover : collisionPairs d ⊆ ⋃ i, (patch i).pairNeighborhood

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_finiteNormalSystem, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:21-43, lib 73afa41051ce.
theorem exists_finiteNormalSystem {requireEssential : Bool} (hd : GoodImmersion q ρ d requireEssential) (hq : IsLocalHomeomorph q)
    (hρ : Continuous ρ) : Nonempty (FiniteNormalSystem q ρ d) := by
  classical
  let Z := collisionPairs d
  have hp (p : Z) : Nonempty (NormalPatch q ρ d p.val.1 p.val.2) :=
    exists_normalPatch hd hq hρ p.property.1 p.property.2
  let P (p : Z) := Classical.choice (hp p)
  obtain ⟨s, hs⟩ := (isCompact_collisionPairs hd.2.2.2).elim_finite_subcover
    (fun p : Z => (P p).pairNeighborhood) (fun p => (P p).open_pairNeighborhood) (by
      intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, (P ⟨p, hp⟩).mem_pairNeighborhood⟩)
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨{
    n := Fintype.card s
    first := fun i => (e i).val.val.1
    second := fun i => (e i).val.val.2
    patch := fun i => P (e i).val
    cover := ?_ }⟩
  intro p hp
  obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp (hs hp)
  refine mem_iUnion.mpr ⟨e.symm ⟨j, hj⟩, ?_⟩
  have hh := congrArg (fun k : s => p ∈ (P k.val).pairNeighborhood) (e.apply_symm_apply ⟨j, hj⟩)
  exact Eq.mpr hh hpj

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem.instDecidable, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:48-48, lib 73afa41051ce.
local instance classicalDecidableProp (p : Prop) : Decidable p := Classical.propDecidable p

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace FiniteNormalSystem
variable (S : FiniteNormalSystem q ρ d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem.Parameter, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:50-50, lib 73afa41051ce.
abbrev Parameter := Fin S.n → ℝ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem.motion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:52-53, lib 73afa41051ce.
def motion (i : Fin S.n) : SupportedSheetFamily S.Parameter q ρ d :=
  (S.patch i).toSupported.precomp (k := fun a : S.Parameter => a i) (by fun_prop) rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem.motions, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:55-55, lib 73afa41051ce.
def motions : List (SupportedSheetFamily S.Parameter q ρ d) := (List.finRange S.n).map S.motion

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem.perturb, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:57-57, lib 73afa41051ce.
def perturb (a : S.Parameter) (z : Disk) : Y := SupportedSheetFamily.perturb S.motions a z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.FiniteNormalSystem.perturb_axis, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteSystem.lean:62-74, lib 73afa41051ce.
lemma perturb_axis (i : Fin S.n) (t : ℝ) (z : Disk) :
    S.perturb (Pi.single i t) z =
      if z ∈ (S.patch i).chart.first.U then (S.patch i).family.map t (d z) else d z := by
  classical
  have h := SupportedSheetFamily.perturb_map_single S.motion (List.finRange S.n)
    (Pi.single i t) z (List.nodup_finRange _) i (List.mem_finRange i)
    (by
      intro j _ hji y
      change (S.patch j).family.map ((Pi.single i t : S.Parameter) j) y = y
      rw [Pi.single_eq_of_ne hji]
      exact (S.patch j).family.zero y)
  simpa only [perturb, motions, motion, SupportedSheetFamily.precomp, AmbientFamily.precomp,
    NormalPatch.toSupported, DoubleChart.toPatch, Pi.single_eq_same] using h

end FiniteNormalSystem
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
