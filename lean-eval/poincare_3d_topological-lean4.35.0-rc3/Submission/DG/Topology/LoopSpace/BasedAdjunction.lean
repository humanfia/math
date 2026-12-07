-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/PathModel.lean, DifferentialGeometry/Topology/LoopSpace/BasedAdjunction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homotopy.BasedMap
import Mathlib.Logic.Equiv.Fin.Basic
import Submission.DG.Topology.Homotopy.Adjunction
import Submission.DG.Topology.Homotopy.Reindex
import Submission.DG.Topology.LoopSpace.BasedNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/PathModel.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]



def genLoopPathHomeomorph (N : Type*) [Unique N] (x : X) :
    GenLoop N X x ≃ₜ Path x x where
  toEquiv := genLoopEquivOfUnique N
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    exact continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_pi fun _ => continuous_snd))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_of_continuous_uncurry
    exact (Path.continuous_uncurry_iff.mpr continuous_id).comp
      (continuous_fst.prodMk ((continuous_apply default).comp continuous_snd))


theorem genLoopPathHomeomorph_const (N : Type*) [Unique N] (x : X) :
    genLoopPathHomeomorph N x GenLoop.const = Path.refl x := by
  ext t
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/PathModel.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/BasedAdjunction.lean ======
section








noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {Q : Type*} [TopologicalSpace Q]


def basedCircleConstant (q : Q) : basedCircleLoop q := ⟨FreeLoop.constants q, rfl⟩


def genLoopCircleHomeomorph (q : Q) : GenLoop (Fin 1) Q q ≃ₜ basedCircleLoop q :=
  (genLoopPathHomeomorph (Fin 1) q).trans (basedPathCircleHomeomorph q)


theorem genLoopCircleHomeomorph_const (q : Q) :
    genLoopCircleHomeomorph q GenLoop.const = basedCircleConstant q := by
  change basedPathCircleHomeomorph q (genLoopPathHomeomorph (Fin 1) q GenLoop.const) = _
  rw [genLoopPathHomeomorph_const]
  apply Subtype.ext
  exact basedPathCircleHomeomorph_refl q


theorem genLoopCircleHomeomorph_symm_constant (q : Q) :
    (genLoopCircleHomeomorph q).symm (basedCircleConstant q) = GenLoop.const := by
  rw [← genLoopCircleHomeomorph_const q]
  exact (genLoopCircleHomeomorph q).symm_apply_apply _



def basedCircleHomotopyGroupMulEquiv (n : ℕ) (q : Q) :
    HomotopyGroup (Fin (n + 1)) (basedCircleLoop q) (basedCircleConstant q) ≃*
      HomotopyGroup (Fin (n + 1) ⊕ Fin 1) Q q :=
  (homotopyGroupBasedHomeomorphMulEquiv (N := Fin (n + 1))
    (genLoopCircleHomeomorph q).symm (basedCircleConstant q) GenLoop.const
      (genLoopCircleHomeomorph_symm_constant q)).trans
    (homotopyGroupIteratedLoopMulEquiv (K := Fin (n + 1)) (N := Fin 1) q)



def basedCirclePiTwoMulEquiv (q : Q) :
    HomotopyGroup (Fin 2) (basedCircleLoop q) (basedCircleConstant q) ≃*
      HomotopyGroup (Fin 3) Q q :=
  (basedCircleHomotopyGroupMulEquiv 1 q).trans
    (homotopyGroupReindexMulEquiv (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) q)


def basedCirclePiOneMulEquiv (q : Q) :
    HomotopyGroup (Fin 1) (basedCircleLoop q) (basedCircleConstant q) ≃*
      HomotopyGroup (Fin 2) Q q :=
  (basedCircleHomotopyGroupMulEquiv 0 q).trans
    (homotopyGroupReindexMulEquiv (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) q)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/BasedAdjunction.lean ======
