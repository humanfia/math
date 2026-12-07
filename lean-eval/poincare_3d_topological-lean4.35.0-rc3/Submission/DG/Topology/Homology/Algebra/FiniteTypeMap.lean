-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/FiniteTypeMap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.Homology.Algebra.FiniteType
import Mathlib.Algebra.Homology.QuasiIso

set_option maxSynthPendingDepth 3


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Field k]
  {K L : ChainComplex (ModuleCat.{v} k) ℕ} (φ : K ⟶ L) [QuasiIso φ]

include φ

theorem finiteHomologyType_iff_of_quasiIso : finiteHomologyType K ↔ finiteHomologyType L := by
  have transport {A B : ChainComplex (ModuleCat.{v} k) ℕ}
      (e : ∀ n, A.homology n ≅ B.homology n) (h : finiteHomologyType A) :
      finiteHomologyType B := by
    constructor
    · intro n
      have := h.1 n
      exact (e n).toLinearEquiv.finiteDimensional
    · obtain ⟨N, hN⟩ := h.2
      exact ⟨N, fun n hn => (hN n hn).of_iso (e n).symm⟩
  exact ⟨transport (fun n => isoOfQuasiIsoAt φ n), transport (fun n => (isoOfQuasiIsoAt φ n).symm)⟩

theorem homologyEulerChar_eq_of_quasiIso : K.homologyEulerChar = L.homologyEulerChar := by
  apply finsum_congr
  intro n
  rw [(isoOfQuasiIsoAt φ n).toLinearEquiv.finrank_eq]

end DifferentialGeometry.HomologicalComplex
