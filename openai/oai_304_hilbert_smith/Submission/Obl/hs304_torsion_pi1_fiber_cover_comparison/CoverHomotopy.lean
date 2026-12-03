import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.CoverHomotopyCore
import Submission.Lib.HS304HomotopyMaps

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison

universe u
variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]

/-- Every covering map induces a group isomorphism in degrees at least two. -/
noncomputable def coveringPiMulEquiv (p : C(E, X)) (hp : IsCoveringMap p)
    (n : ℕ) (e : E) :
    HomotopyGroup.Pi (n + 2) E e ≃* HomotopyGroup.Pi (n + 2) X (p e) :=
  MulEquiv.ofBijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (n + 1) e p)
    ⟨covering_pi_injective p hp (n + 1) e, covering_pi_surjective p hp n e⟩

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
