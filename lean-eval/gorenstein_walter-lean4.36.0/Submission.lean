import Mathlib
import Submission.Helpers
-- The proof is AxiomMath/CFSG's `CFSG.GorensteinWalter.gorenstein_walter`
-- (https://github.com/AxiomMath/CFSG, commit b78a4e29973b8eaa19bd9f951f597338d80ff356,
-- file CFSG/Dihedral/GorensteinWalter.lean; Apache License 2.0; see NOTICE). It is imported
-- from the `cfsg` package pinned in lakefile.toml (the Lean v4.36.0 port), not copied.
import CFSG.Dihedral.GorensteinWalter

open scoped MatrixGroups

namespace Submission

theorem gorenstein_walter (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a)
    (P : Sylow 2 G)
    (_hdih : ∃ n : ℕ, Nonempty ((P : Subgroup G) ≃* DihedralGroup n)) :
    Nonempty (G ≃* alternatingGroup (Fin 7)) ∨
    ∃ p k : ℕ, ∃ _hp : Fact p.Prime, Odd p ∧ 5 ≤ p ^ k ∧
      Nonempty (G ≃* PSL(2, GaloisField p k)) := by
  exact CFSG.GorensteinWalter.gorenstein_walter G hnonab P _hdih

end Submission
