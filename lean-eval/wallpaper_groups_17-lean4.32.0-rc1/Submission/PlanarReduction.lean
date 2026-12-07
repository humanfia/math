import Submission.NormalizedExtension

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/--
If the intrinsic point group is trivial, the crystallographic group consists
exactly of the translations in its intrinsic lattice.
-/
theorem eq_basisTranslationGroup_of_intrinsicPointGroup_eq_bot {d : ℕ}
    (G : CrystallographicGroup d)
    (hpoint : intrinsicPointGroup G = ⊥) :
    G.1 = basisTranslationGroup (translationLatticeBasis G) := by
  apply le_antisymm
  · intro g hg
    let g' : G.1 := ⟨g, hg⟩
    have himage :
        intrinsicPointGroupHom G g' ∈ intrinsicPointGroup G :=
      ⟨g', rfl⟩
    rw [hpoint] at himage
    have hkernel : g' ∈ (intrinsicPointGroupHom G).ker := by
      exact himage
    rcases (mem_ker_intrinsicPointGroupHom_iff G g').mp hkernel with
      ⟨v, hgv⟩
    have hv :
        (v : E d) ∈ basisLattice (translationLatticeBasis G) := by
      rw [basisLattice_translationLatticeBasis G]
      exact v.property
    let w : basisLattice (translationLatticeBasis G) := ⟨v, hv⟩
    refine ⟨Multiplicative.ofAdd w, ?_⟩
    change translation (w : E d) = g
    exact hgv.symm
  · exact basisTranslationGroup_translationLatticeBasis_le G

/--
The trivial point-group branch is affinely equivalent to the standard
translation wallpaper group (`p1`).
-/
theorem affinelyEquivalent_standard_of_intrinsicPointGroup_eq_bot {d : ℕ}
    (G : CrystallographicGroup d)
    (hpoint : intrinsicPointGroup G = ⊥) :
    AffinelyEquivalent G.1 (standardCrystallographicGroup d).1 := by
  rw [eq_basisTranslationGroup_of_intrinsicPointGroup_eq_bot G hpoint]
  exact
    basisTranslationGroup_affinelyEquivalent
      (translationLatticeBasis G) (standardBasis d)

end

end Submission.Catalogue
