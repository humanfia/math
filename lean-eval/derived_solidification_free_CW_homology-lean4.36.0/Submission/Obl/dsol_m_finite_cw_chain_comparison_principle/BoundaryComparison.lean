import Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.ConeComparison
import Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.Models
import Submission.Obl.dsol_m_finite_cw_chain_comparison_principle.DoubleDisk

noncomputable section

namespace Submission.Obl.dsol_m_finite_cw_chain_comparison_principle

open CategoryTheory CategoryTheory.Limits
open LightCondensed.Solid Submission.Lib.CellAttachment

/-- The model comparison holds on every standard boundary, including the empty zero-boundary. -/
lemma quasiIso_boundary (K : TopCat ⥤ CochainComplex LightCondAb ℤ)
    (b : singularChainsLightCondAbComplexFunctor ⟶ K)
    (hS : Excisive singularChainsLightCondAbComplexFunctor) (hK : Excisive K)
    (hc : CubeInvariant K) (h₀ : IsZero (DerivedCategory.Q.obj (K.obj empty)))
    (hp : QuasiIso (b.app point)) (n : ℕ) : QuasiIso (b.app (boundary n)) := by
  induction n with
  | zero =>
    letI : IsEmpty (boundary 0) := ⟨fun x => by
      have hx : ‖x.1‖ = 1 := by
        simpa only [mem_sphere_iff_norm, sub_zero] using x.2
      have he : x.1 = 0 := Subsingleton.elim _ _
      rw [he, norm_zero] at hx
      exact zero_ne_one hx⟩
    exact quasiIso_app_of_iso b (TopCat.isoOfHomeo (Homeomorph.empty : empty ≃ₜ boundary 0))
      (quasiIso_empty K b h₀)
  | succ n ih =>
    have hd := quasiIso_disk K b hc hp n
    have hdouble : QuasiIso (b.app (doubleDisk n)) :=
      quasiIso_attachment b hS hK (doubleDiskSquare n) ih hd hd
    exact quasiIso_app_of_iso b (TopCat.isoOfHomeo (doubleDiskHomeoBoundary n)) hdouble

end Submission.Obl.dsol_m_finite_cw_chain_comparison_principle
